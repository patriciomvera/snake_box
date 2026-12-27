import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s649900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255266875) (lf 57349) (lf 57349)) (node (lf 1270046982769172490) (lf 3285391) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 4228309015) (lf 136904298930377)) (node (node (lf 22541666230281) (lf 3326211) (lf 22541666230281) (lf 22541666230281)) (lf 29140078370853) (lf 12819325099) (lf 17248821465)) (node (node (lf 81000834017453136196747268) (lf 3326245) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 828759099802173604) (lf 17248559289) (lf 1925227)) (node (node (lf 14026940553) (lf 3408201) (lf 14026940553) (lf 14026940553)) (lf 131403384971407) (lf 51132458688525) (lf 1657386792662171752))) (node (node (node (lf 2483200005) (lf 14020088513050675216444) (lf 2483200005) (lf 2483200005)) (node (lf 10478164980977407000588) (lf 3252619) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1515577) (lf 1126021967398912154)) (node (node (lf 92919001391241) (lf 3178765) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 35738221912093) (lf 7852630117)) (node (node (lf 112711552966797) (lf 3440941) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 125907840311429) (lf 15772246187)) (node (node (lf 86321931657349) (lf 3490127) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 936861435992506508) (lf 66528306045013))) (node (node (node (lf 1543577607) (lf 7986864191) (lf 1543577607) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 3342715) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524279021593) (lf 16980353229)) (node (node (lf 5033517067) (lf 3162391) (lf 5033517067) (lf 5033517067)) (lf 10847144912193109417990) (lf 4362592311) (lf 7986864231)) (node (node (lf 25840603750411) (lf 3473717) (lf 25840603750411) (lf 25840603750411)) (lf 59926403915789) (lf 13423403142) (lf 59930162339885)) (node (node (lf 10256777044239291965446) (lf 3244381) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 483381) (lf 1504262754990080014) (lf 8121147495))) (node (node (node (lf 13355901063) (lf 141303956250817) (lf 13355901063) (lf 13355901063)) (node (lf 12953297049) (lf 1294366) (lf 12953297049) (lf 12953297049)) (lf 136901614182553) (lf 6376054815)) (node (node (lf 24740957888523) (lf 3293467) (lf 24740957888523) (lf 24740957888523)) (lf 57728185999399) (lf 106115691307167) (lf 66527500755017)) (node (node (lf 783713206245908618) (lf 3375425) (lf 783713206245908618) (lf 783713206245908618)) (lf 1433647) (lf 972891882211819656) (lf 909419)) (node (node (lf 1261038683667218440) (lf 3424613) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 7852171301) (lf 712789) (lf 13872496543863466164280)))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 7986405399) (lf 136354476007624)) (node (node (lf 79791760605864921497911300) (lf 3424517) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 55528357404677) (lf 16845856939) (lf 876645)) (node (node (lf 95118293049483) (lf 3309863) (lf 95118293049483) (lf 95118293049483)) (lf 828759099802157192) (lf 46734412161093) (lf 7315742763)) (node (node (lf 29139004497941) (lf 3539273) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 59928551661581) (lf 141303419363537))) (node (node (node (lf 9463472261) (lf 140754468946164) (lf 9463472261) (lf 9463472261)) (node (lf 10478164998020038557708) (lf 3408249) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 31339772715033) (lf 53332555767837)) (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1026919682362613892) (lf 68723570810925) (lf 7852564517)) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 102816082649227) (lf 1630279) (lf 62129722712109)) (node (node (lf 1237015) (lf 3227987) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 6375956551) (lf 13724936103172250566708))) (node (node (node (lf 2617368583) (lf 1720442135784570942) (lf 2617368583) (lf 2617368583)) (node (lf 8191210140077751713934) (lf 3506557) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136902151184567) (lf 123709890863261)) (node (node (lf 11476770955) (lf 3293463) (lf 11476770955) (lf 11476770955)) (lf 100616656707719) (lf 34638576082975) (lf 7986798631)) (node (node (lf 2080497671) (lf 3506487) (lf 2080497671) (lf 2080497671)) (lf 11068532857727317475340) (lf 57729259986953) (lf 110016382146554406048989228)) (node (node (lf 100066162573463) (lf 3440993) (lf 100066162573463) (lf 100066162573463)) (lf 1532085) (lf 114912724066449) (lf 7986667575))) (node (node (node (lf 13745036271623) (lf 1157563658807279808) (lf 13745036271623) (lf 13745036271623)) (node (lf 15101075613) (lf 1572928) (lf 15101075613) (lf 15101075613)) (lf 1531963) (lf 15034212510)) (node (node (lf 24740152582149) (lf 3473693) (lf 24740152582149) (lf 24740152582149)) (lf 57728185999369) (lf 864796144030826654) (lf 62129454227529)) (node (node (lf 9346855575561) (lf 3506497) (lf 9346855575561) (lf 9346855575561)) (lf 11142112669538808283150) (lf 5167996939) (lf 7449927727)) (node (node (lf 12416393365) (lf 3539303) (lf 12416393365) (lf 12416393365)) (lf 12416622741) (lf 6241820693) (lf 141303956300021)))) (node (node (node (node (lf 1089541) (lf 68727732019261) (lf 1089541) (lf 1089541)) (node (lf 33537051025421) (lf 3178869) (lf 33537051025421) (lf 33537051025421)) (lf 12416639127) (lf 1810635)) (node (node (lf 92919001325703) (lf 3522821) (lf 92919001325703) (lf 92919001325703)) (lf 10773348927599370608644) (lf 35738222026781) (lf 1925349)) (node (node (lf 95117487743109) (lf 3506473) (lf 95117487743109) (lf 95117487743109)) (lf 58827026571307) (lf 46734143692805) (lf 8255266891)) (node (node (lf 29139004465157) (lf 3342667) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959233624260750) (lf 12249124496039062568972) (lf 140753663541456))) (node (node (node (lf 11074117765) (lf 140754468896988) (lf 11074117765) (lf 11074117765)) (node (lf 17044242358287) (lf 3506553) (lf 17044242358287) (lf 17044242358287)) (lf 35737953542169) (lf 68725718556749)) (node (node (lf 1812045835) (lf 3457297) (lf 1812045835) (lf 1812045835)) (lf 25841275035655) (lf 95509714830349899919687708) (lf 16443547813)) (node (node (lf 25839664226315) (lf 3162419) (lf 25839664226315) (lf 25839664226315)) (lf 1053944579064422538) (lf 56630687899719) (lf 68727060930661)) (node (node (lf 30238247673863) (lf 3391829) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 7449862215) (lf 139104933028021))) (node (node (node (lf 4765048839) (lf 14093861976347205419070) (lf 4765048839) (lf 4765048839)) (node (lf 15100797085) (lf 3408255) (lf 15100797085) (lf 15100797085)) (lf 106115288703145) (lf 1826911)) (node (node (lf 11476885643) (lf 3424537) (lf 11476885643) (lf 11476885643)) (lf 127005875364007) (lf 4228309039) (lf 16040911047)) (node (node (lf 87420906365067) (lf 3277113) (lf 87420906365067) (lf 87420906365067)) (lf 97318390292621) (lf 12101532526851584983048) (lf 7584211051)) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (lf 4094107701) (lf 132506252353737) (lf 16645021878))) (node (node (node (lf 40133852209159) (lf 3195139) (lf 40133852209159) (lf 40133852209159)) (node (lf 15101075601) (lf 1966192) (lf 15101075601) (lf 15101075601)) (lf 8254890043) (lf 193520556818524)) (node (node (lf 42334217707533) (lf 3408159) (lf 42334217707533) (lf 42334217707533)) (lf 89464347826474012186542088) (lf 1441187619047702584) (lf 57731139051561)) (node (node (lf 149534722342924) (lf 3227973) (lf 149534722342924) (lf 149534722342924)) (lf 11142328850567594819598) (lf 129206375243915) (lf 131957436268774)) (node (node (lf 7969822186296669536392) (lf 3309929) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154581) (lf 12544308438262509764628) (lf 1153058410315284696)))) (node (node (node (node (lf 4630585349) (lf 68727329235005) (lf 4630585349) (lf 4630585349)) (node (lf 51129237020685) (lf 3309941) (lf 51129237020685) (lf 51129237020685)) (lf 12282290327) (lf 2056415)) (node (node (lf 110510650499205) (lf 3178761) (lf 110510650499205) (lf 110510650499205)) (lf 99517145063557) (lf 68723570860061) (lf 7315726437)) (node (node (lf 112711552868493) (lf 3260715) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380184383498) (lf 11953940565910847266820) (lf 16846282987)) (node (node (lf 10182836931263069331460) (lf 3539277) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 132503030849709) (lf 121510062301325) (lf 2007157))) (node (node (node (lf 13221798021) (lf 8255299679) (lf 13221798021) (lf 13221798021)) (node (lf 34636696838159) (lf 3219847) (lf 34636696838159) (lf 34636696838159)) (lf 66524279119897) (lf 12839492372788570325020)) (node (node (lf 2885804043) (lf 3195157) (lf 2885804043) (lf 2885804043)) (lf 30239724199943) (lf 35738356244511) (lf 7449944167)) (node (node (lf 1140973575) (lf 3309875) (lf 1140973575) (lf 1140973575)) (lf 33538124898317) (lf 6912794631) (lf 68727060930605)) (node (node (lf 47830836371463) (lf 3539285) (lf 47830836371463) (lf 47830836371463)) (lf 7084346957107568115856) (lf 1504262754990112838) (lf 138555110105268))) (node (node (node (lf 11208302727) (lf 141304224686305) (lf 11208302727) (lf 11208302727)) (node (lf 12953313425) (lf 3539327) (lf 12953313425) (lf 12953313425)) (lf 136901614280857) (lf 794719)) (node (node (lf 1155085) (lf 3162395) (lf 1155085) (lf 1155085)) (lf 1035927981531652230) (lf 106115691405487) (lf 1108016365720617126)) (node (node (lf 96217938927759) (lf 3277117) (lf 96217938927759) (lf 96217938927759)) (lf 792728653582860428) (lf 119311039013001) (lf 62129856897071)) (node (node (lf 10330428896601853558792) (lf 3260771) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094074917) (lf 1080987069898653896) (lf 66528440393785))) (node (node (node (lf 40133315338245) (lf 3260675) (lf 40133315338245) (lf 40133315338245)) (lf 1008911880251736208) (lf 3959775259) (lf 15101321433)) (node (node (lf 42334217805837) (lf 3522847) (lf 42334217805837) (lf 42334217805837)) (lf 92919941079177) (lf 175926223028280) (lf 66527500509225)) (node (node (lf 14026940559) (lf 3211591) (lf 14026940559) (lf 14026940559)) (lf 105015105904807) (lf 51132458688581) (lf 1974385)) (node (node (lf 10404224882845128286218) (lf 3178861) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 3825655847) (lf 7986667591) (lf 1153058410180837560))))) (node (node (node (node (node (lf 90117) (lf 1702428837122228282) (lf 90117) (lf 90117)) (node (lf 10671595675) (lf 3375473) (lf 10671595675) (lf 10671595675)) (lf 7986470967) (lf 123709622395033)) (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (lf 24741763391493) (lf 12819325083) (lf 17248821457)) (node (node (lf 86321394720907) (lf 3162407) (lf 86321394720907) (lf 86321394720907)) (lf 792726454291169416) (lf 17248559281) (lf 7449976939)) (node (node (lf 7674638247921714299016) (lf 3424585) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131404458746023) (lf 59928551710733) (lf 202317723713644))) (node (node (node (lf 4630683653) (lf 14020088513050138345532) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 3277175) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35737953558569) (lf 1810525)) (node (node (lf 110511187435657) (lf 3244301) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565637) (lf 68723839311917) (lf 7315693637)) (node (node (lf 6346382602072256233604) (lf 3457325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 102815948431499) (lf 112163609419908) (lf 1126030764498567338)) (node (node (lf 99516339658901) (lf 3539279) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 990906280989769868) (lf 66528305913909))) (node (node (node (lf 2617319431) (lf 7986733119) (lf 2617319431) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 3391869) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 94300641436780481776877608) (lf 14832738461)) (node (node (lf 80396297311661228071944203) (lf 3211543) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 100617059377319) (lf 35738356146207) (lf 7449927751)) (node (node (lf 2080497675) (lf 3506485) (lf 2080497675) (lf 2080497675)) (lf 59927477723149) (lf 15436669062) (lf 68726792233005)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (lf 483383) (lf 12322920488879004368910) (lf 8121147479))) (node (node (node (lf 13356032135) (lf 141303956119745) (lf 13356032135) (lf 13356032135)) (node (lf 15100780697) (lf 1376296) (lf 15100780697) (lf 15100780697)) (lf 9150449853405433594008) (lf 6376054815)) (node (node (lf 42333143932939) (lf 3375389) (lf 42333143932939) (lf 42333143932939)) (lf 57727112241161) (lf 105015911243935) (lf 66527500754985)) (node (node (lf 783713206245908614) (lf 3408193) (lf 783713206245908614) (lf 783713206245908614)) (lf 34637770711055) (lf 972891882211803272) (lf 7449960495)) (node (node (lf 1261038683667202056) (lf 3457381) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 7852171285) (lf 22683500628) (lf 1693419988264583224)))) (node (node (node (node (lf 1138821) (lf 68727732084845) (lf 1138821) (lf 1138821)) (node (lf 15944730714125) (lf 3482023) (lf 15944730714125) (lf 15944730714125)) (lf 93696104730989123407757334) (lf 123159866572952)) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 55528894275589) (lf 16845856923) (lf 876647)) (node (node (lf 112710479093899) (lf 3326247) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 55530505183301) (lf 8255299691)) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (lf 8781442908838841073806) (lf 59929625468941) (lf 141303419363505))) (node (node (node (lf 11074084997) (lf 1153060609606975708) (lf 11074084997) (lf 11074084997)) (node (lf 14832345229) (lf 3424633) (lf 14832345229) (lf 14832345229)) (lf 66524279136297) (lf 68725987057741)) (node (node (lf 7379382255801213173892) (lf 3375377) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1026919682631049348) (lf 68723570810909) (lf 6778560549)) (node (node (lf 7527046286980976582788) (lf 3457327) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 129205167055019) (lf 5839069255) (lf 68726792478797)) (node (node (lf 17044108140551) (lf 3277139) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833321) (lf 5033746447) (lf 13724918087123332661300))) (node (node (node (lf 4764852231) (lf 1720442135784439870) (lf 4764852231) (lf 4764852231)) (node (lf 10671595673) (lf 3539325) (lf 10671595673) (lf 10671595673)) (lf 101717107875993) (lf 139103322218653)) (node (node (lf 13624254603) (lf 3326231) (lf 13624254603) (lf 13624254603)) (lf 127005875314855) (lf 4228341807) (lf 6912794663)) (node (node (lf 3154239495) (lf 3522871) (lf 3154239495) (lf 3154239495)) (lf 11068532865973856059404) (lf 57729259970569) (lf 110016824868412175078228012)) (node (node (lf 100065759912070) (lf 3473761) (lf 100065759912070) (lf 100065759912070)) (lf 1532087) (lf 132506252353741) (lf 13798705064517816729654))) (node (node (node (lf 22541129293831) (lf 1157561459784024256) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953264273) (lf 1638472) (lf 12953264273) (lf 12953264273)) (lf 4228358203) (lf 1843297)) (node (node (lf 42332338626565) (lf 3490077) (lf 42332338626565) (lf 42332338626565)) (lf 10920724715757726105608) (lf 860289795624386718) (lf 62129454227497)) (node (node (lf 1224988445433233416) (lf 3522881) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328850567594852390) (lf 1486246156249423882) (lf 909359)) (node (node (lf 14563877013) (lf 3178857) (lf 14563877013) (lf 14563877013)) (lf 16443187381) (lf 7852433477) (lf 136905775554745)))) (node (node (node (node (lf 872488965) (lf 68727731888189) (lf 872488965) (lf 872488965)) (node (lf 51129237069837) (lf 3195253) (lf 51129237069837) (lf 51129237069837)) (lf 16577405111) (lf 2056413)) (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (lf 99517413531813) (lf 68723839311931) (lf 1925351)) (node (node (lf 112709673787525) (lf 3522857) (lf 112709673787525) (lf 112709673787525)) (lf 32438747488267) (lf 46734412128261) (lf 8255266859)) (node (node (lf 46731190509573) (lf 3391821) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 12249124504285601153036) (lf 140753663541424))) (node (node (node (lf 13221601413) (lf 8255365231) (lf 13221601413) (lf 13221601413)) (node (lf 34636696870935) (lf 3539321) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023605) (lf 51132995575837)) (node (node (lf 2885787659) (lf 3490065) (lf 2885787659) (lf 2885787659)) (lf 56628003282983) (lf 95509714816837451367415836) (lf 15369543845)) (node (node (lf 1140973579) (lf 3195187) (lf 1140973579) (lf 1140973579)) (lf 1417261) (lf 56629748359175) (lf 62129722662989)) (node (node (lf 47830433718279) (lf 3424597) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607913) (lf 6375923727) (lf 136905641205941))) (node (node (node (lf 79187223900077411688054791) (lf 141304224751857) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10671562897) (lf 3441023) (lf 10671562897) (lf 10671562897)) (lf 136902151184565) (lf 6510338135)) (node (node (lf 13624369291) (lf 3473689) (lf 13624369291) (lf 13624369291)) (lf 127005338427527) (lf 4228309023) (lf 16040911015)) (node (node (lf 96216999387275) (lf 3506491) (lf 96216999387275) (lf 96216999387275)) (lf 95119232770189) (lf 1477237857281687560) (lf 62129856929839)) (node (node (lf 31337759301653) (lf 3162467) (lf 31337759301653) (lf 31337759301653)) (lf 3825639461) (lf 123709085524113) (lf 16577773750))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (node (lf 864778000343957648) (lf 2031736) (lf 864778000343957648) (lf 864778000343957648)) (lf 4228341803) (lf 193520556818524)) (node (node (lf 24740957888517) (lf 3440927) (lf 24740957888517) (lf 24740957888517)) (lf 10920940896786378440712) (lf 1441187619047702584) (lf 66528037642313)) (node (node (lf 149534722342920) (lf 3260741) (lf 149534722342920) (lf 149534722342920)) (lf 91277957943849737030778894) (lf 15772246155) (lf 131957436268718)) (node (node (lf 1269787) (lf 3342697) (lf 1269787) (lf 1269787)) (lf 1098979476296204436) (lf 6376054855) (lf 1153058410315284664)))) (node (node (node (node (lf 1409392645) (lf 68726792364093) (lf 1409392645) (lf 1409392645)) (node (lf 51131384569877) (lf 3342709) (lf 51131384569877) (lf 51131384569877)) (lf 16577388711) (lf 2056395)) (node (node (lf 92919001325701) (lf 3211529) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 35738221977645) (lf 7852597349)) (node (node (lf 95118293049477) (lf 3309867) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318601226) (lf 11953940565911115702276) (lf 16040943819)) (node (node (lf 10182981046451145187332) (lf 3359055) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 106114751783081) (lf 121509793800333) (lf 68727597867109))) (node (node (node (lf 7231862348606289805445) (lf 8255299647) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 52228882882575) (lf 3244411) (lf 52228882882575) (lf 52228882882575)) (lf 35737953443865) (lf 15101305037)) (node (node (lf 5033287691) (lf 3227925) (lf 5033287691) (lf 5033287691)) (lf 56628003266567) (lf 4362592315) (lf 7986815079)) (node (node (lf 25840603766799) (lf 3326259) (lf 25840603766799) (lf 25840603766799)) (lf 59927477723179) (lf 12027736550504451858438) (lf 62129722466349)) (node (node (lf 47832447049751) (lf 3359063) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320592) (lf 1504253957554880526) (lf 136355885383860))) (node (node (node (lf 13355786375) (lf 141304224686273) (lf 13355786375) (lf 13355786375)) (node (lf 15100797073) (lf 1179664) (lf 15100797073) (lf 15100797073)) (lf 106115288604825) (lf 6510338079)) (node (node (lf 15944059559947) (lf 3195163) (lf 15944059559947) (lf 15944059559947)) (lf 1384489) (lf 106115691405471) (lf 66528037642343)) (node (node (lf 96217938911371) (lf 3309885) (lf 96217938911371) (lf 96217938911371)) (lf 96768634470540) (lf 972891882211819716) (lf 925807)) (node (node (lf 1261021641035644936) (lf 3309923) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094074901) (lf 1008921229187940496) (lf 66528440295481))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 1008911880251703440) (lf 8254873643) (lf 17248821471)) (node (node (lf 80999653353768227677749252) (lf 3178789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 101716168335497) (lf 175926223011896) (lf 108807751488355205487820840)) (node (node (lf 9731940489) (lf 3260743) (lf 9731940489) (lf 9731940489)) (lf 96218744414351) (lf 59928551710789) (lf 62129856946281)) (node (node (lf 1270031589472165898) (lf 3244397) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 3825655831) (lf 5839052823) (lf 2056315))))) (node (node (node (node (node (lf 90119) (lf 16980599019) (lf 90119) (lf 90119)) (node (lf 102815008776331) (lf 3408241) (lf 102815008776331) (lf 102815008776331)) (lf 3691307031) (lf 136904298930329)) (node (node (lf 40134926016521) (lf 3391749) (lf 40134926016521) (lf 40134926016521)) (lf 55528357437477) (lf 16845889723) (lf 9445746397716005191888)) (node (node (lf 95117487743115) (lf 3211559) (lf 95117487743115) (lf 95117487743115)) (lf 828755251310133384) (lf 1153027620231119024) (lf 8255283307)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (lf 131403384938639) (lf 59929625468997) (lf 202317723713640))) (node (node (node (lf 4630814725) (lf 14020088509751603462204) (lf 4630814725) (lf 4630814725)) (node (lf 10478164998020038606860) (lf 3309943) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35737953558553) (lf 53332555767885)) (node (node (lf 110512261177481) (lf 3293453) (lf 110512261177481) (lf 110512261177481)) (lf 810742502202318980) (lf 68723839311901) (lf 7315693605)) (node (node (lf 7526974222789667537028) (lf 3506477) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 129205167038635) (lf 125357748953220) (lf 68727060930667)) (node (node (lf 85772108734596) (lf 3162451) (lf 85772108734596) (lf 85772108734596)) (lf 132503030849681) (lf 990904631520952460) (lf 68727329300533))) (node (node (node (lf 4764803079) (lf 7449862207) (lf 4764803079) (lf 4764803079)) (node (lf 10551960982613777367054) (lf 3416479) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 94300641405253634983526424) (lf 16980353181)) (node (node (lf 9597722763) (lf 3227927) (lf 9597722763) (lf 9597722763)) (lf 96218610196615) (lf 4362592303) (lf 7449927719)) (node (node (lf 3154239499) (lf 3522869) (lf 3154239499) (lf 3154239499)) (lf 11068316684945203691532) (lf 1646665) (lf 110016824881924623630630988)) (node (node (lf 100615582834823) (lf 3375457) (lf 100615582834823) (lf 100615582834823)) (lf 168229171806260) (lf 123709085556937) (lf 8121147447))) (node (node (node (lf 7305658333200028598407) (lf 141303419248833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953297041) (lf 1409068) (lf 12953297041) (lf 12953297041)) (lf 9150449853405433495704) (lf 778271)) (node (node (lf 42334217674763) (lf 3391773) (lf 42334217674763) (lf 42334217674763)) (lf 57728185999397) (lf 105015642808479) (lf 57731273269289)) (node (node (lf 783713206178758790) (lf 3440961) (lf 783713206178758790) (lf 783713206178758790)) (lf 61027123585063) (lf 1663051) (lf 7449960495)) (node (node (lf 10268893333) (lf 3539301) (lf 10268893333) (lf 10268893333)) (lf 93091568025198314593222676) (lf 6241820741) (lf 1693419988264484920)))) (node (node (node (node (lf 1138823) (lf 68727732084797) (lf 1138823) (lf 1138823)) (node (lf 33537051025429) (lf 3506545) (lf 33537051025429) (lf 33537051025429)) (lf 12819308727) (lf 136354476007576)) (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (lf 10773348923201055662084) (lf 1126004372998013082) (lf 194620672491620)) (node (node (lf 112711552835723) (lf 3424553) (lf 112711552835723) (lf 112711552835723)) (lf 32438747504683) (lf 42336097181701) (lf 7449960523)) (node (node (lf 46730922074117) (lf 3260747) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651726) (lf 12249124504285601153092) (lf 132507191877809))) (node (node (node (lf 13221568645) (lf 140754468946140) (lf 13221568645) (lf 13221568645)) (node (lf 990878240020267148) (lf 3449251) (lf 990878240020267148) (lf 990878240020267148)) (lf 66524279136281) (lf 53332555702301)) (node (node (lf 1138699) (lf 3408145) (lf 1138699) (lf 1138699)) (lf 1368103) (lf 68723570745373) (lf 107598678076773038304034852)) (node (node (lf 1171471) (lf 3506479) (lf 1171471) (lf 1171471)) (lf 129204361715851) (lf 6912811079) (lf 68726792478765)) (node (node (lf 30238650343447) (lf 3293523) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 6375956495) (lf 13724936101521842143284))) (node (node (node (lf 2617434119) (lf 1720442135247568958) (lf 2617434119) (lf 2617434119)) (node (lf 10671595665) (lf 3359103) (lf 10671595665) (lf 10671595665)) (lf 136901614297257) (lf 139103053652125)) (node (node (lf 11476787339) (lf 3375385) (lf 11476787339) (lf 11476787339)) (lf 127004935774343) (lf 4228341791) (lf 108203214782563847118569510)) (node (node (lf 3154370575) (lf 3178809) (lf 3154370575) (lf 3154370575)) (lf 90673421238057828838834188) (lf 1477237857281687620) (lf 1957999)) (node (node (lf 100066162565254) (lf 3490145) (lf 100066162565254) (lf 100066162565254)) (lf 12483739828) (lf 123709085556881) (lf 136905775440055))) (node (node (node (lf 40133315338247) (lf 3162371) (lf 40133315338247) (lf 40133315338247)) (node (lf 15100747921) (lf 1671244) (lf 15100747921) (lf 15100747921)) (lf 4094124075) (lf 193520556818524)) (node (node (lf 24740957921293) (lf 3522845) (lf 24740957921293) (lf 24740957921293)) (lf 10920940896786378440740) (lf 1581121) (lf 66527500738633)) (node (node (lf 1224988445433233416) (lf 3547567) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328842320922066958) (lf 15772262603) (lf 132507192090799)) (node (node (lf 14563877001) (lf 3211625) (lf 14563877001) (lf 14563877001)) (lf 12148056213) (lf 5704818709) (lf 141303956283609)))) (node (node (node (node (lf 1409359877) (lf 68727329366109) (lf 1409359877) (lf 1409359877)) (node (lf 51131384569883) (lf 3228021) (lf 51131384569883) (lf 51131384569883)) (lf 12819292327) (lf 1810587)) (node (node (lf 110512261111943) (lf 3358983) (lf 110512261111943) (lf 110512261111943)) (lf 95119098552453) (lf 33539064438813) (lf 15705358564)) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (lf 10994520702001000833034) (lf 55531042021381) (lf 7181262891)) (node (node (lf 46732801187861) (lf 3457357) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 12249124504285601103884) (lf 132507124760752))) (node (node (node (lf 11074183301) (lf 8255365215) (lf 11074183301) (lf 11074183301)) (node (lf 34636696870927) (lf 3187075) (lf 34636696870927) (lf 34636696870927)) (lf 31339638497305) (lf 68725718556701)) (node (node (lf 5033271307) (lf 3522833) (lf 5033271307) (lf 5033271307)) (lf 30239321546759) (lf 1564735) (lf 134155788124324)) (node (node (lf 17043571204103) (lf 3227955) (lf 17043571204103) (lf 17043571204103)) (lf 24741897609229) (lf 6912925767) (lf 62129722662957)) (node (node (lf 47832447000599) (lf 3473749) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 7449665551) (lf 139104664461493))) (node (node (node (lf 9597689991) (lf 141304224751841) (lf 9597689991) (lf 9597689991)) (node (lf 12953313433) (lf 3473791) (lf 12953313433) (lf 12953313433)) (lf 101716973658265) (lf 6510338135)) (node (node (lf 13624500363) (lf 3490073) (lf 13624500363) (lf 13624500363)) (lf 1035927981531660455) (lf 4228243487) (lf 16577781927)) (node (node (lf 87420906365063) (lf 3178813) (lf 87420906365063) (lf 87420906365063)) (lf 792728653582860428) (lf 1477237857281671176) (lf 7584211047)) (node (node (lf 31337759301641) (lf 3195235) (lf 31337759301641) (lf 31337759301641)) (lf 3825639445) (lf 132505178546321) (lf 2039929))) (node (node (node (lf 13745036271621) (lf 3227907) (lf 13745036271621) (lf 13745036271621)) (node (lf 1008893188419813520) (lf 2064508) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 4228341787) (lf 23623114846)) (node (node (lf 42333143932933) (lf 3473695) (lf 42333143932933) (lf 42333143932933)) (lf 10920940896786378424328) (lf 1441187619047702584) (lf 66528037642281)) (node (node (lf 149534722326536) (lf 3293509) (lf 149534722326536) (lf 149534722326536)) (lf 97318524510375) (lf 128656552321162) (lf 131957436235950)) (node (node (lf 17044376608779) (lf 3391851) (lf 17044376608779) (lf 17044376608779)) (lf 1499191) (lf 7986733143) (lf 1121531563521802424)))) (node (node (node (node (lf 2483134469) (lf 14020088513050675347548) (lf 2483134469) (lf 2483134469)) (node (lf 51131384569869) (lf 3211639) (lf 51131384569869) (lf 51131384569869)) (lf 16577388695) (lf 1663131)) (node (node (lf 110511187370117) (lf 3260681) (lf 110511187370117) (lf 110511187370117)) (lf 125905424130181) (lf 35738221977629) (lf 7047258181)) (node (node (lf 112710479093893) (lf 3326251) (lf 112710479093893) (lf 112710479093893)) (lf 102816082665643) (lf 125907840344261) (lf 16040943787)) (node (node (lf 10182981059645284720644) (lf 3408207) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 97318524493969) (lf 990906280989769924) (lf 68727597867093))) (node (node (node (lf 1105927) (lf 8255168575) (lf 1105927) (lf 1105927)) (node (lf 10551816850382935736334) (lf 3277179) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524816023593) (lf 16980386013)) (node (node (lf 2885902347) (lf 3277077) (lf 2885902347) (lf 2885902347)) (lf 56628540137479) (lf 35738356211759) (lf 7047274567)) (node (node (lf 2080514063) (lf 3391797) (lf 2080514063) (lf 2080514063)) (lf 59926403964941) (lf 127007083520135) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 3424599) (lf 47832446984199) (lf 47832446984199)) (lf 8855301943827497287824) (lf 1504262753647902734) (lf 138554908639412))) (node (node (node (lf 11208351879) (lf 141304224555201) (lf 11208351879) (lf 11208351879)) (node (lf 15101075615) (lf 1245208) (lf 15101075615) (lf 15101075615)) (lf 136902151184553) (lf 6510338079)) (node (node (lf 24740152582155) (lf 3244315) (lf 24740152582155) (lf 24740152582155)) (lf 22542605918217) (lf 106115691372719) (lf 62129454243913)) (node (node (lf 96217938911367) (lf 3211583) (lf 96217938911367) (lf 96217938911367)) (lf 95119165653132) (lf 7969930299079227113608) (lf 7584210991)) (node (node (lf 1261038683667218452) (lf 3342691) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 7852236853) (lf 1080987069898653840) (lf 66528306077753))) (node (node (node (lf 40133852209157) (lf 3293443) (lf 40133852209157) (lf 40133852209157)) (lf 1008911880117485712) (lf 8254873627) (lf 17248821469)) (node (node (lf 81000833945388945089052676) (lf 3260709) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 101716168319113) (lf 12953575609) (lf 108807456308923179341512744)) (node (node (lf 11879456909) (lf 3293511) (lf 11879456909) (lf 11879456909)) (lf 131403384971431) (lf 42336231399437) (lf 1657386792662171752)) (node (node (lf 1270046982769180699) (lf 3260781) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 7986421815) (lf 7986667543) (lf 8389615723))))) (node (node (node (node (node (lf 141837671120900) (lf 16980598971) (lf 141837671120900) (lf 141837671120900)) (node (lf 12550660251) (lf 3441009) (lf 12550660251) (lf 12550660251)) (lf 7986405415) (lf 136903761928345)) (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 29139809902597) (lf 12550758555) (lf 843877)) (node (node (lf 112709673787531) (lf 3260711) (lf 112709673787531) (lf 112709673787531)) (lf 828759099802173576) (lf 1613893) (lf 7315742795)) (node (node (lf 15944596496389) (lf 3490121) (lf 15944596496389) (lf 15944596496389)) (lf 7010555477762724118670) (lf 51132458639373) (lf 202317723697256))) (node (node (node (lf 78582687194285503361908741) (lf 141304224768245) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 85837127663780156267462668) (lf 3342711) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 66524816023607) (lf 68725987057749)) (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (lf 1026915284316102788) (lf 33538661785629) (lf 7852564549)) (node (node (lf 7527046286980976582794) (lf 3522861) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 129204227498123) (lf 125358017388676) (lf 62129722712141)) (node (node (lf 98966248267908) (lf 3195219) (lf 98966248267908) (lf 98966248267908)) (lf 106114751766697) (lf 990906280989720716) (lf 64328208916533))) (node (node (node (lf 1543626759) (lf 1720442135784570974) (lf 1543626759) (lf 1543626759)) (node (lf 10671579279) (lf 3473789) (lf 10671579279) (lf 10671579279)) (lf 106115288719529) (lf 139103322218701)) (node (node (lf 10403029131) (lf 3277079) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 4362592287) (lf 7986798663)) (node (node (lf 25840603750407) (lf 3424567) (lf 25840603750407) (lf 25840603750407)) (lf 11068532865973856059428) (lf 40136939708425) (lf 110016824881924623630630956)) (node (node (lf 100615985488007) (lf 3408225) (lf 100615985488007) (lf 100615985488007)) (lf 1499317) (lf 132505178579145) (lf 7986798679))) (node (node (node (lf 1122313) (lf 1157563659344150720) (lf 1122313) (lf 1122313)) (node (lf 15100780689) (lf 1425454) (lf 15100780689) (lf 15100780689)) (lf 9150449853405299277976) (lf 15101321375)) (node (node (lf 15944059559941) (lf 3440925) (lf 15944059559941) (lf 15944059559941)) (lf 57727112224777) (lf 864796144299327646) (lf 66528037642341)) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (lf 61026049777679) (lf 7181279307) (lf 909415)) (node (node (lf 10268876937) (lf 3359079) (lf 10268876937) (lf 10268876937)) (lf 12416622757) (lf 7852499029) (lf 1693419988130267192)))) (node (node (node (node (lf 9262121092) (lf 68727732019293) (lf 9262121092) (lf 9262121092)) (node (lf 51129237069845) (lf 3539313) (lf 51129237069845) (lf 51129237069845)) (lf 12416639143) (lf 1827037)) (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (lf 10773348927599102173188) (lf 35738222026797) (lf 1892581)) (node (node (lf 86321394720901) (lf 3457321) (lf 86321394720901) (lf 86321394720901)) (lf 25841543503883) (lf 55531042054213) (lf 7449960491)) (node (node (lf 46732801155093) (lf 3293515) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 12249052438445024641036) (lf 141303419117745))) (node (node (node (lf 10000375941) (lf 139105000128732) (lf 10000375941) (lf 10000375941)) (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 68725987057693)) (node (node (lf 1006739467) (lf 3440913) (lf 1006739467) (lf 1006739467)) (lf 30239724216359) (lf 95509714830349899919687724) (lf 16443547845)) (node (node (lf 17043571204107) (lf 3522863) (lf 17043571204107) (lf 17043571204107)) (lf 1053944578930204810) (lf 4899528711) (lf 59930564993069)) (node (node (lf 47830836387863) (lf 3342675) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 7449698319) (lf 139104933028069))) (node (node (node (lf 4764917767) (lf 1720439936224313406) (lf 4764917767) (lf 4764917767)) (node (lf 12953313437) (lf 3383707) (lf 12953313437) (lf 12953313437)) (lf 136901614297241) (lf 1135030266232406172)) (node (node (lf 13624270987) (lf 3408153) (lf 13624270987) (lf 13624270987)) (lf 100617059360903) (lf 34638307647519) (lf 16577847527)) (node (node (lf 81604190059559036492267526) (lf 3211577) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11068532865973856010252) (lf 1477220814650114056) (lf 7584211051)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 132505178579089) (lf 16645021926))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 15101075609) (lf 1835104) (lf 15101075609) (lf 15101075609)) (lf 4094124059) (lf 193520556818524)) (node (node (lf 42333143965709) (lf 3359007) (lf 42333143965709) (lf 42333143965709)) (lf 10920940888539839889416) (lf 35738356260921) (lf 66527500738601)) (node (node (lf 1224988445433233416) (lf 3178821) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328850567594852366) (lf 13758980235) (lf 132507192058031)) (node (node (lf 14564139161) (lf 3260777) (lf 14564139161) (lf 14564139161)) (lf 16443154597) (lf 7852433429) (lf 141303956054201)))) (node (node (node (node (lf 2483101701) (lf 68727329366077) (lf 2483101701) (lf 2483101701)) (node (lf 33537050976269) (lf 3277173) (lf 33537050976269) (lf 33537050976269)) (lf 16577454263) (lf 1827019)) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 68723570860077) (lf 1876069)) (node (node (lf 112710479126669) (lf 3244331) (lf 112710479126669) (lf 112710479126669)) (lf 10994736874783114616842) (lf 11953940561512800755716) (lf 109412288176133265261412394)) (node (node (lf 46732801122309) (lf 3490125) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526737) (lf 114912724082885) (lf 140753663295664))) (node (node (node (lf 13221666949) (lf 8255365183) (lf 13221666949) (lf 13221666949)) (node (lf 52231030431771) (lf 3195259) (lf 52231030431771) (lf 52231030431771)) (lf 66524279119913) (lf 68725718491165)) (node (node (lf 1812062219) (lf 3178773) (lf 1812062219) (lf 1812062219)) (lf 56627600613383) (lf 35738356244527) (lf 1892455)) (node (node (lf 25839664226311) (lf 3277107) (lf 25839664226311) (lf 25839664226311)) (lf 59926403964965) (lf 5839052807) (lf 68727060930637)) (node (node (lf 30238650327047) (lf 3490133) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607889) (lf 7449862159) (lf 138555110105316))) (node (node (node (lf 10134560903) (lf 141304224751809) (lf 10134560903) (lf 10134560903)) (node (lf 15100797081) (lf 3506559) (lf 15100797081) (lf 15100797081)) (lf 136901614280873) (lf 53332690001951)) (node (node (lf 7453250302387237781643) (lf 3522841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1035927981128999046) (lf 96111964126363120197550110) (lf 15503777959)) (node (node (lf 96216999387271) (lf 3244349) (lf 96216999387271) (lf 96216999387271)) (lf 96768634470564) (lf 114912455614601) (lf 7584211047)) (node (node (lf 31337759285257) (lf 3228003) (lf 31337759285257) (lf 31337759285257)) (lf 7852204085) (lf 132506252353681) (lf 66528440393833))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (lf 1008911880251736216) (lf 8254906427) (lf 23623114844)) (node (node (lf 42334217674757) (lf 3490079) (lf 42334217674757) (lf 42334217674757)) (lf 101716168335525) (lf 175926223028284) (lf 62129453998121)) (node (node (lf 9731956873) (lf 3342661) (lf 9731956873) (lf 9731956873)) (lf 105015240155307) (lf 1679437) (lf 131407344877742)) (node (node (lf 32437673631771) (lf 3457387) (lf 32437673631771) (lf 32437673631771)) (lf 4228325431) (lf 6376054807) (lf 1153058410315055288)))) (node (node (node (node (lf 4630618117) (lf 14020088513050675347516) (lf 4630618117) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 3228023) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 9076653869361651826838) (lf 2056347)) (node (node (lf 110512261111941) (lf 3391755) (lf 110512261111941) (lf 110512261111941)) (lf 99517413499013) (lf 68723839311925) (lf 7047258149)) (node (node (lf 112711552835717) (lf 3391789) (lf 112711552835717) (lf 112711552835717)) (lf 96218878664843) (lf 112713432342661) (lf 16846250155)) (node (node (lf 10182981059645553156100) (lf 3457359) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 132503030849705) (lf 8117504253868195217548) (lf 68727597867061))) (node (node (node (lf 1006706695) (lf 7986864223) (lf 1006706695) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 3309947) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 66524816023577) (lf 15101304989)) (node (node (lf 5033385995) (lf 3293461) (lf 5033385995) (lf 5033385995)) (lf 10847144912192706764806) (lf 35738356211743) (lf 7047274535)) (node (node (lf 3154255887) (lf 3424565) (lf 3154255887) (lf 3154255887)) (lf 33538124849165) (lf 15436677319) (lf 68726792429613)) (node (node (lf 10256777044238889312262) (lf 3539287) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 450613) (lf 1504262754990112782) (lf 2023543))) (node (node (node (lf 13355835527) (lf 141303956250849) (lf 13355835527) (lf 13355835527)) (node (lf 10537345169) (lf 1277980) (lf 10537345169) (lf 10537345169)) (lf 136902151184537) (lf 778327)) (node (node (lf 42332338626571) (lf 3277083) (lf 42332338626571) (lf 42332338626571)) (lf 31338833174537) (lf 106115691372703) (lf 62129454243881)) (node (node (lf 711647915559436422) (lf 3350935) (lf 711647915559436422) (lf 711647915559436422)) (lf 96768634421388) (lf 936859236700815496) (lf 7584210991)) (node (node (lf 10330428896601853558792) (lf 3391845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557072917) (lf 1080987069898621072) (lf 1693419988264583272))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 1351717) (lf 94905178124558541550600218) (lf 15101272273)) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 6789194545579406164104) (lf 12953526449) (lf 108807751456828358694338600)) (node (node (lf 14026940557) (lf 3342663) (lf 14026940557) (lf 14026940557)) (lf 131404458746027) (lf 59929625469003) (lf 1657386792662171752)) (node (node (lf 1270046982634954762) (lf 3309933) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 4228309031) (lf 12618104422856248573974) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p649900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c420e81cc90eb21d40034b5d82e62c5c27840fb8416297c0f9818501b203ec322822c956b0dbc55a836896770a4c1af4b2990b61e5a11bc1ab03f3001c0ff819b972621d207dc20b14be066c534824f14c2098452e80fb14de02c400d80d9046e07e423781ff0cee23744e58877111a21d44588b28846f297c0f98185046d2cd65ae867483f329d41058a5f033629a41278a6104c2297407d8a6f0162006c0fc48d9835a09141fb81e083f319dc46c886f116e271c4e58887111a290c45881f903fe237443b88751653001c034813502e52366436800700d204d45af41fb916222344e5867683f30f045b1419b81f6059c537820b0162006c276819b1652073c13d822f03f62cd453a820b14be02c40f9818501b211bc1ed822d03f2193446c8a6d10de03c457bc955096507ee4b289691116223c46889cd0cee17a45cb8b9503f6178c00388d90cea01a443788b715ed2ca606c818503e6082c52f8a6f01f6066c058801b16522dc44b4888f139a08dc33b4b2994ea082c52f81f30036061406c846f07b608b40cc864d117629b443b80f112ae12ca0cdc20b14be07cc0c280d9033608de311822c8337006c058820b09da03ec0b3819b039e09ec1178a6f167611bc1ed823703f20f1446e842510ee21d4003806903622ca433b4b3b89da03ec0b3819b039e09ec1178a6f041602c45c68b3495ef17842fb819f07aa07820cdc19b0416006c058846f07b62bda0cdc20b14be29741258a61003602c407d8a6f16e225844b48897111e23bc4e686770c4e2e5c5ca819b0bc6001c45b8657026a06e4437824511b22cea07dc20b14be07cc0c280d901f608b25cac5e910da2e5443a4b978bd226944d48b9590de21dc45b88dd03fe0f040cf4aed94ca2bb45314b939442237207dca6f0416297c52d825f14ba0994534824d01f629825c8c43f087629cc531885315992e3e27c8b8d963e19da11bc46f046d2e2e3398b85963e13e259cc9cf12d103ee1058a5f0c4603ec3228a74960317545354af992620f1211bc93510ee03f646e81fe81f7082c058801b170a2ce407e80fb0e862e245808a73087e19dc4e389cd110e223c5218969104613d423e823715f12c06105801b0faa2c025c2c20b0162006c251849301f6228443788d903fd2ce645088a310de21dc46c893111762ce41e181fe96032e245c283d507c62c0427d4b898bde2e1e33b8aa510492e160cf88b7117e21bc43f8931143219dc4e389cd110e223c521896915fa13ec23e842507892e0e5bd819e970322f45bfcaa9000d23de44788f696fb12fc0db824496f7178c5bcc8b7146a26925bbc8b716eb28d44984b738ede1db434a4b7189f613dc1ea847515ed2dbe0538a62966b13ec27b8425086211d459a81f896db2c5c27b4b6b89f62da658c878696cf13dc5b2cb1702e52d8e0cf847d16c317bc4104b5f8cee2d760b98b5b93962d6650588b096af05cc5aac4fb162f2c5c4584b5393a22d4627b8b4f912625aa5a6c06f056207845a5c2f31693234c487ca0b121d2bde0ff8af703312d1e58e8672968b1fdc5394b2d965a19da5a1c86f134a178a55ec9cd157a208a583c73b160e1e0a5a0c897149a213259fc36f138a2cf65278928812f025c0074b3b88ea07fa59ccb09078a067c23e85ef10422a9433b4b3783fe2cd61e28b3391ba2cc65108934965f271c3394af98ce2271c4438a43104a1e7c57c4b2d960a1e1a595ca0b14112ca60f08b2796262722592c3e310492c065808824964713d4590c671163f25a458ec9cf13992c6e27b8b1994122c5e5058966962b2594589ca2d11a12c4617989139126244a587ca4f14992c363ff81ff11ba21dc49a89a9078a063c2f14b0b948a290a584c3c103fd026604c8a6a960f19b4582ca091416272a552caa514852c0e425884d0d821f2a580ca43148a258a57fc2e50aa902860508a6295fb208441186a10f552bee297854e95f307fc0cf8af791b228d445b4af58dee1e1a579c51f0ac52bc625284f695df12d427c4aed852a0d7a575c2c307992ba61aa8a6495cf174c300856095cb128456d8291126228d447d4ae38f5e1fca570c7af10612b7e0c3818b15552b7628685091557001c55585e295b7127424883c495b3055c0a9800e95af04b4332824295ab0f14499893510e621dc482891715aa0dac1b782bf04761b244274ad586321a2c38982bf109a08ec1b84ad3862605041b74ad18102298c567c3ab0f2d2b361da879695971e6c3f34ac991d22b1e5058922958b158c2b0851d0a3e1a5429e800e95871b4434a4ac1938e2afe5228992957b273c5244abb8cb619ba55cc729156f276c3464a93861a0dba544c62f15262a244d28a3514212ad636282be95671a84354834e9563001c43f887c955f196c33a4aad9526001c555c9ab1553280443c4aa7888e11441e64aa1954219da552ca45138d2a8e3b68a669543271c54fca4511c92a764778a4f13892a6e3fc87f70f621f341e6444d88ae11341e64a998de61f9a54bc6f50fcd2a562b685a2952718a42f1425b84b6296a548c62f0ced2a3e2e3856914d92a3633b86750c5229fa545c4bb09e92a262f387ac950f041418f8358950b1b6c373868c95070fc43dd4a8194c60b1c5334a7f8ca6178a182c30514c529f65318a65052e0d7a53dc5c90a3a169a53cc7510eae1a3253bc73b0f0d) (q (ReplayFast.packedGroup 6 0x272c60ec88d14122f0260dc87d1386276a60cc8bb1442228a5ccc20b0036086410b8677173227242f68acd9116260c2aa425394b6094c537425f959a298a129ca5d14d2094c53084c704be297c5eec21917b9305e2df8c1597c22582609c8f51823282c4cf4c098bda153a600c65b04852fe65ef8a62979f2f3c1e24b899392284e51689828c8b0fdc25c83c486430c843228a12942b0e4c1c7838d05860c741e64a1394de29a41908a1303ae302431186771396223445881731412271c4438993087e10940e7816707aa29d46008a151712082413e4bd7800e2f5c4b74b89815e006c0cf8c111712040250ac8a1114621bc43b8931142a2fe25c4c4a30e722e22608c5ed0e6e1e0c2d7858c981319146044c0f852e1a52604c43b14c629c42128a6f0c460f5400d8c09041203b410b80db0c9e29941d58bb78f2e171c33b8a6b13962734446888f116225a45db4c0994be075c21283d50c8629bc53a8623003629b406f86771396302444683c5116224dc0b98bd590f621e409c8006942729a41908bd50c8a284a5dbc4f709760f1449b887b10f2001c57dc06d150b04e40b946458c8a03bc3208a6c8c8b191452f4a1394de188c1ea801b14ea2edc10480ed042e036c3278a13084e2bec33b89c713962734443888d111e290c504896915e2303c1e28931126e21bc43d88b713b206742f7882510421c14542883b0f09303e53a862307aa11dc41088230d421f743c28a750c4611dc41085ef033a22dc43789d314f12bee21383d500362bea606c659109d302e2aa85530bda14bc5c04afb94ca29c41d587970b8e29ac33b89c91812222c1e28983126224dc437887b116e21e40ce80070bda01b457d4a1394de29d416d862314260fdc5ddcb8d15e1284e1ea8445129a253c43788731262284c5dd4bed8ede1db434a829717da0c025bac445078a2dd44a64bb794be190c5db4c09892627344478969097613da5ffc06d0aa6012c0b94bb787aa006c0cc88b710de24c44368a5f14de29d452e8623041629b406f8007176e29cc125842714c20f1425c867709262d4a5dbca6f07aa066445c8873129e297c16d8a5d0c461f5422283fb07ee092c5308135176d2f561908a690036298c5ea80ed01de085c06d8a6d0c822ffa603cb0f12c130160b98c0396b619ca5ffca63084610f4537862307aa29d45ff8677138e272c4e68887111a223c5218a0912d213dc600819d0bde209441087050e6211dc1e2893710f62764346883b0dbe1e12600c8b7117e21bc43f893114322fe25ffca6f14ea10f4211862307aa2ffc2f78677138e27244e688871116223c521890d12d2209441084f70e0a11dc1e28931126e21bc43d89f910f21d2400386990d4a20f403582ef00922cd25ffc19d116e22fc437887f126228645ddcbbb07892ff62aa855302e617b40258b81970206725fccb6107892f5652f864517a92fce5cb88aa97ab0f54211801b033222dc4378931078a22fc43f8a19087a29bc3118a75177719dc5b0c493138e2734443888f148625a427b847716c22bf2190c3d5084229a4105801b14b62eec10b8bd5039e10fc21281d30876075c0c58a7314c60c845308a6f0c462ed25f7c88f139a2aba190ca6917de19041904bc5978a154a5f8c3cd09ca0e1a5e2c7850f0e1b0c39a868d0a36274c51a896e8643188c53780d914da03e453283a90cee273444789690c1e185427b84b50642182c0528307178a056416182c517e50c865e287f90f5e0d6c190831d15361a525f7c2090c4629bc53480d914ea193c5ef8a7117de29941d48bf114d6182c3fc86770f32271c4e489cd110e222c4478a43130625a441288210e0a1cc45fc86dd09ee1a3423b89dd17f70f14441893a97f315dc2aa85530a3625bc43789a50a56178a5f7ca710c4629bc06c8bef17e20e745338bf7971a2fd626284f697e7072c1244bf18b920294183818302a20554007851f0abe1b5c2a14bef8e72188c5378677138e221c52188250f32182c3fc4bd5977629a45e48bd497db0df41ac4beb8482090c023800710da21c44378873116e230c0ce85e1037d2fa62638baa97cf290c52289c715752f7e1da8bde97ab2f545304b7b96f606725f2c5d50f2d2f563118bd514dd2f8e4e28be1949e266a5efc5cf0f2d2f7610b8baa97ab131c32d8bd497b703fc5ecc00711422f5e51a886c97ab085c59084f69733067445b886f10da24c44d28007078a12e45e78b9909ed2f4e5278960979f12e45e785e297a317dc0df4bcf8cae06e41204bcd8cee2f2e5828782979329741298a5a978f2c1433b4bc5898a299a5e1c88d14121e1a5e0c75b0f092efe25a84f6977729a45d68bbb17652ef61908a669777082c537862303a62ed25dcca3513a52ede11e8a9d0ced2ed632e84c70ce22a741204bb394b6297c12f8a5c975b2eb452d4bb18eba1e0a5d7c155001d025e0468096975b297c1268a6097572e3427b4ba99252293c5014ba78d960afa31fc17306de2cf4455420b81f6082c52f81f3030a036431f822c974b1e5c53847918f2229c25d1ca3111ab273c46a4ba1911a22c40b94b9f938623825cec08302e52e6e09e81728ba317445354b9992c22e5e52788ee972b225c4554b93943a1f2a5b8ca630586299a5b1c66f138a272444b888b11de234446c441d807a019c035806d14c629ac23086070fee) (ReplayFast.packedGroup 6 0x85c06d818b0cee2734447896909ee12ec1e28937127221ec43f8879135a1db40034bb7926e0f125d7c7b110612e6628d819f175e25ca5bcc137096e094a53fc3ab17d91db653f81391669029e0338a6907aa29745bc8a610eda29c45db8a630122029c04d8a6b001e02b45c18219042e2eac1fb8645173224c43798c2297070f54105801b0332302c45b8b8310de0fec1fb886d000e04d40b98c0197e608f25dbc06707aa082c00d8423176e019c21183d500362e0c6058219042e30e25c1c3d5003603b40cc88b710de21b449880070c8a0f1409a848f16cd1db652e806707aa03646008a651706298c048809b001e02b460582190ed92e0e1ea820b0036108c5c18bb7800a036c057819902e622dc455886f112e230449888ef0c8a090c11e8657037d2e0e2118a6d14ca0f5400d8c0b0432085c5c18bb69817006c0808c19033130265f981729803019c1ea820b003603b406e8199116e21bc4368931000e191409a81731156225c4778c0096f32974534801b01b231041258a5f01da086410b8a650eda29c452e80910136003c05680a714d60b6c03383d50cee27244e589cd111622344478983116225a40b984f707ee253c22286f31815253e4a6894f10de21cc43688b9000e06740258c088edb2974048809b001e019c1d5879316f20d661d5831f0eda1dbc1ac4c4194ba29a400d8a630496297c10c821701b630e633b89cd111e25a427b806713962234458817308460f54619c13917fb001c43c887b126e2f7e25d83c4978b1bdc5fe4baf90f622f25c1c39916f3299c43ec67713961dee44688b1027e05ca2eac1390a5e05cc2a7838d942622ba1aaca6f14d209340b383210416006c0c280d901de037c52f835514be0f5452e8199116e21bc4368931000e092c5308645026a0e34020823d11de225c4e28a6107aa2de2101ca5f030a0364101438d87aa04d40b988b1111a272c5bc4355839e09ec101c2030459094e55483c4849b0d54534825314b629bc2ea8a71049a2f7c536843b14c610fc0eb842514b60f54210801b01b230cc10c8217031619dc4e289c9139a225c445888f1336260c4b4838d14ca0ea43bd8a6702b2060c2e48a6b10fa02d4057875b0cb216fa4b8c7b1110f0a4c1f9487d81fe2284451886f10ee21b44b880070a5e154c2a786e90a351dee3af84f7096e0f14498893910de21fc45089ad01fe29fc05a80af0b7d0e3633b89cd111e25a44e5888d141227244458983138e221c48f89c5112e266c5368a6301b2038427b84b51706299c1ce81590612060c13f85c914d621f43a68751071a0c2c1a3877b178a15525c1c4f7096e0f144988937127221bc43d887f13d621e44d680070ebe30e453f814b0f061e142e086990d7a1bfa126ca6914de296c12983550baa10ec5318425049a2f7a5bcc6770cea17a432b8b82849b29bc53883d5003609341d4839d14ca299c07c873b0ebe1e0c504888d139619dc33a85e914fe2de40cf424d94de29c41ea84210036093452f8219042e038c07c867714ca27144e589cd112e22344478929141225a41838309055a0a54149829702a22ebc53382c5058e0b0c612800f0d2a0f3438c837d070630d6102848c975f1d7c27b8783096e1c9c1e28935126e21dc43d891710f20c64003814b06d905460a88bae984b0b0c50a84e307992dde5bb819e8bab29bc2ea8bdf94c2196c0e983d50416006c6208675015e274411f87f7912623e22eac43b14c610841da87970baa29ac184830717be29b40eb842507aa29bc00d87f7049a297c10c818b01c603e433b8a65052a0a4c3c9800f0e9a0b2461a83cd08d20f123fbc43b14c610fc5398bdf14da0ed40e78421001a093452f80f914ca1e4c60786d305b2106c30587f69103001c441888086ab296c53482530876298c04b80ad03a60c841ea8a6f0416006c6128a7106aa310c52d843b14c6025c0eb842507aa006c126815114be086410b86771392272c4e6888b111a223c4c18a0912d2060462249db8a9e154c34e851a90fb1e0c3c286990e521b7434689d313b621bc43f896f10fa146c6234c4594da296c04b80ad014a29ac06c8c4501fe22842d3886f0a0e21b4623c54f0a5e001a622c097015a029453584f7096a30e4533839d188a1d343c187850d321ca436e85a70d1a141c4ed854f10fe14bc43e8006988b0e3406a85a298731d7c25b87830f0a0f1434c87290dba30e21aaca6914de296c1298c2514e210ec5318097015a074c1ea820b00360d54621ca611883196c33a89c5112e23bc120823f0c8a05245544c3d90e625e21aac43b14c6075c21283d50036093452f8219042e062c07c867714ca273444789691396223450483a9012e054405680a514d6036461e8a67063e0d543a68c35078a11a45f88a86987f1b4c34a4bf185f20a4c5f844e589ca0f3261ec75f09ee1e143c184b70dd21b743938c3b878a30e63468937186f28044ec435587160be41aa4c0f876a2a1c3b6876f181d30d64e4888b1306271444b899b126e24e443d887f10f226b40038a7f0a5e16e42be854e9867297c1268a5a97a72f4c4944c318a361552617c88d130930b605784ef047930ae20d8c298daa1f4a5dcc7ab0d1a2ee45084aa9800e2aa449b4c27871a299a612c43b14c60ed40c0879686b31a5414b8358984721bc4a6844498431d7c3c24c1f8cee))) (q (ReplayFast.packedGroup 6 0xe2207dc9c51392225c44588ef11a208fc07d81da99330154066800e992f019c183402b860e0c0401582aa992b020459a4c9386960d3c186831105020a1461d4c91887a13e2647cc0302e92e0e014812488cf2e0c533446588ce0f1c2324c8d9126235a645c1f703ea094a644c1af18b5321e4d585e2990b261c4114c83898e2bc2640c27f05e92dbe5b78a5c98ff06bc0f04c338e7a30ca63ec0ef16ab2d540ba4c7b92d61554449898898f32db40ba4c77988e05d263ac19b040131ce41088330fc531c620b86d898bb002c62e4c6f932a282c52349878ffa24c2447c88f130d31b63ee855496670f14599820098d7131409f8b6d02d931a6262884c98cf178c4d3890498cb14b4370855298c71cf4630c50b0b29317e21f8b7898bb00340554c5b8bc626ac50081ab10f2001a62cc52d0a562e544c1899d157e164a62bc1f515b931562858bd10b2a260655f8980972b16fc5ca85c08b4f04642d3482b905629d2629c4a518a310f427d4c4f8a56154a626c5a714d90e3e1c78a6690db21b400344e597a60dba22cca6709c61392227c44f08b20f32625c4f518932c5c0b64c47912622d2622c09f012a003a2a0c05b0a81310e1e383cb081a2854198438b8716299a3fcc7f914e53106432885f14d210fc53943918722299a61cc5650b7d08de12282370485066e0cd8006986f06ac1294c338f362092612c71b0f2921ee36c8694883b21ec20e4c2397e6090a60dc1c11833178c46189a79472269a605c68d1836001a603c4f5180e2ee25f6c66504a229825efc13f098a2d724cdc13d0cca266a5eec4c516f12f46376855492170fbc15448839106242a5e7c3c503822f164998a3911852ee6426884f0ffa2ebe3e187c11261266e0b688ab112e266c2e085bf0a5a2e56295898297070c741c34b7990e605d25bbc4c304852d866178a2e967316fc575c16f172a266a1ccc39914e1270616083c5120a28e449949a58052003a04dc0910136003a4c1c5671263178c3468c371355230642f87f0917f01b403c800691771d7c3c0487f894a13ea43bcb9b098e21ce4598b3909f121be06c80f106bf0d7c532476d8e861cf414846458d961afc2a944a98e8612a41a74639855e13441b84571861a132c1b7441d93b21a321aac9d70d190c8629585c0858f15a456e42c3855a1b62126c7830f0e209441186b90e161a6c5dc42038cba131c12141998126027400740a794de29a412683d50416006c1aa8199084a074c0eb80a714c22f740b988ab1162225c44688ef139608f433b86450bd208645bb41c390fe22fa053ca69033210ec53181d7084a029c1aa8a6d14de093419083d50842006c06c820301da086410b80db14ca19dc4e589cd111a223c458896902e613dc0968b7914ce0e4c1848307052a0a4c14b82c705863094162837d001e1a541e68571040a035a0ccc35514de29a41268167083a29c40e18199041209e20ccca6107aa082c00d8199116e22e445d886f10e621dc4608931134a226c4ab89c10c8a1db431c800501ba2f3c47788f3112e222c4558961138a280c4de817309ee19dc2f48bd1078a12cc1fd83fd0846206c04585e30f0e152432b85fe8c731db41ea801b033222dc43789310c8a22ec43b89c110da082c6058b83000e306402085e9047a23bc44b896109ee128c31c476d815e05a45c141c3849a107452e801b0496297c10c821701b6070c5348a7114de0f543b684270cee27144e589cd112e2234447899b116225a40b984f709760f1449b887b10f2001c022875b0cb217024a7c5bb0b821c342b5476d87aa2eac1fb867713962234458817317be24c449b886f10f6253443c844500d6001a0e1c24d0642029c52e824b14be03b453280db042e086420e8a7114de006c0b4867714d20f545378b8d09ee0fdc5bc8a670842070c539843d14c60e4c09c800710f221ec49b83c508d20c24183829315d5070e4e5888d11622724445898314ba0f5421081850faa1db4535860703e2070c09c800710da21e4437887b142224dc1e2846916c20f343cbcbaf14e91db61ea8bc5129e111220eca6914de09341aa8a6d0eda29841ea801b083a299409e8bed0432085c06d879697db298420e8a65027a0f54105801b01b2066460588b711760014059886f10ee230449889c10c8a2f3c47788f5112e22344b089c5125619dc2f48a610c8a108427b8bd1078a0fe4211836914c6299c1d58bec97a3124c31c4bcf847a090c1fd8bd0883b298452e83d50416006c0c280ed01ba066445b886f10da24c44d280070c8a04d460c85e9179e23bc44b88ab12c205cc27b841d091e29cc21383c4979f191411e83fb179d30661ea86450cee2eac4e2848f112e0f1447783fb04792ff604281728edb29741258a5f01da299406d821704320f5400d876d0f2f19dc4e589cd111a223c45889690f2d2fb653f87928f2f05cc27b83f717fa01ac0368a6314d60eac2e387968edb0f5400d8677139a223c4b484f707ee30ca053c35514de29a412683d50416019c053842503a61db45308bdd02e62cd445588b10cae225c44688ef139608f433b86450bd224ee49d85e3110626ba5eec3d5003602bc09a800710da21e4437887b114222dc49b8645078a2fb45ee810097db006c076848f033e13dc2f48b8c8edb29a45378321049a0d54053842500ce0f5400d82030432) (q (ReplayFast.packedGroup 6 0x29d242bca7314ea215c534485b94e229d442d8a6890b329c4537885914e91a0e3418a6e8d031a04537485d94d229d442e8a6e8a031404534480994d229bc4328a708a07140c53447cf8faa2a0a3dbc7d50f9d1dd640487d50f6d0a9616d833305490aae19982aa82570ccc10481670aee04aa092c2090aee059c092427994ce2b6452d412784120ccc2bb8167024d08be104866b045e059c276827884f7073c33584ed02ce08bc13d4275841219ac0e7822f02ce09d213ec2090cd6059c0e784ed04f91dc63bc87708a7f151429f436186c21de43ba47bd90121ef23ddc7d50f750e261c48a66958b29ac5628a6c8eef0d843bb477386c21de43b942778cd608240e784ed045e09da116c22d14bd0cae1958a66865f0ccc1974325864a29925decbbd14c90e061c08a6686ff0dfc533437786ee299a193c32714c90c7e532831f14cd0ca61948a66865b0cb4533432386462992198c361066120be4178a74905320a453a4385870a299a1c1c38314cd0dee1bd8a6686fb0df4533437986f2299a17bc2f714c50be617c8a6285f70bec531437586ea299a162ca67058a298a16bc2db05ad0b4e1698a66859b0b3453142d986c20b62168c2d114cd0b2e1658a6285930b2453142cf859e299a275c361045e13aa16ac2db06c20b520e6c22f039907260e7822f0391072e0e781ca8f7320243ea87b888c71f540e784ed08c50c76533831d14c9201e4038a74840f081c53044e789da08bc27344d994ce136453444dd94d2137453344fd89fa29a2274c361045e13b427444e394c2138c53344e194d229842708a6689bf29a426f8a6089b729a426d8a6084e7082427681cf02ce08bc13945218a4229b228eca6d0a3a29aa28fca6d0a3e29aa291c5770a8a148a435c7d50ef219ac276886a86130c2453141f183e22972136ca5d14de09b452d47f58fea29ca3f9c7f314e51fc63f88a72953729cc54d8a748abf157c53545638ac629aa2b0c56114d52b9e5398a6b14b62b9c537455b8ab629aa1abc35714c90d761ae8a64906320c453a482d905a29d21adc35b14c92b865398ae114e914162828a688bb319ac2bb87790a8a17622efc66b02ce1de42a285de8bb719ac0b385770a8a176a04aca6b012a298a052ca6b14b6029453142fd85fa298a04eca6b013a29720f6c1ed14b9028e5358a5b0146297204cc09914b5027e535809f14c505de0bb8a5a96df2dbc535408d94b6023453140a985b6073c0b380a88157059c0e7854501550aa616d82a8854f0b6c19982a688cb0b6c27687d5039e11922bac5770ae915be2b78a6c8adb15b453645978b2e29b2094c333041215dc094412384120ccc0b3812282bf059c117815e82c30d84117816702c109261248a608a4f15dc29341a7839e069a0d2c209039e0692292c5450a490d461a88a648237299408d8a5e822b045452f411994da296c08c8a648753299453183a914b50e4e5338a650726298a1d6ca6514d20eb4538439594ca29a41ca8a66823f299408f8a6c8223296c0888a64872f299452d839714cd05961b0822f02c9058e1b0822f02ce058a1ddc3610ef213b40b3833307750ee61b084ed05b6059c19983b8877b0d8416d81670ef213b41de41838306296a08eca6d023a297a086ca6d021a2992083ca6d020e296a089ca6d0226296a2e4ca6b14b6172453645cd94da29bc2e68a5a8b8f29c453585c714d9172e5368a710b9629ba2e7ca7114b6173c536464d8c9a297a2cdc59b14d9192e52f8a750c9629ba31eca750c7a29ba320ca6d0c8229d231dca6d0c7629ba2ccc59914d908ae1158a5e8c8f29b4537864714e9190e536864314bd19265368a5f0c9229ba327c809041219ac2bb864e8cfb19f453746798cf229ba334c66b045e19a233dc67b14dd199e530866714dd1a163428a6e950f299c52d8a8714c91e563ca8a708f271e4c5384869901219ac276877910d1219e40484ed0cd61f5443343a394ce29a41d18a7087370e6c53443a194d2296c1d08a6684bb29a4530825d14dd218e5348a7310c629ba1d9ca6914e20ecc53143b794e2296c1db8a6884e3296c537827114d1045652d811514c9335e41288230f3e33563ff83c499a71f94668c9c9199f28b45154ccd8e721cec326ca750c9a29b2665c17502e2020409d839a999305d40b88081027e0e6e531839b14cd331e042808114d6180e3018a5c998b020c0ba4cc38c021814535808314b9330609e8170997f04fc2b84aeb95d61702224c45308920f324d3c7c30f8214ec2f189a712f132f63ce879b175d32ee3ce818b196d32e611181d911ca29144674cb783c62e8c3f34cb585660ac46054893912624ba659c4c7196304f43328244995f1e14656c17119572834459c9cf116532a60c48252994f328c3ef4ca5904620943ff8ca38f3a1e7c49d49a5818a2692650c225044212ac64fc18b127724ec1e24c9d8276135431f48978c5619ca446c6b7079a121c240832306160c042828307052a019c04b8c45001e296c535803d00aa016c02b86d9111a29bc432825d10c629c45308a730de604ec26a875d0f0a2ea41b7488d8f7e296c3e88a7310ae218453a8a71193a1d74124824f0ca2297c33a8b35138a272c0988897111a29344588a09108e05d43c287830ffa039c34c8c0a8fa31f543e84c9d94c2326e09d88ef8cba2cd2445c31d09b2) (ReplayFast.packedGroup 6 0x19d44e8896d12d633be26384f899db10fc5d94ce38302338c18483eb18692e165c2867498530f1c1e487b110a611343f98c2919cd33ae33b8b1f963e13ea674c43f14d5339e18183e7060d0fa61f483ed0601339642c8ba499c70fbc61a4ce1852633741af8cdf81920d5a66ec5450611336e2bb879499b3188c3168859106128463d68b431421333634689fb1442275a665c7c1109d33264e389cb148a282c4c98a09199129c62ca850914e12b6e5548ada99931c9c3be870d0b252656505899494a728ac5168a5290f724dc56d459b87d60f9c1ab835f0192115422b83c7177a317464b830300521514007805b10f620bc66486b50a46166a664c5770d2a1f4436c487b878e184c3e8883110b2332435a857710f53326291827d0241331e09e8aaf19872d6c0b64c9795020b1434a800f00661ad262ec111012e003c1628302988b1b843f24c438dda1eb2620c0f9175930d64148c258c2620c2607c0ad001d2fc625d8bf097f319d44e8896d11ae078c0c283f297e313042638bce926728e449983c497db14ac2978bc5837e2f141e24be585322f26162800e972325a45b9cb1d0ce929ae5c684f489cf2dcc1e383c90f1e0c24183829b15021a541968c27096a139c5d684a10cb200341e3867513a225b44b584f5087e18245354b73830a2dcc03380a1087e078c4688a2d13922e0e32c867496e70fb41844a7385360c22538c5950b26142c4c14a6f8aee1e4a535c1f1039a2192534c43f0cea33443f34a678d9e1f4a532c3f1034d297e6668a5e94c7332c5344a61999229a2485ccc714dd19ae5398cc314dd1126539844914d10b6e16d890a81f719ac07d4a5d94e23104537457794e22dcc533444f94ba113c539454594d63114531420994be2fb453741678412059c2bb8b828a8315142a041cf839e059c2a28c5c918329bc53888c114e5116622c8a60910f298c4438a64959f30d4530488b94ce29a44458a6488cf119c5324a6d992e298a52dca7114c62b3c53245a794da296c2d38a64911b29946218a628667298c532888d14d10666535819914b900ae199802b14c5026e52e809b14c52cee6128a7094ff299459d8a6286b329945338a7106b2298a53aca5b14c629c45328c0f14cd28565328a6714e229fc531497194ca299c50a8a628f2f298c5398a7512e22992276c79714e5025e52d809714c5029e33584ed014d2ca65388a5b17ca29aa580ca7114da2fe452d4af394c6299c5328bf114c1054652d815114c12b8e5388a5b172229d256cca6d15e629aa568ca7114ea2ca45344aa794e22b44532476f94e21dbc5334aa3954629c2402c80514e91f363e68a728fd71fac53947b38f6629ca3dac7b514e91ebe53987af14e91fa63f48a72904f209c53a41e583ca29721c3c38714cd071e0e38a608f6329cc3d88a74834329740d08a5e8347297c0d18a5c8897298c2258a5c88b72974534845b14c5115e539845714c5115652e845514c511865398a6308c22972229ca7308a629a222fca7314ba117c5344a8f94d62a3c538460794d629cc3038a5c85470a8c532429794ca0a5c531429d853a298a150c2a114c90a6e14d8a62853f0a7c532455d8aba29aa54aca7515c629ca180c30114c50c0e1818a6285ff0bfc531429394c60a4c532429594ca0a545314307860e298a14cc29914c51146531845114d1111e534844714c52a0e5318aa714d11136539844d14c5028652e80a114b511765398a6308ba29a212fca7104be296a2d0c5a114d916962d28a6c838b071452e453d8a7a29aa047ca6b011e296a049ca6b01262972048ca5d0122298a102c20514c1054e533815314b5055e533815714b5056e533815b14c10576533815d14c1055652d815514c1091e1238a6082b32984533815914b50e765338a63073a296a1d7ca6514b60ebc53843a794ca29a41d38a62873329941cc8a66873f299c538839f14c50ed65388a63076a296a3c5c78b14e10e965338a71074a296a1d8ca6914b60ec453143ab94ca29c41d58a6289ff13fc5344a7b952a29b22d1c5a314d916762ce8a6c8b3f167c53647d594d6296c53d8a6c8c0729ac3018a6e83d707ac52e41ef83de29722acc55914d518165398a6f0c0a2972300ca6b14de1804539460b8cd6073c2a2860a8c1b073c33587d50c19182633585450faa18223f6c7ed14e51fbe3f78a728243297c536812114c9045e52f8a6d022e296a1a9c35314c90426532810914bd0416532810514b5043e52f810f14b505f60be8a5a8207297c0818a5a821729b40858a5e8f1b1e3453845578aae29aa2e2ca6d14de171453545d394de29ac2e98a5a8ba329bc2e88a708baf29c453785d714b51e3e5388b0114b51de63c78a708bbb19ac0b385770ef21772127ca6914c2093c52f425994c2296c12c8a6884ab29a4530825514b9095e5308a5d04ae29ba432cbc914c109465308a5f04a229ba125ca5f14c2092c52e426994be29a41348a6e84c3297c52e826114d1099652f8a5b04ca29a2135ca5b14ba09ac534426f94ba29a41378a6e84b729bc12d8a608cff19fc53741e983d229720f3c1e714b905ee0bd8a5a84c7297c52e826314dd099e5378a5f04ce296a0bcc17914b505fe0bf8a5a8303060452d47898f1229c242aca7314ea2154537486194e629c44308a6890bf29c4539885f14dd214e5388a7310a6)))) (q (q (ReplayFast.packedGroup 6 0x43c554885904be150442983cf1a460a6c184842108aa21bc684808300ea01a46708d0b141622c468181708a4318342b0425f9552150408788591a461ed414d8d1b0d6a141c32c867513a2272c4b68a0b12d6235c4c2825f0612115404185d50a9e14ac694425f9552216408785411a46346c69386590cea272c505898513a225b445a88d712d60a6c3da86b50a42141c1e780670baa2cd40ba854f027a03642958d290602285402c825f0156092a694c3cf0842115427c8bf103c1349e5548859021e15046918c298d1e30a2692c61b105d348e3a685770cb2131409f8675166a27444b68067125e339c690c2ad06e1346e3da829b1a2f147435a45418a82043c6848d1705261e5403385c70612020c22a4d179a12019c2a0810f155221641e787950b8e339c041865908aa19d418489d1138a0fbc1f6829912da293c4b588f9116a293412f864d105e1fec63482c5001e042c125822d098e04f40f98242823b04740074d09821e2aa442c8853079e345c32c8675166a274409c813312da25ac45a817501d2001c68488789a2f043c554885914fe341e06c859b82ea155e32c8d048a832aa442c855700ce15041498309084233d42cd4541821e2aa442988590aae019c1e780f11a16282c4588171007e1504184842108aa01d4681c659026619d400389d110f225b4500896b126e341c27c45418aae043c554885901e20f3c42980671a16282c45881710a820a6c34a8299025a2aa4673810f10b2214c32c813f027a19d416289d1001e25b4196896b184e12d427b84f917bb128445fc43f0495155e554810f10b2214c1e78d0307d2043c149855706110fa6554885910a6043c1e78d0305260fa453f835700b200a4064800e87d30a4c08783e917f2221c2abc86f08422f742cd4541821e2aa442c85410aae22fc5408ce717f2019c4178d170c4612d41c7812d16bd22fe2ab85410d2622fa680c06718be2dba45fcaa9098a043c42c8853079e345c1568d1b1a0203c445f8d1d1a3f04fc4b688b502e1347652c89d1134619643b5813f0ce617044278625008a269a68dc4c5021e3404078817511561dac09f8a4f12520dc2680c3c91a01345e554810f10b20fa46738bf900ce20bc3118d1712da34664e886590ce5345e4b588b509f205d421080f1110d155e2a0810f155221643ca86590cea27444b6892f12d622d42ab84c50ed604fc67a84f706de0dc40b8842106720ab43e8c2930601155e5408ce717f2019c41781750b3219340768a7e8a832aa442c8853078e1fec3ca87d10aae171c32c8675138a293c5268c691502339c2a086d88aaf2aa43fd8859021e155c67382ad1502131432c876b027e21341b88d15912629622abcaa9078e214c3e88795021e155c42c4d039a1603c46814d01852629fc1ab80c90661155e2ed8b6f0aae10fc67a8a8095530f1c1e48aa90f6211343f987d30d9e1e4a2abcce70aae1b62291c02d0a452aa66808aa9174a13141e48d15052629fc1ab879301921c741984d15821e172c0788d0f1162282c4b384f71a2713e4250843f04c5343e09f81709a03343c6808d118ede1e4a680cd010d29343e55187929a1b2d640b84d09940224dc6844d03941622c40ba4ce38526338a45fc4c51a1603c450588b102e205d409888bf10f2280449b89ab1a0625a44e789cd0cea19dc32a86250bc5342e4b389cb0cea19dc32a86250bc626b44e189391a13340c683c4bb09820f12681c4f909ee109c24783c4955319645548d031a0b22c450589cb0ce9340e0878ba50f26171c67080f102e204fc2bb8d018f6a30d2670c3c9052629fc1ab8ce101921c74198859a95531964087867513a225b445a8aa9052629fc06c817102ea04fc033859b06112aa608786590cea27145278a4d13a225b45548cfd8bb62e92554c3cf021e25ac45a825f0c9a20c441687b50ff62aa44268cf38e9a1e4a554c4c514dd097e25084f701da12ec2608171030305d41e28139026601e4554410f8302043c12f4bf987d60fbc180410f821e028404b885310b210fc5fc8cf3098a131c53a86590cea27444b68bad12d6128427d4cf3821e028442c8853087e13e44b489cf139a19d432c885897f306043ca410f821e339a17dc4b5098a131c0ac838e821f060412f8181078e214c42c810f00ce023405082f905f610fc3ca86d305b215dc32c87b517f1043e0c08795021e131442982ad0e9a1b4c6798bad176610fc27c8961149e24a467cc14d06e133ce262885919e60fbc149829b09421a5427b87190cb225a441789cf0c4627343384cf3898a2164184842107d613e44b489cf139a30a434a87190cb220bc311867098531a443bb410f90b20604162879518520e142bb81830536040c184827708a9040e081810f001d338e5de83569853214c0c0815910ca10fc42c8bad03061e5455185770f6a0a6c1848c970b36041c273c4a10c5a33aa0c0c5d70b9e06046148cf30c5a19dc4e8896d12d6338c3c48ce719f233f4210830905260a64250800f09ee131413c84e698d31dac6344cff87d60fbc17f4cfd855a175c67985cf0c5a19dc4e8896d12d624bc162876b098a0dac27b830b09420a4c1ab4cfb898613da67cc5d719e6173c316867713a225b44b584fb094229fc0888105001e33d41624cf7887e33d632c84c5170933ce2eb8181185233b45d68cf18cb6) (q (ReplayFast.packedGroup 6 0x20b424285050f76117269fc62b0c5e048269dc3330c461c746a8862b0c5e048469d87890b46035469f83309a770ccc38e8d510c5618bc090835f052e1a543698ba50b8e35d454183311a760c1a6bac6231a7d3546311885b15a220c44168d650016032406a8d7506be18b414b8d50866735dc6bd86230c5618bc6ac812106be0a4c1994d7b9aee18ac3178d7982420d6a6bbc85b0f25111e1ab8297049e1c645688c3f088d35d66b280d1021208b45328260888f0d5c1ad82970212046c34a86d10bb615141838065088e072422d4d73977a0b1418e837f15060c041498297079a34ac34a45798af2153a6b8c3ef0d620aaa6b7c4d909ba0f326b6c545060535ae402882c9ad31f3c1164d67819a0d6a6b2c71f09120cc26b1cbbd06b535866b082951ab6003a6b0c35f0237042408d800e9abb0b146ae4d5f863a0d4c54182fe9abb2a0c1834d5b821235226acc11b15d9355e3e1893a934b0e241c38577052e2ba4181805580aa2692015c02b0d620c026aac0c5070d354e2448a830f260dfc2824d518b4a14942e34c718a0a0c1c2428091079a09d426f488d9506137428246d9858a15dc34a888d00aa017c18384130db122361c5888d18e2353e1a983009a9b1eec4174d4b821a352618f835a9a8f047c57642db8d620b6a6a2c6b105b600e430d85a49a7b0aa41f6822d0c3a34f260ccc19037d31c61af835b05260a5414b831d177a0c7c1e6800f0d2a2dc41838c9900b631c26a1ca7d0aed34fe1e4812106be0d6c14a8487045a34e60d3826086670a5c69c8333079a35043ca8d3f0b8d350616482cb001e0c9c34a4d3f860e34ec19887211a7b14942d24d3b839e0982199c3cb06460c940078695059a0cca69cc5010f2532661c48c99071d34ae367830700ae107a577c13d0b7d2a3639b87829413181c2b049ab8526115418245418da60b5a273c0810dea114e0ba82fb99561e12094c4530f62215c3fc410f84b205fc0bd825b10ca05f4094810f0876150457789ab151a1bd437b87b109ce04140078a0909f20bec0d283f30fde184c293855f0a7a1a5440288288c27184c57042fb8ac2018c29e8357098a0bec66fcbbd0ee12a363168c1e8c27184c4144a0992d2273c4e68d2e9357096412d8865021e10ec2a080d90232128427d896312ce25a45228a0b139e247c50489cd151a26aa53cc2ad00c926ae4d58a78951b1bac36f8cdf0d1a26ae4ec8a0113562a3266fc72906961c3c3c14a798f0e1e1439a8a7895df036431784a509f6258c4b48a45139e239448f89cd045208940c38d2f0232041c39c800f069600f4695454184b22194087825b15de1502515c73d0d4e2092468cb1f0ce520d63f188351041150612c8865021e10ec094817d04b605fc06c854110a6337c08c81070942003c27d803d12ca28b44688a2b1a6e1e5425084fb12d2273c4e68965145a28ac4b08a4f149a258c522891f10a61d3469c85770cb231a42628671109e332c31487c519261c145d78ab30d321f9a69cc7b51a2d34de04386f903c2078c3f284090bfa062c60d4cdf84b61504429825902fe05f466f87949a631284675454182fa05fc5d2410f825205f40bd817f04b215044e889cb12da282c4b58a091a621294250810f020a046400783c919ce0b14031875f0f0a0c241ab845706621bcc3488d338a4e157a2a0c25b0cee05ec12d886502fa04a40bf82590c5a04642508d3112c625945228a2d123e28ac6738d3315221502699c3cf079234cc69ac44d061134ce21f8d35001e018c69986f30a4134ce21f87e50fce34cc33b4d35820e139c0824d3381b218b408c8ab3151217d433a4d31825205f40bd82590612248e21084fa8253219412d825901b20f3c13f81290c5e129457782931a621ce41a7891f124629145058963140a23a452384fb045210fc0c5824c9a6309640bf825b10ca05f40948aef05361294317867713a225b44b58bf519b534ae23c80bd18e9349e21d8cea95df10ec25287458c5e33aa094c27f10ca096c0bd817f04b21d14693874d025210ec6968d2b0da22bbc08c82a70d221dc2577c74d1a621e0c36883ef02a218b439d81050542003c34a80610e3220bc33b860f0c2a2744124896d12d62bba698ca0f141225b4505896b139613ec25081191a5f18b433b4d2d810e1bdc17a8785121a28b45034d2b8abe1acc1538527023104a63a2817d04b605ec12c8293094209fc06c8d2b020e04a2695c62d0e7619dc1a789c71a53291448f4d2784b205ec12d886502a205f43a28d270526128469684f7096a04a40648d2882530a4c00781291a5534b6149827f02fa05ec06c8963148a247c1a7873b020e003c695c29b07de339c16686410d2a20144174d278876349c153811906a618b433b89d112da25ac27c84b51a5313146134d278542348e25084fb1a3725a4685c9cf139a2e0a684c30f19691d160be817f0f2a05f40bf874513af214c5d2474584b6219412c817b02fa150421d8cdf04fe036408c84a1054e13ec34b896312ca2914516891f14560d3c1a287090e8a27ec51089d70d1a340e3e086e30fc9337e12f843d07d21ed466f86b509ce0a820e5c1cb0491337e3da80330d66337c4328465034a0fca66fc12b19be0492670c61f04592aa630287f8916b2d9464848b19162078c50588d287d333d42bb425f84be150403383e88a83) (ReplayFast.packedGroup 6 0x216c5d28d65105a1664541817f04560494004816705b20bfa0b0c163001a058256ac4d515a91b6600686d89aa71cf46ec49218e7e2482695c3a31aa526961cf89a48bab01b42ea4af387262bca165c2cb1a5532fe3b58cbe98bb0e7462e4ad795ae05623e8c3930fa10cce042833299c712945704c4181e231025fcc39319c52b8e3c78ae28c271ebc309402b97f200aa446c3cb111937d61cc8d5a99b318dc66c4b7782762dda104c65904112b4e2648ad295cb0f645724a97887a2a5a445c395111529ee3208a7a9be70e645d245a78b9e169a6f8c39f17492c064298b008f2f115c3cb4def875a2b42543c397150d37b601b81a49bd713846134de982ba003a08ec10b0239379e076862f133d37961578c1a98b731fc62d81e09bc70a0417a4de1835e195c1224ddf8f86213a6eec2ab06052456033816c91f328e448a48e583e6089246bc8e30ce207dc0fa89c713a229144b688e511f2235c6edc229048a074452148e3844a090c5cb88e29bb3142c6198c6f0b29374e26a8671126e27143e087691297293c4a54cd7830e08a2526c52f0aa526062ca89810aa9290e0f081e3035a06ac0c4818704a50b1e2c982c70b2927663e287e4939b293c3df894b949a213a49bc65d0c5e19c44e389d1138a2734522896d149e273c52188d7129626ec518882510461e6c3ce87fd130e2ebc34681af13a627642ff8a35140227ac49b8cd7085a134c63f87e508160b8c2a486fc933f07ec0ba48ef827a23ba497c13d0cb6374a462ca2111890b0e3b589d1139627144b68a0b149e24bc4cf8a4d06e21704161884e9baf2d6c5574dd581220b141834dd38c5637463398dcf96b605c2490c79b050a1bbc1a786ad124228b44f04dcd8f7e213a6e5c3110ffa1d8c68ac84d1a2a0dba61ec68d0a7630f44ea4dc98a760afc6e3c97d138624226e2c6bd0d1a1bf44e98a3513d5370e15982af18753706294855e92e718ac33b4929940225ca48fcd9f115a22ac5228a4f123e24a46dfc639192536f62af830319ce147c1554dbb810205d2161c5290f7e0b0a6dcc111001d26b64d685e29b6f31fc0f18db583562b7a6d9c5930ad2159c6054db1885a36be0d681e09b5b0c741ad4dab88b60c1a66bccd7093212ac1e24da9859a0c0a6d3c6ef15952a9e55380830ba129b60408a6c9b4b164c2ca85670ad2142c2868c0a92d71aac4b54cd5852634d243cc1ad035606bc003887110f228e45008a1d126e335458147d195021f426d1c7d30fe5368654f88ac91c3080418d88e11386246a6cfc08102d536764cc892792da249a6cdc34b1b3334a44564d978cc6091226fc4df06dd36560a68b949b2718042b14d918bda008c0cf44a9850212a249cc9390789363e2ad856300b6150a601cc031b1b03c40ba4d8b827e2cd262cc18903161eaa4c9cc590b8126164e389cb148a282c4c989850aa614b42958a709b0b10a41794af9946a2be2436ca3510d935f62b286209a9b31dc4e84d09827605c226fc3710622342226dc4db09bd2cc61e28b3112ad31c63058b4489bf137c1e6477b8ab61dec2b0496b8d3a0bd23bdc02d0a4d0fa632e84d50276090a16ac5c7174900c63118c7105aa0fa4223835f0062214c5d2882d1aca176c6be403180620fa42238d4d098a0d7c13f8c71061636143bd80670106092c09d8aaf13a225b4497896b06d213e46c3c2ad08420c1a3bdc0311a9a13143bd84f9087e326c125477b8ef6259a6c2c0850df210f464882f512ca2436516890c9a9b31c41858031027e13143b5836f1aa224a410e8a4f1a3b22ac0b843e9888e0b54638862307d218b42e385a3189a14745d2872101aa214c6b28331079235321f4c2d518e2188c1af83e9105a20c46b284890d620fbc00580d1079a0aa41168d41034e079c0f4830687d30b54638830b0062214c26283e90b8e04fc3b5836f0c7e24bc4b68d1c87d300c416a84c518e20c2c3ca874d07d2019c09f863e87d31e5438e885306be36142af86b30d2a0fa43698421087a0c1a6c2c71d0da21dda6c0c5610ac61b44359869485ab360469f862b18e2188c16a86910e4236142d242d59b0234fc317862b18e2188c6c382d50b4a3626359835e85ab1a3c06a833107920f2c243822d06be14fc01a81a703ca0a5c007824b03ce0b540b080649b0f34fc317862b18e2188c34a835f1afa0cc41e48487045a00d40d3800f0552026c0f482cd060d36161af80390a49360e2d18c4d0e4203541988487045a0d7c01a8d7a9b0334fc317862b18e20c2c01886230b8e168c6268ba50f2a1c8406a851d0a3e1d341988695098a219c1e48487027e1b4431f822d00ce069c504492b941624aa6bfc5bf1aef15942d14d17852e345a6a8c4c50cb234f65c884f69a77201c1e64c7186b6111e06c8054882b214c3c9433380ce020c225830680ab04fc32c8d0502e100c63118d3d10b620c469d835706b600c416d83331aa20d5c311885b10620d6c01882db105a0fbc1e68a830a0a31c420a862d060e01542234c7195060f3442d8121021a003c1648c709a77188c69e885b105a20c469d8d650016032416d835e9a7b188c315862f1a7e0d6c1af8d3b1aee35f419886910e42168c2d285c7007234f26bec00b01aa168c2d285c71af71acc2924d778792121c11682611aeb00d40d34d51879234ec311835706b60a5c69f885b1062))) (q (ReplayFast.packedGroup 6 0x374c338872d0e7e271c4e28a9f161e08a41128187031607d43b4c88117721da43464e2981a6045c08c865d098e34f62508d3c926f1c141a545a7898e0d0632e8e4c81a7173c0698ad10b9e034c72585a70682034c2e7826b0cba19d44e58c2f1c5215dc34b874d138a2c3c4e88c8d122609940c1806718ca396c72e84cd09a62edc20e8937174a140450a835f0df211046404937895a1cb449b4e5d909a393c3fe841c9cb710e4728c18903c5393e427884d17721f143ff818b1ca22eda069c5cf0682060c32e84c71c9e275c33a89d113962d3c6468c2f01a6324405040d380ce10fc13b81e30c9a061462685a3045a141c06985550df2025a727c65d098e393c2e783410cba19d44e28b0f139630bc4e88c8d169e060c03385a7098e391c13b8e5709ea078c0f084a3093e124c0d781ad1ab624cc57c8097143a22dc6c887950aaa1d343728e598f96213a72bc9c5161e272c60885cf084a10c421d80970f2a02b43a68577109a1a5c3fe87ff078a2edc4c5841d0ad6395629685b88b4f05342e785a69ca72e9431788529ca310e40f14e4f976639363178b2115e1169e32e8ced0ce90d061a0812d0cba173c33a8ced04f2173c1af80390b4218442d34ced93a2272c4e287f718222c3c7264ca988c20c2261fc2950611253e21d84f88683173c6768e4b19da173c5688341095a09921a0c65d025a19d44e887f7139630444e28b0f1c9a09e4008826b191a271c5858a9f0682133426982650c5e253c11f8223044a06ac0c480e104a5253e26984cd046607d461f8439129d30fe52181dd00e232a21a0c7f70cba090c1228de1035606b4132862f03ee30fc1a08ca49c9b1dac26a85c10b7e2134121852d0a5e159405f87110b4215ac707898b00220d5434b852499db173c72689d7098e04b432e867513a22d3c3fb820303e633b413c8e4f09ed253e5fd893913222ac4297894e9c9f1284715822d006e3132676c65d0cea27445a78cf51c3e33b2726c4c70cba128c69e4e4b90c22e9246bc4d50cba19c44e887f7048a06b40d58de1048612b46e981f7187e0d06651843903120f941a088d69c931d343ca4e478b9e39164338ba49c8710ec5c24e4196fe189c6434e3f8c1a2b1271ec283069d38ee36b8ddd99ce377271cc97d144938de28f8e249c6b060c0338bad0aa6078c0f085550a5614bc0c384091c67146c718c1c1119625da717c4c3192138b621f88649c57128c250864c9c53173c3ca4e278a3a389630885a09c47004426f4e218e16208a70fc4a119f5387614182f49c3724a45db4e198e721e0a70bc5070aa9385604284529c2704f406c8121198222ac5cb8b3d17c2090c1b78aef017e07dc38a83190ad638464c7891a9c1f22044c8856a8a730d5429c88749c1b020c7014e0b8dea2f02704c38f1c0f26f41c34e058ada2b12701c6f30aa938061c38c270da61dc26ffc6f30106114a6fec7af0a4937ee3ac8753156d37e631485e29bef1bcc6bd4d578fce1f7c2168d569bb3002400681229af7293c33a4d738226041c0074c5d935a28943e54027830e0a0c0134c3f8ce227443fb8c31848609140fa81f7035a094a4f3c735050a279a582c673149f2c143c24a458dd21b7420e4a398e5228de3a98782946b05d40b980dd01d204d45bf4a2d80561fe2510c099001d287e5e3877c9417110465d8c30940304ec4fec78513ef32ac0b949f593c231324f7c60110c61a124f4cca3194e26b45198939087212ac0c483e493cf1dfc4d48a0693cb039c0c3816b13c7368411449e186120c1c3598c3e88ff13340fb84990ffe11fa4efc7c30fc9277631d85a293ab147c62649d3821a047c00749cf807235ea4e1c229104a0624126c5ef049926fe53f89708f670a6c3d983f285a7190c2d142d185a60b44007829f07991b661d586d8937b0e546b9495f820a3172446c39b1119229e4af88a69203257c480491d92be2472465c95f119526b64e189ac931f270c4c7497d938625f24bac9c312e922a64e188a8914b270c45248c9938623224ddca0113f926e650089ee931b28044c6497b940225ea47eca0111f92276500889c9233280448c49079402241a1aaca2106a924d65108934878b28841e24875944221d24dbca21143d254e51c8952800f28e4003496d947228da46dca3911b522e651c88b8929328d44a44903946a240a1f2c96d07c9009e4b6802691db25b44764943939e250a4cbc9cf132d26864e789a091d7273c47549b5941626d24d8ca0b136126a651689a8928f28b44a3493d945a24f244fca2d113d22165168884845728b41154717948a1c5a356ca450d5917c652285f0912b291444a40c3948a030a438ca4510e126ce52789b2928b293c4a24053949e014a38bc9f50e2d26d64fb87168d9b27a436649b393ce1b32356c9df0d5926c64f186ac935f279435649a993c21ab2346c9dd0d19254e4ea868c9293274c34645ff937e17fa4a3c9bd0bfd25164dd85fe8be326c42f84943936e17c24a0c9b50be124fe4dc85f0927b26cc2f845e3935e178a49ac9a90bc511fe4a9847e88172524205489f928e102a1f2c94507c9225649e83e49123250c1f2488992820f92442c93f07c90f1649a83c48187227c0614053912a014a013c891004d21c6442802684572224013400790e2001a0b1c3ab14fe0a4c1ab80c907920cc434983c704be) (q (ReplayFast.packedGroup 6 0x323461781b3084a10c432c8e57097624e44ba8b0d156214bc4ed818b1666088a586c0f319ad06ce27a8a8b03c6078473284c1031206c60c58939156206cc4d640ff80ba09641a085cf00ba21942628bad01fe10ec27c89d712c625844b28969094a2c2c59e8b13163a06c207fc05d0b9e2c3408c8bad098a0d044328b01136e18bc25289c713a2271454f8b4f161e13d421084250862196463487ff1272229458f8097015a2ccc1128223003603fa58fc18306120a540a84b0d8682173c725805d10ca2c3441cc43b19e906c604381e303c218bc7328189031619c432a89ad190e286457e88390ffe24e40d88639055e2dfc05c836a961b0d0458084a317ea25a458e89b786822c0402e8a9117590d0602e834104b10cbe243832e868301744328e2d0682034c08b81191ae6128401e89b709f625945898ccf1a6d26de02e81591ae604640838113022e219404b82c5021e11641c7838715460cbc1e58463060d19f60c5862904510d062e7805d1c5a219406981590306019c5d683410cb219d44e889cb139232346178ccf03c6062c723867d0df2155453487e50d4e38d233ec15904be025c22c8a7512e10d0602e8bad1c5a348a0e4cb1f0ce9034e02e8e2d19e9017606981c90cfa131c02e811705aa217c1a0885280bb034c0e4867d00ba217c594467d90c20b5202ec0d300ba26dc33e80a294f31ffc42549b78392173c069805d14f2181c33ec2770c8627d202ec0d30392173c02e80a31412060c02f879503df1b442a1405d84ee173c263865d01a6072416a879510a61d3402e8067011e029404c800f087602b427c896112ca2e5c59e8b0f162621340a682031bc218e433e405d8e9a131c32e8183025a07bc6b3816500ba017c2b0855f0fde147432183070b4610ec38d84f90d2a25844b486b7172e2cf45878b1d1bc218e442786710c4e31720f7c4c70cba128c27b8961172e2cf458782031bc209142b8837106de213c0d686c9061e07ba33ecb0d03c507be0ff87cb136e23720e4c5cf039239b40e480d30b9e07bc5d2867d020e35cc0478681126d2b463b38cca8cfb07242e780d303de2e9433e89f494f3060c44fcad904f107be26380d303de045c08c8d730942387c01e896112ca2e5c59e8be1161e19940a6876b048a090c4278ccb06e20dbc2b885fd03ea0c442e0853b134e30f44bc897f0f42001c4658289113e235e20281be913f10fc0d6818b110a24ca0f7c1c904da173c06981c904ce339425284c7087e07bc27a8067011e02644b08965001e2e5c58980ad0cca053412181f7148507be2e780d30392060c5d2867d0d02168c0678e048393034c2e7865d11ae2e940f7885b15a2036408b8113023235cc3178279095a00f4047826b0ce2271c4e48a9f045208947308187031207dc0fa81af0f862ac449c894707ea10b4269889f0a52072453c4ad183de173c06988d7174a216c32e89f50c4609ac132867113a227146468b0f15a2019c04780a50132003c2208795015a290c3a684cd188b1ffc4264ad1830638dc13c41ef81a6235c32e84c715a2036408b8107023235cc13b81ee926f1e545518ac483df023c25085cf0f2a1d345518577158a1a5c0f78dd5087a13d44b1896112d234a45878b1d109e21343388629175e1c4c49b4ad18b9e034c46b8ba510ce19044fac5cf0faa336a46bc9f504d627d446b8d73007a045c08c80d91ba527d62e788d7022e046413b8e451ccd235e4fa826b188a27d43b5814d0b9e2b4426a865d0c5e19c44e8889311ae377e1ad830b06dd235e26a865d0c5e19c44e887f7048a06ac6f089c7153e235c0798e60988b09944fac0d30b9e311413b80a3030639144fa8e2f0ed6135432e89611cea2c3c6ef49f58c821e542d180cf16762b140f789f49ceb1dac0a684d50cba25844b48b9717c22c3c58e8245109e19c43e286230c52168c60c8565009e170a733c76b029a135432e8e1f12c22e5c59e8b0f048a0dbc1b8857118d2213c2fe804d0622101440181bf1c9b232c5204c459766173c723864d0b4615940698c4d0a3e31141ad80d5001e023c3068e04988b10fc3b5814d09aa197427c8961172e2cf45f08b0f040609146f0836f06e215c42e18ccb009a0c3c4bdc1ff0a7625ec46f40d38b9e034c73780d30b9e39b406985cf1cea036408b811904da339433284a1098e10fc27a89651c9a333c4b18a9f188a399a73ac4c701a6173c133866504da10fc67284a509ea25844b28969172e2c4c6678e4d1cca39e412182451cee39d273cc12d0292050c0c18b7f00ce078c0c58c869ceb090c12281f503ee06ac0d688811486328c2f181d11ce939de0fa81f7035a290c651854b0fcd39d631a89429ccf1994263843f09ea258c4b0896516162e5c5898e4d1c52178c7338e73828639c60fa82429cdf217c5d24e6d90122e926edc8e303ee07d44b1896112ca2a7c5cb8b131bb526c639f89b09b07360c4e78ae89cd731fc2a485fe988b1cb439f8c45031618d41144c45935a2ebc6228ab69cd31f9c65e87e49ccf10fc732888100e2316a732c18700fa078a714c79d0c6a2092069c5cf1c52392c71485cf01a635cc135803d022e046406c865d0cea271c4e48a9f1c9a39845684e638f5a146c4ba8a189cc318bc2568e5f844a08a40fa8ade9c9b06bc29587c3128d374e2e78e4b15a2135432e862f095a) (ReplayFast.packedGroup 6 0x18bc33b89c713a2272c54f8c47185e19f4586816d027204cc440897713b614ac2f14e8380ba394c04180d9198e093a5ccc0831b7622bc589890d14262e62740c05d1ca639ee0418d8a97331be4220855503c60bd44b585ed00460a045cc4e5381b2017412a8e31955e27446238cc09a9f1f141294501886e1f9a268c5c106da14ac1878aac84fb0d14188841c81ff017407f827d09a2021473d824f174a110437c885b0cb219d44e889cb139232346178ccf1cca07842a989df1b4e1f94505804f0f8a38c226bc1a90491134613e8ba50a0239ec02e808304fa135c07f8d4f054a00c433b89d1191a093c72d89c5161e1e54729874d039e351c1ad800f0e3a00f473f833101ce036c32c8469156224e43e284d1109d353e02e808301b2274c73f84e11be20b140ae85011a9e0e1a73fc05d006219dc4e88c471cfb04fc0b64e7b81fe09f412a4e539ca61e5273cc79f1cef1ffc3fe8c3a9ceb11d41004e578c4e178a729c309060e1b4c3bb871b139e168226bc27d01fe017426b8e478106095226bc4d71a0f341c02e4dd39a3e274258fc6770cea189c32a85e289af09f402e84d7010603fc12a44d789ae25766c5805c89af09f407f805d1be2216c6f38b8313a2311c0ba84d7139630bc2aa85070c86313226bc0e901ba1bb437087950e9a196433a8b35138e271409c8b0b161e001c440895d0d1a1cb43fe884d108e1f5c3e2881f092e135a13ec05d04fa374c5448b1e9c7f30bc2a94a89887a021437c80d9024205d44cf88af16b224345098ccf12ce272c17a85530fce13ec33a83d90d5217cc5444b1f9ba609f402e80850df22c7c21e80850df20d7c13f82f51222223c71f4e45810a1be44b28969142638fe58e85531c6f16cc33a4dd384fa01746e98e3f01b238da71fc43d010a1be40ba899f16f222bc5ac84bd096e243450989cb05ea154c2aa8675050217cc2f2893a9c6f021437c813f163d374e13e805d16a710f404286f916a603640ba8dd316f222bc250849b091e13044868a13023a24cc179803d120a19141604b53887a021437c8b531a62366e4e88b829a63244c5a782f5067e13ea13ec05d1a6203646cd8121021a274c01e827d006219dc4cf89d100f22d3c6238e3502e2127424881311562131449c842709f109f616287950aee0a5c181827d013538d65a78c4713c205c40988ab09b37366c02e84471a612f7606c8c7917ba2de26cdcd3101fe366c3ca4e2d858a05741c74dd382ea267c63c88af16b212ec2608a1312ce272c2aa84fb0cea179421986551275366e02e80d90aee196433a89d1169e311c6e981749a63017469887950e9a03fc5d28d9b0aee219c32c86970cea27444e58b4f188e30bc6e98b3502ea3194057813901da03a45588b7f0c9a2adc2d18c4d0aca1abc7138343067220bc3fd89b49c4f13dc27d84bb098210cc5db4dd380ce020c03680791ace303e27b84fb097613042108433176e37541848b7f053a303a6cdc05d1b36362e32c8d8a9b37017469880ff010635446b3c4a1049534de06e8ab09a631e5402e8d431a471d34018867713a2224c262835b061604fc1b74ced89822eda58fc173163e2d7a5a9c175133e2c7e45786231426385c6264b01976e23f414749f5826203741878d9b02e1278627b84fb07ee12dc219893893af389462645cf800e2412152cd430f2905ee295893081ff03fc02e8aaf13a2311c32e813b02e2036467640ff80ba03fc55789cb18222744623865d0f2a1d3455188ef15de04f40338083010a15940b8845b01b227842d0410781da098207fc05d01fe2abc4e28b0f139630bc4e88c47169e131c32e809909f2324421083d1087e109c6a387950e9a213c3ed8bff020e352c6ea800e821f04b40b84107955e274462387f70276326c1f4817100f202c4237825281ff2abc4e28b0f13a22d3c263865d013213e424d848f084e2edc07f87db0f2a1d3442740ff93a2272c6238c2f17fe28d403c8b7f01a704bc06e817081332abc2638b5280c72b1c4b3405d80ba096c02e85cf01fe09645d6809901a6044c08381191ae605ec08782d50f2a214c0bb89370aee1fb43f7851d0d6a157c1528063060d05de317865902ab12845908bf481a703fc2e780d30f2a27d4713857681a703fc04c805d0b9e09645d68865098a394c3ca80d30306029421d8b8e81a705440aa81770a3e07bc2af409980ba173c07f825910ca034c04c810702f61e545518e3e813301742e780ff04b2034c0ac8e2d175a060c4fa808f0132188c0078d311a9503fe02e80ff04b526de3248c4c8683241c46340ff8b9e0d0472583410b9e275c2e7805d10ca03fc0ac89b702322eb40c1806706822c0421d8e530cee274464681e3031606240f08e65139630bc5a784a5036613d4545800509822fc45db85fb1252276a580c09714ea1e524dbc5cf00ba0d0443289b7022e128458f89b71ae600f408b84a1020e044c06c805d01fe05641a0886516020b1404b862f19ce0c0c183867708b209fc1558421089a271c4e889cb071e0e1c34b8469153e34a45a78c110e9a0c2c586822504520d3427a865903121cb42608bb7083a2dfc29680b70b8126de2e7805d068221945d684a1136e2c7e21d84fb12d22c747298676936f01742e780ff02b22eb4250818300ce0d044328b01136e025c31789c713a2272c0568a9f169e))))) (q (q (q (ReplayFast.packedGroup 6 0x56c6134e9f982a2bba719c95d00ce03fc02e808308c20c1c71988530c9a105436987771c6f1c644164e338056368e2518d5092bb01744ae80ed0b35276e20a88530c9a299a22dc4bb08b50d1e02e84d1068e1a5c2bb495d92ba276c544c64d01fe214c20a8a6795c215da4edc95d005601744ed8577068f128c32c8675166a13444e389d1025a04e4099873f1a522d3c62384f709f605d425a83f7097603a46138ab1061624e41e9834693b700ac02e869709a11ece297805289a3128c32c8675166a271c4e889cb027204cc5858b4f188e304461784f709f605d41fb84bb01d221b4558888112de24e44ed83d7104a2084396883b0d1a383c72a445b886224e2015c0ff00ba218422e87930e9a00ac033808306120c1c15686d304c2116c2bb8b710d62368a22dc0ed00f201b4041813f02e222ac5ac8b3d17c2272c12a865b09a219ba015c0ff0056105e43087930aee1174446850509b20e0c1e6830107da1eca015c0ff10c21e4c02e813f0e9a117428284b502e622ac59e8371055a00ac3f9841714cd03fe02e80ff08b638cc37c8085087a2a2471b4e339c66017407f8e9f01063a8402e86d901b238c2751c35306053a866a58e470db20b140ae89aa9d3f38cc07f805d1706274462386d91d3b03640ba4e9b88ce0f324d5c09b060626ac1a98e9988b20e1a71bce3712220bd413f835e9c6f223c4598b1d0aa638dc0b94e97919206fa74ac0071562230c49c81bf0ffe1f0c4254e3589f625944b3896916262d6458e81e302e619d433b801b026638d236cc35b06be391c5de831d05260a5c36c4e479a8e352c0074e3388b6017407f8031027e38cc33b808300da01e44e88b4f0fee311c0b88e931c8e036c5588b7f10f62782723c05d17b2391c1254e93884e12f427c4e478162196c5bb48a38106092a22dc05d1146021403380ff08b6391c06c8d5d9a8e352c1ad800f063a3572747c29305fd391e02e8e311c8d116e02e88a30106021403c806d01fe3a4c02e813f0062116c42d82550a0a196c13084b50cde1dac4e889cb138a1fdc6088b0f04862bbc42681f51d1d3a4e02e80ff0062228c04180790cee27444e589c50fee30445878e47137f09844df81f507d1391e02e8e4711453386670882c9d23137461a83ef07993a3e3888e0e9147017447788a29d1729fc743cd5b06be35641ad8297001e2ef418e86d98db20f325eccbd9020139fe67985c0937f04f432d876b09aa2bbc2e0884d0a5e1ff47074341868206fa451c0ff1146095473f80d906b60d7c13f8e87137e1be42208e8b12220bd2746c5cf05813a2e451825501fe39fc06c835b06be3a1c4df8441049e235458e81e3043219da743c27f04aa017409f8e870df211040b982f51d1324344574e8790b6058c14b84db0a0a2a0c24487bb105139fe451825501fe216c02e8e7f09c2093c2828421137e1be40ba88af162624345098e5b03c6399417a855503161aac28d82911d0b24044bb49bf9a9626fc6a38de89cff03fc73f4c3f801e026c61f49bf89c226fc4e982c51c0e38b2505c4210a09228e07f805d0b36036471984e104aa196433a8b35139627240968139026630bc6678e85110221d44bb88a3020226fc37c84411b4e282a4dfcd43137d3a16073824e9c6700c443e40ff80ba03fc719865b1c6223bc33a80dd01d201b44e88b7f169e3a0e729849b091e2edc740c4271cf712fc27c4e5389f613dc219842709722eda719c05d01fe38cc0418e41887e155c0ba817301ba03a409c8b7f0cb219d44e88b4f191a13e427d81e10802126c2478bb69c67017407f85571c8201b403c86590cea27445a78e531c6605c2729c05d02662dfc12584a11c4d390602e855702ea38ce076824a93b7189c71989da9c6b194c3138e331cae321c44089290272276c1c6817297bb128c720806d00f22f7433b89d1169e38d469b89e097bb128c5ee80dd11022ac472b89e10ca62e425eec4a3027e05c471a8b5913a2259c33a865317b9390609f8b3516be05cc3298b5912ce2f762518627135a278207fc0ff00ba2f740768e3081ff01745ee80ed1c82095404180ff0df205d422088af1626243450981e303c2399417a82f318ca15542a9818b050a014420285b58582146c4ba890881ff3904270805d17ba03b412a8e8510b6020c32c867513a227146468c47161e05b409c81330b6a01745ee80ed04aa020c4e58c2f18223a1442d80ff0a9e141c3c9874d0b72159432085a48b6b396c2da850508422a0c0f08e6508d22dfc5db87c50802213a720c05d1cf60952280c79f0a0138ce295852f1c81353e0428b3497bb0174130808311de093a2ccc08311dd03fe02e80d901fe16642508bdd1a0f021421e8b5497bb017406c80ff0b321284683806d00f22e0c4e389d11a522d3c62384fb09ee05c4219842702662dfc5588bb711fe11cc1a2834b0d4a0a3a2ccc05d01b203fc718811d007a092c041843f133e05d45ee88af16b22c4c4e581e303c219d42f484010ca6306a07fc0d900ba394c0418cc71d060174729808301b203fc37c84411b7622bc589890d142639940f181e105ea0bcc2a985550316013c6278285080a38ca07fce8109c2017407f80d91ca63a0c742885b0106166432c867513a227246468c47199e396c0b6813902661414418842115061e6473284691a9e1f8a742c083095a) (q (ReplayFast.packedGroup 6 0x3b7e2e382a5021a15126f7c0671cb6171c22081e303c2061c0c58bb90802275c06c89d31bde00f40998b7f176e126423a82248c1b18342b14edd9a96066276bc02b0b8e1e542bb851d0e9a017433a8ed704a91fbe01585c70fde1e5276cc659094610ec0e44ebd8cb22cd2752c659094603b4317844f0ce63a9409c813313a23af45a7807718eb2ac475847ef80560b4c63a865900ba171c5d2886109461d342bb851d17c63b644eb85c7174a218402e80d9023a042c76d8545058a24dc3f783069db710ec0408b549db3128c076862f0ce6271c4e88a9f169e311c11484fb03ae05d25f1c6590c0e156c2b1852900b6019c0cc8b6f015a3af408e8c4d0b42188c2b2867317c616e275ec6591d7a04e42274c758056171c3ca86590cea00ac2e382d3174a219c63a85770a3a017432c874d049e3b5e4e58c1113a2311c09e8aef0aca168406c8dee98eb017401585c705a62e9443387950c5e12b432c8673138e2c2c19980ed153e08944e28b0f139630444e88c470b8e1d342bb851d1bde04f412a8b0d0cfa2ee423a8c749bdf05b42e080671b8131d609e8139026631d2691c8df04010b562a1855e85a70b4c02e82d50056171c6f7879500aa03646914ed38ed604fc32c84c50ce630144e889cb11262d3c6238c1106e20dbc57881710b820144059801317b10b4e01585c700ba196416a80310ce60b4c3ca871d13a2311c16a835b00ba04fc75ac0d902e10b4e16a802b0b8e1e545d2805d027e196401887770d6e1b4436982d3180a019c50485610fde29b2169c8670ed604fc32c8673139630442df85651d6a04841694eb58cb21dac09f8673139630442df85c1138a2c3c4e88c4710fa196403385610c1a01143b5813f1da601dc0b880db11023ad476ac97f0a753ad629b87c31d6a383a769cb6f1b553b4648989d09d9f2d640b54ecd991a24fa765c4d5109d06ee20e8ec903762eda764c41d130e2edc3e2884a8e472cf43914ec185ea0bcc1428cb49d7f23dc52b4723961e0dbc426830b0ff61c8a71ac2830502094a199c79b0e7e209216ac33300560b544308da310a50cce02e802b0b8e2e943ca874d0666216c2628659027e30a402a80d901da193459a85a300ce159438d85bf0eee268c36886d3169e32446de4de59bf219da64ec371135724ac47a453f88822c4c4868ccf03c6078429f888116fe178c463879d03821f143f1453f850606346f282ea866700ac2e3879500ba04fc32c8333089f03b43178dd0866704fc32c874d0cea27444e58c47182205c42df80d90aca0b4a0f6c18703b5071625b84f681ff1174282402b81fe00ac20a833301fe00ac42981b38c2615da015c9ab0f2603fc01583330aee3afc3b789ab0cb2327402e8d4b03663adc1ad835f063a0e041be82a30d620a841e6800f07ea00f40e2843b1c6a2cd433a849f092604cc4e88939191a311c55881e3003605d20e2c44f038a14fc3fc81ed00c906ce07f802b066615dc75f8c9d0db20a5c0908d3f094a06ca4d5c9ab1d813b0e22c89709d8300ac199805d01fe3b040428eb99d72391a760c02b0666352c32c8c9d00ba3adc36c835b06be2ef418e8ec10d2a0b447618b349d8f108c762c4c109f13b0e32c812d027a04e4099838f096a3af4721824a9d7b129475e4ec18cb23adc1ad831d06be352c15182a1001e0f341678b35025a04f422c838e93570ccc2bb8789135506ce02e8c9d00560ccc32c867313a2311c6468b4f138e2a7c06c8121021a274c112816d058a02dc096813d03653afe02e8083010a3ae423089d3142938d621d8e3516a93af6317867313a22d3c6238eb102ea3aee0738ab0935700ac199865900ba03fc35989d31d723ada0d9c9ab060210840d94eb9810602142308dd48d670d7c35989d69d6f036469f8c8e993b017407f802b066621843c9865910c219d44e88c47082e02143a68c9d027a05b406c8d209d6b1ff44234d2186b60dfc4df4c9d8cb219d44e28b0f13a2311c646825509c2093c64e816d01b226fa64ec659027204cc28284210892078c0f08e6508d206245bf8bb70802102442749bf86b6141418e8448866701744ae8333098a017407f89bf005600c420a874d027e19646c5867300ce020c4e8846111263484183433380ba32740428332993b196402e813f005600c460244eb86160d6a199c02b01fe26fc42987930ed6196402e845d02c6141425a84db1c260d7c1ad829706161c742408695193a13ac3698332937f01740158031027e19643b589bf098a354433984a513a20484759c8931bbd26fe32c805d027e00ac0188673180a27444e589c5010601e43fb8c11161e26fc12a4eb189f613dc21784231d5712ec49c4a8981da276e2508b54868f1934418402b95120d1c07f865900ba00ac042867513a2311c0ba80ed13b50d1e755805d151200ac04283469d5f13dc27d84c1097610bc5fd4ead9ce215aa755c05d0056021432c867513a2311c0ba817301da04f41274e51918606fa719c4351ca12a2602e802b12bb02146c5402b81fe0174015895d00ce020c2308307151203b42508e3316e22a0423086591d4a18bc42984150aee1f4c54a4ea58ce6271c4e88a9f169e08a427d83d51d493aa609f8ea783f605c2719c02b151212846a84a89805601744ae80831c662a24251809904953a9627b84fb07ee12ec5ba4ea188b2) (ReplayFast.packedGroup 6 0x5c458b8bf49a2f01e45bf48b58caa321a3b1c8fb051d1cb6188872d06951c5e3b187168db3353433a40cb8f3a17c2030c285069d016e1878ab0805700ac2e5805b1749017604284a518d5016e065802b0b96016c36c8649189a01740304749810a22d2030c7951b1215da02ec02b0ed60174404805b0b961b6432485a30aca018433284c710be1d2421f8e9f09f12cee6e3853a8e930174065802b1012217c03084c700b61b642e58649189a168c3b587950e922cec3bb86d11b0627963018b6f0ac11d2609e8c9112c22cf46ef46d980ba032c015880910be2164030893700b6172c3ca86d900ba032c015880910be216403089370aee1a5c3a684a50cca131c21e8c91180e258c4b0879d0c6a2c2c5878821104a2b443fe8ccd0e9124de252813d0cca131c3b58af112c22e5c59e8b0f1966090c1b7837118d2213c026840503ee07d43fe87c30632245c4628875126a06fc03a863513c9058657c82b510d9016e02e802b1012018442c885f0196172c06c8121021a274c02d81610f2a1294683813d0cca131c3a685770d2e343421f893709ea301c2f28dda9a1b026c16282970605156e686896680b70174030813d005619940b0880910b2032c09084a501b2131c42f85cb0f2a1d342bb86970a3a016c301843f09ea301c31a8dda82c300ac40488590196048425289d301b2017403084c7027613dc4b08967172e2cf45f08b0f16b205ac033876b0cca0584659837106de090c63481a9055a07dc0fa87fd00ca0c64294891b0b86263c2b5406180c200ac128406180c2345c70b802b10b2217c40480cb0b960174252855b189a141c77386d9136f020c37c89b68ab700ac4048859094a217c70b843f00ba03642ad8ee581062d5272ec13304a524de04184a5087e13d44b0896512ce2c3c5898a1316b231942a7816d0b663972206c40d08c5156e030802b0b961a04772805b8196274c086802b0b9624dc02d855a9dcf00ac2e58ee58a3a336a030c02b1012217c70b843f00ba032c26284f912c22cf403081211dc90186065802b00c2202402e885f1c2e10fc26284f912c22cf4772c13f1dc71dac6ef40618056202442c84a500ba217c70b843f098a13e44b38b5912ca333c4b08b3d12c62a7c06585cb01b2274c01e8ee50d0204fc3b5837102d60dbc15680670106020403a8ce7060e1584231806100be0fd42068ee304913b9601586669dc707cc10f81890626241415f87c10d7e1f92189c007062624ca713c7fd0e12208a70bc02b04ad345e015863a98f714bc2de49d78b3a00cc29240cb8196275a565c6ed1595032e01585cb01961e52607c13d098e2db65b68170936f10fc63d84fa8197032c02e8d1700562164251885f1c2e172c7138067010601b403c89b70aee303c4b38b591dc603b41314ee382e23b8609e8256936f1d34262813f18522fd44b08967167a2d641b88171055a26dc18180391bb9389e3a680cb00ba345c01588590946217c2e58ee101b203b406e80e9136e192428385a30aca3b5c2bb86971dc605cc4558b5917c2259c2de8e270a5e2dfa771c4a3027222045bf8e2712c625844b28b0b161e284c63285550a9e1a342d9872d0ffa207c3eb88469dc300ac02e8b5518f2297426382569dbf003c04d829d06111c5e188872d0ffa1c5a76ec3030612103c16c4e178056172c70b8ce49daf04fc5b28bf49c2f275c065802b10be1be402e8d17010a10f42518c5112ca284c2e58b551c2e26da75bc13f0cca13542df85c106e232c412180bf0a5a14bc202856b1bdf0afc44189909b7b1ff441149b183e6035a155cb6f060d082643a8b7d0789032e02e8d170056172c3ca8ba510be216425189b1041215dc28e86810ac6151431d8c4d01961672104c74d098a2fd409f8c2912c2259c59e8be1161e2d641b8836f055a0c3c104816b00ce36f467383030da20aac0048542841304fc3a680d901da03a432485a30aca1c6c3bb86b70412213c2e187c500a2173e2e782be9363345c01585cb174a216442f87950e9a01744d885770ede14746f749b781b203b44db4def8d02363a4d8c4a318a2259c5ac8965121a258459e843d098a04fc65f837106de18e4158830f1c6a37bc033890b00ee0b8c2b184df0a0e1e6c4d84def82d60bd407486ef09bd345e01585cb1cd92f16040826e93b71354332813f02d622ac4578b97167a2c3c4868cb1197e0dc431c836f109e17f4026830f1c6a0bd421b84411789275e01585cb17492346628896712d22d6458e860d163d1fbe72b86768c1b1acc306806b00ee2202359c0dd026605c2306c17502e60374074813911010b4e3118e2b11a1042e25081c8805700ac2e382d3174a1acc429805d0f2a19642bb851d021619d44e88c470c1a275c0338e9c821700ac16986b30b8e1e542bb851d0e9a2e94429865900ba216c3f6806703322dbc21e8d4b02163134715864d01da2d52085c0d913b6042a3f6c55f0cea14a44e58641182216742b285b88d6700ac2e382d3174a01743f78def0f2a19642bb851d1dae1acc4eb80671d6d1ace28e85630fda345c0408eb70d653b5e01582d30fde171c6f787950aee14743038edd0ac537be3f7865900ba00ac2e382d3174a219c3ca874d0aee1a5c28e8ed70cea271c4e889cb138a2a7c6468c4718222c3c3068edf1bde04843594def8b8e1964306862f1bdd))) (q (ReplayFast.packedGroup 6 0x2bc44b08967172e2f845ac816b00ce2a9c03b8561158a095c29487010cca090c2e1890b83ea383a460c10b05aa18042e580c912161a1446085770a3a185c2ce48c1821603242e582d50c02242c3428651005613fc251874d02fa30a426283b917ea2584587884f0f7e23045a284570f79242e085863a89ff05f430083b304de13fc4ed8b4501521b3c2a185608fdb01e45584619887e2d5216ac02b02fa032408585cb05aa1e4432380d900562f1448586190fda1284416883117c615dc3578c678c3616725f1c4c517c5242e06c83ab0732131409f882d19221fec4b08967161e2d64634816b0ca2242c34246198192042c2e582d5178a1e44323802b0c3215dc28e859d1893186c4164619898a0ee430c8d1317e9186609f874d0c8e03644b08967167a2c3c5ac836f06e205ac1878043105a1fec30c88490d0a1f043e28e9f0c052f8e1288263027610fc0418c4909f12f16064810b0b961e443a680d900560eb41d983a3027e262c042816f115622bc5cb8b3d162632fc134825d04de199426a82430882290c05e863e931704fc137825d178a110433284d502d622ac4578b97167a2f84589890d1962090c1b78cbf0c720dc463f81ab017a0c441598e3505ea1bbc1aa8c3d131615ac2e142d58216172c06482d50f212d4e251876b17c62d4a16ac02b02fa1d3416a810b0192036401589db18ce0e64090813f098a24dc578825712ce2a9c7674c6793b600f406c8dd9094609441318be3027a131c27b896716b2367c773839e93b70eb46ec826885ab1d3408580d90056274c08e84ad05aa1fb41d983a3010a1be44ed825c8fdb03640158d071dd60e7a21bc281086e0bd216ac11d13a612b43a6810b0b96036401587ed17c62d4c1cf876f0aee147416a806701523b846494be38cca197c12b843f09f625844b38b3d16b22f8c76d839e97c704fc26283b906e205ac0218dde8fdb042c12e86650fd92d4e256813f098a0ee45fa8dcb12c625844b38a9f16162cf45878b5906e2213c665878d02d61f143e1873f00860afc7148c668fdb12b408580d900560ecc1d1825d178a04fc26a89db02d6372c37186ef115a22ac3468d29172e2cf45878cb1197e18e41b783711b7e137c5dc884f0bfa328c5fd833705c2064c44a478d977221344278ccb0c6a1ffc3e2868d045206545fd44d1826e05de0988b7e821700ac08583a5076e045c1d784a117ea258458781770192196463486411bd905de015810b075e0edc08b81770749111e311882c821700ac22380d901921fb4268810b0c9a16cc777839e8b67299c77844d181b2111c3f684d100560e8c1cc84a302160e7c0648ef10b663b6c263824a89a300ac1d1839909460e7c3a6878d0aee1a5c76d8b53010a13425a9c51d17c51fb60858ef30056111c1cf811d019203643f687911dde171a3f6c02b07460e641cf874d0f1a15dc5a986591c82147404987ec9de700ac22383a3073223441cf4ef18b8e1e42085c10b0056111c1cc83a309420e7c06480d90cb23b6c6c780850db1363e2e386070f221dbc2bb851d1b1d042e015844707320e8c1cf8659021538e66fe88309bdb1fec4164dc78f5e1ad24ebc245035630c24e6c13f0ed6196465f86390b8219bc5fd852b1bf1248629d8e390f951e2e06487911852275a3bac9cd168914fe0498a0888cb18bc337444f929622aa20cc0810b350fce32c844e8723333c3f240c981b200ac29f83a3073e0e641d28dc710be21642518d07005614fc1d183991b8e2164251839f10be0e943bc878b01b231444b38b5901920e4409e8d9f04c50e46015878b0ef214fc1d1839f07320e946e3885f10b20944064c4a318a225845878b9701b2032409e8665098e32cc649824315a20104033890b00ee07d42b18ab10a0e248455b82a78ffa1d8442640c9894631444b38b5901b203240968d9f04ad03266ec82570152032434085608193376412b80a908ca1a0406440a9805202a2064cdd915b2158c091851d1bda032406386670eea0a9c1f984590722092436b841905ad3bbe042859a9b8f00ac29f83a507460e641cf80d91b8e214c32c810b1c82092c776c13d098e05c458b8c909c830204720410b887a042a6e3c02b0a7e0e941d18399073e03642518edb11a23a94607824a91a3128c4684c938946312462849b3825e2aaa3b4c79d0fcd14fe01580d90a7e04641d68121027e1da442c8885898a203e2528b6c8ed314fc22381188b67021463c453f805603646e3880910be216426284a30ed63bb41da81171ae610f401e84f312c625844b28d29167a1cb429f863906e20dbc2b882b3061e38d46df873f09be10745db879f0322221229fc145029a036425184c5087a13cc4b18d290e5a25845878a9f12ca00f43b582570a7e2b44634884f0f8a324c39f880f0ed208a229fc145029a333c3b5865f0b66369c29f807b156232d455b86e30f8226ca776c4a301b23bae262813f16d93ba629587c30b82213c4d08a569dcf04fc3b584c509ee25844b38b3d161e2d641b8836f15a2213c0b5830f0f8a3a7e03a85ce9c2f01e4438405b80b624e26efc4a3098a10fc27b896112ca259c59e8ccf16b20dc41b7816b061e01d45588b7f1212321c3ce87e30f821f1415f4d83827e360a3b4c18b030e1da26e3c02b088e05f26c4c9ad147e200a5ddc62f098a2eea6c1c4a31a9b) (q (ReplayFast.packedGroup 6 0x170c568884f009a101415f85f9167531ee5f181070b960174533802b0b46159442c810b087a30a41cc84a304a204f4263866518a225844b28967172e2c4c5ac824304c602046cf820b03c530a609f84c50ed60944717866512c22e5c59e8be1161e2ddc1f9836f0b86213c16a8ad1017a17e44bd4be3820e2164085802b1316041c42c810b0b960174533802b0b460ee41cc80ed17c6095c301813d1926019c2b78e0497c703b42528eda978b2ac42608eaa87731294628896716b225946678b1312c22c3c59e843d027e13143b583b90b8e0fcc12b808102d6036c0738b7f118e369c0f08e4f0bee070249bcd6506b90ee61dc8936970302145ef8a890731262e1cf83ab01da360a085c10704d2041c01583a307660eb4076810b01da1dac4c54a67820e18ea4edc2f305ea0acc1428ab68fdf17bc1f18b7a8f23008c5c045c7897a0abc1b845b389362eda0e4c43f039114f60408b5e84fb22043f741078056041c1d1839f07320e9413e80850a7a123c24d86590cea2cd436c89d1027204cc0748b4f16fe14fe7638bb685a7299c3c8427d8056041c32c827d07460e641cf853f0b8e363c2d9843b05a5171e02e85c70056041c32c83a307320e7c29f843d05a631344e6c51d0aee1e4213ec02b020e0e941d18399073e128c13e853d810a14f2468c0e9156114f632c8675166a1b644e88139026603a45a78c7484fb09f40158107074a0e8c1cc839f00ba171c61485a30a7a313213ec02b020e0e8c1cf83a511a20e62083c27d0056041c1da83af076e20e45d98e6710c91de60518a088c832c3c6f68c6887e7052c158837084fb00ac0838bc5076d041e3b586590a7e00ac09f83f3020e131413e8d511b1602141d58c7b105a1fec6348a591126311c1b7833902e109f61f9805d0b8e09f432085a284fb04fc3b5865917c5041e01583b3020e02141d6877907e604fc3b586590a7e01740b988ab115e2cf45f08a130b7e15944ed85a50a0e1554378827d1062093c6fe84d51c4509f60768659027e1dac042817311562f842e0852d0a562d644e588af14262cf44568d290cde15544e686290de20a04253827d190d276e1f986408f17062449d4779827e196401589db1a9e01543c58d510ef233d459a80b507a20eac213807900da2ac46d1c48f1271353e4ed813f0cb200ac6a783b293b70fcc09f865900ba00ac2e38107098a1e2c2b285a30c4631ec33983ab13a22d3c64841078b8e0fcc09f876b0cb2017401583ad0766276c04081069a2720b430d85a2820f31ec2d185650b7e268c623810702e131ee311864d0ce603b46e749db8b8e04fc3b5865900ba31ea1f9c02b07e6276c6a88d8b094602141d543f380560ecc4ae83f298f705cc60288ab0c46319e5f08d7e87e700ac09f83ad07e61dac32c805d0b8e190c63349db8b8e04fc3b5865900ba276c633c5a317c715942df8acf97c2271433a49db805601742e389db075a04fc1f9864294432b3c1e6491f80da04dc0b94779898a247a047c08f1441104e20987d28e7f070460d88c3031a001a2b6c98f156d14fe02e802b0ef21cfc430885317c60e7c1cc83a5094619646148c4d0b4614f4777808501ba03a475e813915622e44758453d8a3e14742b7800f0a7a15b434a453d8a7a3b6429f4c4581d2302a614c65905a610ec752864297c71cfc429886100561de402e89db178b368c1d74a619c7e272a4edc76b0cb2131409f89db0c46168c2b285bf134630445a78a5509ee204c63449db8cb23b4c33984a313a22d3c5fa4889884213e239fc02b0e7e22241cf8399074a10f432c8e410cea27445a78c9109f6131c6b348898e7e00ac44483b5087a33d2444c73f098a00ac3bc805d0f1622246bb491f8e92391464848c1894203b45b648898056188c33b89d1169e13dc6488e2b07551e2e3b58659098a015409f85bf1346224c5a7836f09ee324419c83aa8e7f140c01544ff8f821072265c7ff12750b562658c44833307dc264824282fb14b4575410b875a0ecc1d1826904ba09bc042876b027e298433284d508822ce431f88af01820c345898a4281931f043e282c080bb042c2e580c900ba1e4208ec7fd103d017608e82d50216172c064802b00ba191c27f819902f913fe08f882d106237f463341998192042c16a805d0c8e299c0cc811d021600ac3a680d9027e13141dc8171115622bc5cb8b3d17c2284c65f836f06e20c4475b825104ae12840418bdf086210945db890709fd1cb6333868489ff042c02e86470e9a04742e586450f160afc2b28c7a8333047408585cb00560174323874d01b20ecc1d1825d010a04fc3328b390aca1e2a02ec74d023a00ac0be810b01b206641d58399075a017409041998332128c607825701063b6c635839e83330ecc1d1826904de066409f84ad0d0e1cfc48f4273883a288a0f7c4a3181d06661d9826904ba09bc04284ad09aa04ec0b588ad11562d6454f8d29167a1cb42b8863906e2137c1598283030e2c3448f868d102a2fec21a8888823b0b5408585cb019200ac300817d0f2213fc46086470b661a1408e8121021a20b438c8ac50cce09cc0cc411d8c8e05f430083b9023a003404a8e371589047630086470d0a04740f782730ccd07be5b781ef1411230601582d502fa042c30085cb019203643a684ff11820eac1cc8121021a274c09f84c5007a) (ReplayFast.packedGroup 6 0x18bc3168c8b1d1212842488939176e26b44dd86570cea27444e587f7165630bc12087850f0e17ec381874b0d461532744c62909ee258c4b08969153e2e5c58e821f1d12306432b86749d13090411e86571c9f02bc55548cb9186232c4998df9092212e4722c2231c8313dc47589689c7f2a743394e37892212e45d54e2b8bca178a711c6f314ed37ae6238b4f02ea05c4729806d00f237a60978b7e9bbf1cec3c14dcb898e31e26cfc3b30f25363e3e2884e9b07056c0074d4f900e20b2698c0b7156120fe3c28675107e1f922f4c5e903c5334639a8bcf8dd61e1a55cc74f13831ca43c146158e9e1ca43c04447880a01345e740d183c21914202804d138100be06883a1073600bc127825504ba03b420c40d1805e138412e8259049e095407680d10c2a215c60b80ff1b762d644e58447100e1232223c4890cb2111c3394a218f5e20a230ac259005e093c076825504ba196433a89d11396311c595817102ea1acc01f80750b372ac43ad8bc10f061b9c150c6db1571091e2208cd081a30964017824f01da138412e8247040e305c2cd8deb071e034415082ad0d221c7c3908d310c2a20bc5418e2d0f76003c1f7830900ce00b4014899f0c5a16922cdc4e104ba081c60b8259005e093c07682550e9a28845418d4f00ce166a6a7c74d060e0c245b886d3058a0f3414c829b07de003c34a80ad0cb21c0438c8d7b105e1b9c36d8623156e267c6a6c06900ea2ac2668c08102ea0784197cb13115d0b466248e0a85430344197402f84b233441ca82a11bd61d34270802f070e0b4442b835b01b22882168c2ad04aa1414040842106b603640ba88af06ae243413f82ea854300bc668839509c20c7418f8c170dea0954150825904ba35341c782ad05a2344c06c835e9a9b1d3466fc6591af50a862708395063a2ef40178cd10d2a337c1c782ad05420d7c06c82591a63305c12a86f51a27110404082f31d1205d2167c081133d0a8618f831d05420a8c1e682cf001d288612a825901021bd42298258805f33441ca84e1005e288418f800f137a38b2510c02f072a13841c38deb16e22a04162800f110e1a5438c8bf91441221e14b8356805f0e5414a835709c20a5466e80291a622dc4689802f063a2ef41be83cd0d2a1ed44434d31872a357c1c34cdd872a0d7a668c15d02b6003c6688cdc9a272a041ca830299bb0a541ca835f06ae00a41bd8d5e99af1bcc66e4cd182b204b412a825d01023af2649c6f518f72f04633c65918932dcc5064c29810205ca60bc44910ae1412443cec31506221a5f6c4c7192105de48f80ef092205dc0ba4b9d923e03c46c6848f02ef05c403c8177176d2e6637c80850aa92e0632a89ac96bb0a5c1ab8b5386fa0c0a59dc15b1bd1299e21f8b8e8b97243c517410b80d62ac2083c66d19a2369a02ec79d135900ae08385cb0216096c01583a5029a1dac53383b9076e130c1da83af00ba168c2b2826d04ce10ec2508c1709e126a65f085be85a710ec17a410b94ce041c085885f0b9600ac4d48b3b073e0e645a9813d098e2e0421d808116ba128c1694b8193522d4c2638665027a00ac59d8399073e041c2e58a6700ba098c25080ed170202140ba8b5d1156108c2178b9717c2168c65982430aca07dc5f685ba97032cec083810b10be363a5a9c02b16760e641cf81071352094412b84a101da3b6a59dc1070b96299c02e813f0ed62cec3328b531702020c0b98c6711552e06083810b10be172c53386010d0a017430b4b53820e172c085885f14ce017430286850c2f185c2d14b3b9352131409f81070b96042c42f8a6700ba094459d8b5912ce2bc46894b3b820e172c085885f14ce095c5ce89cd8c021cb24d4ca67020e172c02e802b075a0ecc1d1813f0ed6168c2b2826904ba09bc076866501022ce238bc6a9104919060738cd68773199412d410b8216041c133802b02160edc08385cb14ce0ebc25083b5087a0e9402e85a30aca096c26184f112c22f84015810b074a05343b586650b7d0ce607081f50449042e015864107560e7c4d483b9020e042c131876b098a04fc21f808317be2de419c863e8c830ee4085802b0e2e042c4d483b9020e19042838263010a1be421e8b990aaa34c44c449a9821600ac4d4839f075604fc25080ed1a9926de21f8256935300ac08583b9010a10f4544871797020e621dcc02b0216041c1dc839f07561c5c12882630ae310fc261813f0ed6199427c8961172e2cf45878cb3048615c41b8836f15a206ac0d6830f13170afc0ff8b9f12111c5e1dc81070b961c5c533805d1a2600ac1cf83ab01da041c5a9810a87730ee408385cb0e2e2734320c1070b96299c02e8c4c8773041c2e5810b0e2e299c02e802b0b46159426283b91922094461489610cca19021dcc3b918911c5e533810b020e172c02e802b10b2168c62685650a0e2cec4c5839f0756128c3b584c5027e3b5c5fa8b6d00f201b44b1896112ca03744408717167a2f841b785bf0b7a0cd419e85f30a5a15242f1868d0f3a26a24c5c98b1676041c2e5805d14ce00ac626850710b2042c5c08399094626dc1314be3827a131c3a44b81827e13143a4498b9676041c42c810b005612944c5843d17012cee08385cb00ba299c01585a30aca21640858be318f60e7c1d5813f098a1dac251825119f619944b08b97167a2f845878cb306e2)))) (q (q (ReplayFast.packedGroup 6 0x2b2c0dd8e610d1a334c3fe87611c4e11b4423881d0f861f1465141bb95962c3c5858e4b1c6e31cc0dd884b0f8a36545fd8499104106ee3ff8833037531ce255879f18e5392e26984cd17f612ac3cf8821106e1f8a71bc84d109e2ee43ff87c50a122fec0ca80ca9b2b1d8465e41bb961e212c427870b0fc62b2c3ce8ec903763a7a4dac7fd0e5626d2669ce610d1a1ff44dac5670ec226d2618c50b0aa9261661988231cf2209249ec7c51ced1a1e21c842d03ae38da11ac26b0d161a1c01383b7005624f442d862b0cba1f0433889c7139627144e48a9f18222c3c66787671862213c37186e11b8a134c26680a50f1e17040968239046a060c4a280d91942099249ec027127a0edc4c2802b0c56197433889c51392333c618cb0f0f8219743b38c0d09a6133465385351dc126163708b28927b009c1db865b0ece1f0433a89c513922c3c667884f108e12d43fd8505105210843cc87e28f4f334c33a45478ff620a2013c3b700562184594865b0f4e009c13585470cde272c6088c2f1c95009e1358c31096a0edc4308b290cb600ac3d38265130a24f433789cb153a151c0138c2f182227443fb89c71b2a05346f0824303ea315c56f85550d322e943c9817f0e9a0d7c2df827f0ace160c4388c0a9b2b137426c83cd1afb1ec461a402780560edc3d388611652099432d893d0cde272c6178c110e5e1d044a489eb04d6151c54e80271b3e1bec3a685550a12365420b493d84ca00ac3d3865b0cde271c4e589c9157e3044617893d0a8e09aa49ec3b710c22ca40158ee71b4a036407a80f901c622045bf8ef3127a09aa4c2c26500560edc3d3865b10c22ca413585470cde271c4e589c9157e30446178a9d130a392c6be80d901ea038c4408b7f1cc23bcc49ec50b0a9e1554295869b15be24f46434ef390c200ac34685670b1a1e4c284874d1b2a3482730c73d0e561a326bec3b710c22ca432d802b0f4e099413585470cde272c6088c2f153a261472589d10fee32344e38abf138a30c425a8da51cc235f2725c8610a5a39fc2a9814d0dca105a6bec02b0e561cf41db8861165225246be89eb0a5606bc627854f03b607844a282410df614340c4820d07fa392a730ca9f0a12062c33e88170be135f639e872b1261261632d866f138e2afc54f89c501f21d0c73089851b4a14ac0d786bb1289327e3fd8d7c8a8f30c425a83b710c22ca40158067010e11746cf83070e9a0ab41c185470f4f18b41324547829a01c403e865b0cde27444e589c90fee224c60882431bc209141b985c10b7e07440d680bd0a8e14b42b388cb16fe22043468c870f4e24f2618c3b710c22ca46188087076e2184132865b005618b43378c3113a232347198505084211240f081e308d206b40d78c9e9dc306bc4a24c31876e218407f4a9d98223b9a013c3b710c22ca432d802b0c5a19bc4e880f91862021c54e850d004d30c632d862d186219bc4e389cb157e30447794c318cb618b433783b710c22ca413589d10fee32344e38a9f0cb618b407c80871c6639940f08c311dc206b41188bb71deb12541124ef38cb60edc4308b290c5a09ac33789d1191a271c54f865b0c5a03e40438e3303c210041198239035e089473f82c7092a14b4397874118752a7632d8421153a3bc625a8504953b3bc454e8eee9de318b407c8eef138e2a7c1358429086a3adc7708495176d3bbe316866e9d6f089475b82289dcf14bc0a48e7e9dc330c40a18b7e9db304bc06f816c9cdb04ec0b94e4b805639b4725862b0cb219cc4e389d1153e1fdc12c826504d6322c112822301c6074c55882411da7133449c4ecf875a2e92725c3ad0bae392a736c3ad1d9e175c7364ecf8df200ac03f862b1d9e19644998af90cda241447d89c713a2272c4e28b0b122630446178b0f186631940a2829105820bba767c62b0ffe196433689c713962c2c6178c33104620842a98c650e561e740bd407f810e021403f826a828b1dac16a8bb716fe05142b485be9d7b0f5c1e888249d6f0f546454eab8eba293e5278aae97530dc45d487849d3f14ac744c7c3128939164cb8a0c9c6f322c1114db9898e13140ac4c2d8ca619d25bdc0b716652d4633b89cb16563082563c1051b71016e186805a95432fbc50648cb88f202f41294657898e197433989c713a2271455f87f7169e2c3c27b846f12722fec4648ab1148202c405b80bf048a164c0df85fd109e212c381881110051536261814d048506766ce834881c32b1c523407f885e108c174808500e601fc0438bb310ca09b4070802b0c5a153433b89c713a22a7c55f87f7169e067410b84c709ed06766458225092213bc49c88c903862ac40ce85e10bda06fc2c780bb047915361368bb310ca0384015862d119618b4645865681c3322c070854d1196195e32b84ef1542088a32bcc8b1c8a124449c8ab11a3223b43fb8221015e090c11e86571831232e64585e1119606fc71b86771272271c4e88ab1153e1fdc1108c2d04451536070867713a2272c3fb8b4f165630bc3c284c7191613dc24889391192070c0ce85e10bda06fc2a685b10481038631480e104362dec0ce8657116e19d457c89d109722d42070c6290c5e18b46458e89097213bc49c8bb7156226b44dd86570cea271c4e889cb153e1fdc5958c2f043e1e143c380e1015e1c0c3a5823f0d4617ec2a64e898c52) (q (ReplayFast.packedGroup 6 0x10bc2378bb69e1b05c40b980df1e0b01ac5bf4a6f9e0a29ba785c6250ce53c1632e825317223242537ca6f0cba094c7828f098cba00ac339862d027a2eca782c01113a227145a78b0f09f213dc211842f1e0a2ecc6f48a23176e11bc23882411e0f212c2fe8b029e0b004424889390292050c5584a6f84a610ec68442a386be0a8c5374f03835a06bc5c9c93317253c06284850b12613bfe2528efd822a0d6a77dc07314993be62dc85bf009614ea6afc31d0799195e1298d5f0cad3bde62d8c90964301bc44046578056214c315865d1642195a779c02b109a208c3a68743075e1e52773c0f917653b6649c8e35156203dc1a7465784a6131c4298657190613e421d8bb28caf094c0158ed910a618ac263865d0ce6274462387f7169e125c27c84f7084610bc21d8493176e37a41018c0500d6195a76cc2531abf10f46784d0989f2316e5f7896897cb27444b94a8f893e24e2419c0df1561125e03b80eb02e9094e0ca813d04a511de45e8d9088a30e8c3c942539a120e8c62d883304a6105c42d8df104c20654228802b0cba2abc4e889cb138a311c6088b0f02da020c03480751d921e4c34b874d15de170454785670a7222043468a3b0f82211c42784771005094e41982611a12094c6b7802b0c5606544198c5b08a20e8c32e8897138e27444e58abf188e30440b680670106125c3a185950a0e357c5f284169d172dc41834d5f8abe34863ca85290e9a17025f2c02b0c56197444b89c7157e164c4e88c4702da01d403480831392333c4e58c110fee2a3c2b38ab117ca39a40ea84391da609125f2c02b0b26159c2ca869d1b6637143b385c0892f0e8c745811b058a357c4d24451874600ac06c80f11d15094e015862b032a197412980671809094e62d84511a120e8c32e802b032a34844b989d10fee311c1e78253048a3b4c24b80fb02d9125e034807515620c1c18480ad17c9094e62d84511a120e8c32e802b032a105c6908973138e2c2c1e7862b035a06ac0d78c0500ea0c1c18482c505260a643a1800f194a02b424b82529a4320cc1304c5b98b634240ca8d210cba0e8c015886f1de534864198ed90329316e41981950056196c62d885b1a423b6604082609a4318ac6024c5b832a34241d1883304c2020432d802b1d921e4c3588c5b1a4205b45ac89cb112e30d2690c0d901e2348262dc081155e11044e88c47191a1fdc0b68ed903c2078c07581ab04162ac41218c5b031e3b4a684c1950056342407880d9075a0d6c1858ee70cba13543b58ef713a219ba77bc89306dd35d611683ed1ae93bd60408e6c9de734140b64daf885236ba778c2f305d61a7c1408c3a9ddf0a143a083489dcf0eb40184ee19bae05c2684cdd71a120652769c4d31da537a609a8de89d930e8c5374e79826a01ac6024e779dde00aa26ec50509b2137409483cc991f03bc3168c8e9c9714342aa4e49863e0d5a70bc1f501de315c6438e1716fd38de09a806d02d936a6192848c9b2b106c3e94d2b8bb600aa67cc3830a0930960338308906f07dc11e4833832a04f401580ef046b18b40b88b5913962aea113c1f71de906ee09e823e832b00ac1db80270cb608d413281bb032a216c419826b1dde271c4e48ccf106e33e411387c509a6212c69587fb1b292a760388a42844f00ac1db802704ca065442d8cf9106609ac32d8eef13a2323441b8e651392333c4e589c7157e2a7c0dd862d046a34ac6ca87fb184a00ac3f187e70f861bb43c9874d153a29c4426872f099a1a345fd88810312129c0fa82269b2b2afc015862d10521e643f187e70f861bb4538872f175e14240c585f09a57216c1db8d2b1052327c3cc835706be1f9c08281110df2003c3c9895f012e1c746d487769a57216c1db8d2b0fce30963cc8c249a571fec42d86f90f261d3442684d50aee34ac4434cf981b203e41af8c731869327e4148c7387de2d1e35887ba906f065442d83b7165120ce1358421032a216c1db8ef1004e10e4216802b0cb6099477789d10fee20cc0e98187048209140a48c8a9067009c21684390cb60994015862d0376065477789c7153e27443fb8833078a255c49c8c8d10b60edc41b8b47048a076c01f8c8b00fa2ca25a3c439085a3bbc4e3862d035e06ac64589ad0a2617c43cc87d910521fec42548378446088407c84ae9067108442d83b708d207dc266824103a6088c110849508e20364282884d06be1dac7484195804e196c13281bb005618b411a81951dde271c4e889c9153e1fdc4498ccf04d610b421c88331cc22fec0fb84cd0932088c0e98240906700ac585842d106610e42208421076e261424c8bfb168e20dc40e879b0fb21a343b08846906f12643fe880d106e1a325a3c78f014a1e5418383090e9a0ab414b857709aa33e241bc6ed0a16355c0c580ca90671d0c2568984899704b413c866909aa1dac121884d0b7e07cc64f41bb805618b45a38a56832b009c32d823504ca0edc0dd802b0c5a3bbc4e389d113922c2c3fb8ccf032a1a5c619879b0e7a12ac3f187e7103a1e543e187c50d3a20dc2658577019605341068242832b2c2c54f802b1066392c63987e30f8a1e543a6884d17721ffc5fd84ab032a26141148589019531ce3ce8e49177120ce585802b1cc21a343fe881d0f3a178c3e18e49108d06ee015862d0f1e2aec4e389cb138a27245858b0f199e) (ReplayFast.packedGroup 6 0x283a6a2c13b00560e9c6a288630de613543ae8ba90f0a0ab45078c471cda019c0418daa9e0b0a5401e80aa9a8b00ac1d3875f04de2d241858d449b2f1c943c14d458276020c0b9863f115e12d42648b130a0a108452147b58c8e21747a787b4993b06ac5bbc18903b11f665078689988e2e6a30bc085173515763a8802a82c303bc01586170dea014c07380ed01b615745028a0f14062c2c3fb8913161e327434487250ffa1d3c714881f0f3e2ddc3e187d9190e3c140b04b77908e21243318b7682c30bcc17a829111f605844368b43099a04d40268d96993b15745078c47173615745018be101de039c06d816900d630243328e0f0b7d30263ad802a92af1c9479040c9921a333c17980c90fc1157607789570c2d027628f809d0ab92dde4d68ed292030a44480868c92af382c015490f98fe26b245dca130aa5185e077802b05a2036430b86f7010a0bee3ad82fb1735185e2e28f550b8a18ec30b442b872a0c7457441b78e4a302a049c6510b8a3d52029c2d101de039c07680d90422085c049826f1ea6014c3da8499095600ac0d58069026a22ec43186f5088206dc0ec8af9176e234c46688fb1656243c5cb842b047a08fc422877e9177014c3da8395005606ac0348135117608f411f84b5099a134c33188430a0a10840ec88d5146226fc37a8ca30fc11ed65bb87b4917701a409a8c088f6b1ed46a244cf993a08f2029c2b1035601a409a8ef5115622bc4598b9700a62c4c4868a0d047e07641e8823d0992133c1e28af9176e255c47d84af0a5e194401585c51eae10ac45d4f5780561bd47aac63b13dd3d4e04980ef01da0b44108826f035601a409a803d1ea605cc4558b9709aa08f27a9c3a71c8d3cfe0b98f2f99561e1a600c06d140110ae39887251e7e0adc20e41b7836e0ad421584d30f8a102c1fac8f70479024e168826f01b6039c55880d901de03b416880931a8a3d3424c8875122e08440d683f50276133c11e88f512560da41578b49874e0d6a1b4c36906e21c3c18c49dd82761d7c5778f2f06dd0fd606c80ed01260e541ad409381b203bc07682d101b6039c55883f5042e08443da80931e990a7e3fb8a0e812700ac049826f010606b414f813b099e3004736429f81060e5418e835f079a09fc14986f708520bd45a481d881273d4c04983cd063a04ec185829f00550f9e3af836e853f133c137875d035a0dbc4d5823c81270f2446589dd072a0d7c14f83ed07ce003c269809304de020421481d9119a2e5c09e823c812706b430181a9035a024c0f849dd8b8a0cc439089dc9ea70c2c18f80d5064604ec26783cd11960abc1b4892d11662ff47a8c5c513b91ed6323885d106220b424483cd07de1ed41af83951aca002c06a85a30b4a14942e243f587ea3d34323885d16ee3d3e418882d1a8a359400580d50b4616942e286af0a49351642e8647105a20c41ad835d1a8a0e9a7a6c499095624e25bbc3c71ade0e541e5864710ba305c1af8b4710610b4607380ed01b603bc06c82d11e9a2ddc1c98dad1c8e29fc1ad83cd007a0fd45588e3f137a357271fc491093a24e25bbcf4d0422087432d8f511c7e2dda7a6c65b1e9a04ec7a884c309ee25844b48b971e9d3d4609d80ef005603b4168865b01b20e9c1ad830b0eba13541b7892d11ee3d3e58e8f4f04853d3607780ed05a203641c98f4d1c1204f426384f712d223dc58e82031e9f084c55d4f4d81b203b416880ef013235761c98a7f1e8635746a38f4b9ade32627a4c6bd008a302a7a3c469148538267048dad150538261c98a7f1ade3d0c704835a9b7b1c946de4e0987260e0418f8f45052a38240074f4587260c027a1c393058a391a710c7031c413cde1c98a7e85a3196c077802b01ce036c168862f1e6e19cc4e58b2b1e6239e4440874f1e831d5c3464f3f85e60bbc1e982909e631bac398878685a303bc015865b05a23cc279cc42f09f53cc6077802b0eb603bc015865b027a3ce4042806b1af6039c06d800712f204f4077802b0cb61b7c79887831e5a3cf65f08f3b938a2aba79cc0ed0cb603640b98c051156084c5cb83e90406090c1ca8857096a26fa79bc62f0ce62c144e586df0dd62cac3c187250d1a39e44404f3580d605ca799c7af0fe13cc65078a03141a1fdc5f08b1d0b8214ec2fd866f042608fa797c71506313cb62df8f2b8e0e383a794c3931c8d3ae604283931d7139461c984611ca13c9e1c98e519baa391a465c3a714fd0c4e1b8836f055e0ac446583131ca208f2792c6f51af53c8e3ad86650b810aae3af83710f0a0ab437982aa9e431d443c040618e6a01820bdc52d02f53c7e0898c4d0b4600b42b28183025a16fa4eac1130b922752593c0870882078c59386748d8317d436089309e3b18ac3a185949e3703bc2528c789e331ebc32588309e2f1f0c2fb884e9e2b10ec27d4da38936368a787c43f09f12e365c68c909e1321fc42c4e778c5a093a670c25300563c3c12142a384a60a8c5cb8961129e195c32e82a3172e271473b88f516b200ac0d08bb3112e19cc784862302e203646704f138c3e20b2788c4a109ed35a63588d688e171c2c4014a6f885e127427a42a38056094c008865d14de080c1228f0f0cae316c27c84f7084610bc21d8bb30c5a12846458673075e044402689d10546224c3b583709e1f19d44e88c47169e3c3427c84f70846))) (q (ReplayFast.packedGroup 6 0x5a4335856d0dba1bdc374808300da11844408ab10d1a1c043448695052e0c1418482ad0726130c6fd8371167a2584578864710aa2b82344c46100561a241838393098637ec3f0872510f72bc441ecb190f051f8632388551a9e2a6a344c2ad15021b542618dfb06e22d1459e885512c22bc22b6c2d1037619ac0b4806701de00ac02985c50ac214a426386651e46268c3fb8b4f0486084427b45178db61b9c38383178ada15aa0ddc0d901de03b4168802b00a6036c07381bb062e145c4b38b2b0d122594667890d0b8a1f8437a883c8fc300ac2e28c210f0e1e1438187570fc220f6405803d103f18ec2ae480b90da226404547e1887a01ac0038881120a1a3435086a50fc20bb420382c08d1303bc02980d901b603b407382d1062e145c2b7c96716b22e6a28bc1bb0a2e2dfc01e8cef0c0610f45b7856f15e2130c7944687852e1a522aec55d189915be2e286470ac615762d1851f0ade003a18bc05301ce036c21f8317141e32345a7851709f62dfc10b80690356076218bc05301de036c073802b062e05a40348b7f0a2e25845f0875b00561e0c3328f2c862f1a2407780db01ce0c5c02943e5897212fc5db4317934600ac1f286db0dce0c5c2ae87830e0e0fd63328aee87cb2f040154317956e10745588517026a2d920ddc02b0de606ec18b83e51312283c3c287870e060fd409a817316b2259c28b89bb0e961a8c29bc52f0aa1084e00782950425145e740887b1ca50fd6381802b10da27e43a586a31c050f966238b4f02e604d46f48ab107c90c5e0368ab116fe0c5c5078b4f07cb394c7408e3e862f00ac15ec6f317810a364e78c4c84270e4c53f8dad079a2dc422582fe837700ac37984a5098e320c4b38b2b0f0a1e1c4ab87550e622adc558813500da2d9a0b0c7850f0e1cc46fd405385a2014c13740938c6a26b2029ca4701ce036c04987c30cc606bc0298ab1026a01a40b088f3048a08fc269820b1eaa233429b894482c314dc4a34053812606bc52382d10cc61f0c077802b01b203b43da805301ce036c0b088f111e623dc5858b13199e251c52b81bb03ba31fc3f187e504321e6c6de8f48837710e42058ed314f1058604981af0cc6058410981ba82c3024c0d78a4705a2198c3e180ef0056036407687b500a60c5c10581f70816077446788d5161628c46de87e31cd21e6c6d5409385a203bc01580d901da1ed4523809302c2014c07380db057a18d43ce818b07ea23fc34381ab035a0f946de8821104a1ffc398840b12722adc14686db112a28a473443e58316292c52488ed191a250c11181f719163d5420583e50d56145a343c18b0c6a00ac4058069103e292c4768c8d0d0e077240fc79d0056208441287ff0e62102c28b8ecd03b9202e0c5879d0c6a076c4678a9f1616088c6de882503ee1cc42058ab70db632ea1fac3a7156200f47234317948e014c120823f099a3b4c0b4840b031232e215ec81f127e0b44523809301b203bc07687b502c2014c01580e701b632244d68c871bd22dfc034880b057a292c4768c8d044607640fb840a857b321c5bf89ad123623fc6448dbd062e0fd420581d911aa0af42698ed3194a328c398828d1121202e10581891da608f2205c42d087224e215ecc8d11aa36f44058ca5104a208c3e2842d08161e6c15e898690171cc455b87550db6202a40fc93f05a203bc01580d901da1ed4523816100a6039c06d8213043232244d68c8711fe37a45bf8f21047e01a4269883d099a3b4c651843903b2233c5858895103e1cc4146493f85a203bc01580d901da1ed4523809300a6039c06d88f111e62c2c589893f17ae32246438b7716fe36f4034821903b52f5e09a8aaa927f23cc58988f116162a7c3fb802b0c6a1e740c58e29127e088c398851703b606b47aa4517810601a45eb85169eab076c72d81ab19152dde4798b13191226b4643891b16fe0c5c03483f51eaa24e421c8b769eab23cc589842d148536ae36d8ab69a8b06ac1224a518d1a247418b43f5899a07dc1fa847e948f024c07682d101b203bc3da816110c627a622e8f43074e0c041498d6f01fd024e07780ed0056039c06d809313bb1d7426a813b0cca0bec6108ba90086283c50188750fee224c5f089170332277241bc36f06e20c6448b8355057621d2405ca3314b226b45d788ff10920a3440587ff13d210b43f040939b56036407780db01da039c16887b502c2351401584d50eba291c398872501261b6c1aa868d122e220441b826e812700ac3ae84d502761174300826f168a1efc049884f14b229544498b2b06e21afc7594a4781de00ac3ae84d501b203b416887b51b56036c073805302c235142e2813b148e1174300826f168a1fe43df879914a2213c3288f5494a3294452c8b0b0fee3c844124f538cc606bc75fc84f1d7e0912523c0ef00561d7426a80d901da0b443da80531eb63d4c7148f57148d3d6e077802b0eba3d6652a8f5796561e0a7a9c02b0dce3d3e3328bb89e43084c31a8c89047932167148c849b5736ac077802b05a21d7426a886301b2036c07680e70f6a04ec790830b06de24b445989a118423c8c5cd87830dce1c947a44f2181de0b4406c80ed0f6a05845a44eb38f061c941aa868d122e220441bc13b00d206ac0b9863f11560c645cb88369b5703bc01582d10eba135409d80ed01b21ed40b083a71d66) (q (ReplayFast.packedGroup 6 0xfc626a813b0cca07a2049c75d0f061ce439287850d3209ec26a813b00a605c445688ab153e2e5c59e836f06e21afc55b8eb303d22b4c05e8663047a024c2028ca087db079c09d84d50eba0fb4029817111562cf41b7837104de05c44598a0d16b2259c5b684f90f0a1e0c248849d07f21afc34c870918750fb60f3826287d332ac0b743778f0639142ca435d83fe08f21a3c7c31ea509ee332827a8663064c319822084f71d7409d84d504f622ac59e837106de22cc5068b0f172e000c182c24303e311e442687850f06069c3898699083a0d5451e891710061ce418c41e783e2079c6eb827b827605c40098e6c83e319743ae84d5027607a41b7892d116623dc0b880b107d107a605980bd184605c20f3c13b09aa1d7432e81e9034e079c158888103e20dbc6bd82e30dd639b434688b30e1208b6506878283e324b459e88b3140639b4171878483d31d7426a813b06e22fbc49641e78cba1d7426a813b034e07342e78043009a39b40f2cbf30489073620384051d7d069e35f86c90f0a213c0d1cb0f140506860d08f13034207cc01b802d01d6037c42a8857155e197426389d1138a1fdc5a78b0f0406090427c84f7026a37a41fd83d11562288c49c84711e0d068601b802d01d6037c02980d9045a069c0f8885704f6131c0d181e903d6079c0d081e5066220bc3f487af0a4e0734182813b0eba0d1c1ae8a0d125a25a43c2878306de13dc374872708da20da1aec8b311ee247c1f4887508fa03f2182c0d906ea0b6c437835d060a357a1bac393100a0d6c1838d4107990d1e32e884d14aa295c5958b1d0f06162c55d4331904e1fec32e8857098e00b43fa87bf1096295452b8c11163a2aec2c083f485a304f479141f1834e0364029822d006e13b4570882d106207c40f481eb05a107c613d8a650ada002c01a8936834f014c06c822d006e00b442a826304d220b44188a65001600d4437835d1aca0e4c0c2c081087621da01bc05301b2061401b826303e235d201bc18500a6036401b81a7045900de029818507da00dc01a883110d634e20f8c185034f187c0d34185805a0364437835d030a187c41680530a0621ac281830b04c610fc26384f912c2259c59e8b2b03e204ec1f341f19c160e4a0c2c053005a21bc06c835d045a06140f8882d1062122438f879907e21f3c1e6868f06ea0d1c131843f14ca002c19883930dea020465b437584c20e543f08a64868f1fec185827b03d207943db84c70cba0c1409d875d1a290c161bb8375083d07c606c8053045a06141ae830b005a21bc281886b03e10bee4d085c083e3140c0298263087e131c27c896112ca2cf458981e302d202041f38392839b09ec0f581e70bba158a0d3cc73105d00de35887ce805b069c01681bb00a6193406c861f0c3a20b441785a30b4a1abc2e287bb07de00da0d3c02d0376014c32680d9045a073428f851d0f9e20c40f885a30b8a21ac281826106be0fb40d341f18f9e34920e6c0530c9a06ec06c85a5005a31342e2861b105a20bc639803786be21ac281402d8376014c32680d9005a169401b8c731a4900de06c80530c9a00b42d2803703760d741af80d50e420cc41ca8be3072500b60dd80530c9a036417d86af0f761f3c4e78525078e0fac116835f001200b430f882d0c3a140c0e685a30d0609ec30481f085f7014c326882f106206ec06c89cf06be186c2d1850310d61a0a01bc0530c9a036417d822d060a00dc4e7852506ba1abc244882e860b0364029864d05f608b40dd8c4d060a0d1c4178683091221ac281835a860b1f3c358835d091220b42ef868285f70f240dd80530c9a03642458487105e2d1c1ae41bb80a6193406c81bb05f61fac42a8891105e201c029864d01b208b413d81a11bfa0c12403c0530c9a03640dd87eb10aa1874403489181b2014c0dd87eb10aa193406c861b100f177c2d14805872636b23f5c64d106220b430f822d0c36169401b8dfc8fc3002c6b242fb80a6193406c87b510ae13b441687fb05f615b2182c5df18990bee32e83050eba0bea2b6c3951ade26fa17dc84d16e6295a0ddc0530c9a036409e875b0376199442b882d0ff60bec182c4b509aa0e544df41bb80a604f426381bb10aa19741828f3d07ea02d4388856b132226344538a3d0202200c009847116cd0c16263813d0eb60bee4268a5914aa311c3fb8c11165605cc121824507ea1e0c00980b100823caa0ddc0530376180413d860683771934418882d15c206ec3f582d185a2201434a42d1900e2a6a0ddc64d105a1fec2638b45084213e44b08b0f0eb619944264053837603bc01580e701da036c02982d113ba3ae417d42d185a203bc06c856d0fc1014e07782d101b20c1402987e1973622ac5f0863b0b8a00ac2d1856507eb1d6c1fa468987260d7a029c13d0d120c1402984c700a605cc5ac896711562e5c07380db16ce13e41088491093a109461b823c8d1303bc01586f7060a06ec02982d101da1184344813d0fc2130c79347e182e62d644b3860515e21f82344c0ef00561bdc0dd84610dd21b74182805301ce03b406d80d9098e1a2409a813b11020e4c6ea868d0e021a5414b8edf063e2ba2344c0ef00a605cc5ac896711562e5c0dd82d116ce2bc427c8211092212743238855047a2b841fd869517f61c043464305837603bc015805305a2039c07680db00ce) (ReplayFast.packedGroup 6 0x32d45d780770326144c115435d806e079c0f8823506b90eee01b81e703e208d440485d11d9e08d40f3813b00a605c44558b9703322c3c59e81f1006e12b425385d109aa09ec3b5863906de21345fd831107232904401435d9012174476742358276079c029817111562e5c0cc84d5048a2d644b38b0f167a320c5b684f9093a0fec3b58bfb06de21345208713100507c60298037005604ec11a41e786ba00dc0f8802b0cba135409d876b03ce01dc67088f5172e2d6460889c502e22bbc2c0867286bb00dc0f8865d09aa04ec3b58e31057700ac06c80f1075600c41ad867306162cfa0f8c0370ba207c413d82bb10be180401b876b0cca00ac26a813b06ba019c2b085290b82268c6088c470fee224c5a78a5502e2090c122836f06e213e427b80df01e211e4202804107a22b521aec76b0cca135409d817310ee22ac2108774862737345a242bb806e17440f8827b0ed6199401584d502760aec57785c10ad214a44f28f0f0ae225844b38b97161e2d641898aa702e50c4e3b58665006e135409d885914ba21dc03a82d5046d0aee3b58665006e00ac26a813b1346304462387f711262d3c52a817302e209141b88e8115a203ac06f80410b9d09ee40483b3174907c63b5866509aa06ec0f3c13b1cda18fc45581e9172e2cf45f08243048a0fcc1b885c108f20acc2fd897a8377020413141a78f86198c42740cb8c6a032a01bc4d502761d7401b836f167a280c49689a11166068413d8c2107ea3c8c3c18e6d02e21b9c0b5c0b50e0e3d22049c6e70e6a1dfa01bc0370342079c09d809302d61bcc37a85c513ca14a40d38e6d11562f8479141a7834205ac37980930dea0eec13d875d09aa04ec405804300820dc449688f7196105ae1dd803704f61d7409d816b061a069c600878510da283c4508c4702e2014c08041a782d611b423c83c101260eec13d81e70eba135409d81a70376280c61041bb89aa2e5c59e82430cc60c4a0d3c13b034e39b45ac896709ee09ba0d3c80b00860104267416b8eba135409d8ba901260eec0d0827b0eba135409d8a01008621d400388dd11861e145078a03188e1fdc587817100a60d7478b88d681270eec0d0827b0eba024c186831103e205ac0d38081088232d47608735121a281c3bf416b827613543ae81a1068e09ec36d86e703762adc3468b9f156201a415c8bfb0576234c4668b59172e05aa15dc43903b2063c4d641a783e2024c188830d077606843ae84d50276069c034804d05760e445cf8c21141e311c3fb816b82d608f402981fe8723102c55b87350efe283c6238c8d0fee121c0b541a783e2024c188830d09aa1d740d083bb04f62ac420583910cca069a1c8cab10b9e2adc3e287350efe0e44503433d900621220f8c09306220c341dd81a104f61d7426a813b06e224b459e892b1166280c52a81f10efe1ce419e873502d601a45588a3f156e200c3e0884883e31d7409d84d506e224b447b81a104f61b6c3738ab7156206ac658409383e2079c09d8093116612240b8409383e2122c04083a7006e0fc41858a0d012635e2245c1f107e20eec0d0827b03ce1d7426a813b0916283452b892d0cca2f043c182d50dce1c9441b448b916605ac244c05304d107c609d84d50eba0684787896112ce2e5c59e8b0f165607c41b84487847a082c0ec41f187761d7426a866503e215321f8c13b09aa068401b802d07e2156c78743f1806e079c3da875d09aa15b21f6c92d116605c21ddc0b3027634740608be107e90c16323885d106100de0d0827b0eba135409d803702e222ac4598b97167a28341b783710f0a1e0c36d86f50dce1c9c39d89530d1a24142438005017a122415f4037834209ec0f3875d09aa04ec02980df01e20c1401b8783141e280c62387f711262c3c736837100862ac443a800712362374461836f07760f0c23d84791092213411e85f5037d0eee18c8713109221342fa8407037e0d7201bc0f100a61cdc3258036860b037c0d0827b0eba135409d83bb060a3c3c4b38b59165639b43c2878300d21b6c373872718150eee1b7863f167a01a45018ab10f0a1e0c36d86e70e4e2ada182c30b01e2037c06c81a104f61d7426a813b07760c1445588b3172e2cf4506823d0f0a1e0c23c86e70e4e20da1ddc0f101be036409d8305115622cc59e8a0d06e21e143c1872703750c1677a8b4883430fb418281ad03561d7409d84d50342283c449837106de280c5f08c4704f605c40598ef50b9e1b2c79143058eba04ec26a81a1141e224c1b787f7188e0fb413d823d08f202f409d81711cda014c03481f883771afc0d581ad1562173c3758ab683431d7409d84d5034205c44558b3d06e20dbc5878b970376199418241a189161d7426a813b077622ac59e836f03420cf43c141a183ce014c32581a08777079c24580530c9606ec1f6827b1dea39b403380830cd601a41dd80f103410eee06c8bd90b8a29ec2b08ad90ac609a428e83bb1c761a520ddc48b0eba135409d83f106de24b4459817101be03740dd456d8cca384a292c18b0f15140e4a989ed0dfd122e1f6827b03ce1d7409d87850f061a6439b87250e72024c3248121091622ac0b88e6d00ce020c33580690b8a2f642d180ad1c09122e13d875d09aa04ec5cb8b3d06de0dc435f868d07e2121a244c4050479121e1b8836f110220dc02684790479)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c4e287f7169e2cac587824109ee13e43c2884f109a11f41e8869915c12c0632e84c71af623b433a8b850d3227444e287f7169e2c3c12084f7109e213423e83d115c30ff453dc6bb0e0a30ea537ceaf09f229bc2488a7a95930acc15787ca9537124c24f8a7a94f31c0434a4a658f061e14798872514c90b863ae865d04d6131c53c82e1141e280c5a78b0f1d5e13e442683d108e229ee2118bfa85c31d7432e84c70f0a0b844e8867485c3224c5a78eaf09f20f4421182e117f611b41b54a798eba197413584c715421e0c3c289dd0dbe1a6434687270e0e1c142e4884d0ef229542948c110b71299636f868c948f2f2c44b4a3f9bda2132518c3c30f923622514cbcb1575280638a830f0ad527e623289cb165612c23e6c7fb0c41107e20f838f070e1f3438e877093db1ce439b811906b5277637b8784939f15944dfc14d0b7d26ee37b8d7a935f0d3c6ce859485cb0b941e98b008d57008c1ef86ab160126361cf841493172a7c59747658ace1d942df497b876a10524bcc423097a13c24acc1f71275255e5228bb6871b020c6c6838d0aa5251e2128bb6928b18b45d545b18b6213e24a1c31f021a2ba249fc75f0a56194c2e04937855e10a45a58dae925731243c345b18dee021c4b2896712d2284c5958b1d0aa61e142d8867491db2f2c33a48d796561e1246ac8811cc12336077817082ef12740bb48c596321e12453c78511432c6427c4891884e3b12413c81901d22dfa40cc17102ea00fc68b48078cba27444e58c4716562ae433587eb156e38c440380ed026a20140b984c700d20982403ce3101d234da335c7550cd520163fb8c47026a05cc02082448feb1d543c247eb8e6a1b9c3c344cf84a6133a3f4c90b047d1f8642387c10f8614ea3e7c13500d205b23dbc17102ea01d46f4478b8de6020c2ee477595920d3a3a4c68d0e431f145fd471f923a1a32365c009001a0492357c85707361372341c1f50ad519ae36d87848c3b094c404460980ce1b622f2cb6f06111776797817487d304f41f48bc08ae31d3c55b456d800e2ac44bc8ab70a761e6c3e187de89bf03ac03b816e899f20241f844b18eb61e0a17dccab0f0508262c885930bca14620f4c6f503cf2da4648419383d2079c09e80f1031a08241f8808502de22b455f82fb03261d0c6d2822b8c6e09a20c9c0f1041206340f383f1027a02140b78c47115a34a455f834111562f842678ab705f60e8c332819305062ac42b48cf315dd064e078813d010a05bc62388ad1a522afc1a083a319e60d5448b841d12b22adc078813d010a05bc4558be1115a34a44578b9515de15a418d8ab1068a08ac1ed81930961133e33287610ace2bba1a0c6f10a160a143a089af0b2a0d041a741e983ce199409e80f1031a1d9c0be81e907e105f6042817c87e30e8c1f642fb83ce04f4078818d00d605bc455820907460bec1f6c5d117490bee1d18be10cca14bc73f420983ce07a207ec20901f908ae141850d045507a609e84c701e205c45ac8967118213e421d826283cf199409e80f104a6316c2638171181e230427c88ab0936108c5cb83c519c2080c46e800303fd065e2f58518831b00dc015813b09aa079c17d8085193607a40c68665032d0a1e0df88c511b907a642f8749101106360f382fb010a00dc015813b02e622ac5f08b3d172e22bc26a86650ed632c41f98aef0b82090c31f81e90c72159c295847915ba0c6448b88c5126a0f1443a81bf031a0a1c075822a832f1dac04280f102de2ce457588ad115622bc62385690ace14bc295852d1a522afc59e8be115ba32fc31c8e35032e1bc43a08dbf14e226bc1a0c6230f322064418419789be2e54346822b032e2fea17dc6650682133c1f881e700da01e401b802b09aa04ec3b581e915620bec48d88f516b23044495817115de0dbc078856708da0c620f4c13b03d2037c1f6836e899f0fc41a084d5027619943b584cf02e222ac5cb8b3d04860bec05e836e899f1dac33283f103ce0d04036808300f200dc01584d50276037c17d88f5172e3044495896104c217041b884f10a5a0fe42e742fb83ce01b403c8b7f11be231c3b586650106135409d8cb1048607fc1e18479037e0dbc29582fb125910160ff83c307823a521f8c1e7068201b403c84d50276014c0b888ab172e2cf45f08665048609140fa8ab112121dac2e083710a5a101415f434182760fc40b988ab172e0d043328198891718cc0c582208777142c3a08590868304ec26a83f1006e079c0b988ab172e2cf4332876b1962090c1b883bb080a079c09d817311562f8459e8b9709aa19943b58cb10b820dc4027852d057e14ac1a044898862126c27844878d7e1b2c2a843f1806e00ac0f3813b02e622ac5f08b3d172e1354332876b19622bbc2e082430c7e0dc42b4852f0a5a11e4202898a877700ac029816d11562f842e0852b0a5e07d456e852d15de159c4578a13162622b40d68adf0776155455f805300560fc434f86991c2e18cc6d243f192a627b437d43bb97a2396c61d427b8ba209ea1aecadf04e7005440542358c6e08a20f8c4a7069d079e332813b09aa079c029817111562e5c5878b3d115a34a4457803703e217440158243048a06640fa823507760d7413d876b0c720dbc1b8884f06220acc2fe83f11b7e1f2c3a0827287e318e41b8884f009a0acc71a8dbf0e82) (q (ReplayFast.packedGroup 6 0x17440428b950e9a15dc34b877304ba2c5c611849f1e31308e0158085162e10bc5aa84fb01d6037c4b28967162624345098b5915f6001c461890504960efc0f081e303820f7c62782eb0dca0b0258bc42f093a31f23b9c085027a1dcc1378269086a03bc0b6899b115e2c4c6004773885e21da349cb171e71049e1cc87930aee184c3b9802b0cb218ac44b89c713a22a7c5a781270956127c267824e824f1a4c093802b1e72133c127825501de308a3b9cdf31a56049a349c399024e00ac6f98b950aee0a5c2ed86930bca0dfc1ab469386fa0d5a2f2c399134a0c0c18f8544825711842f241278732053c3c983990aee0a5c53a895f012e2ba418e8d348017049c005812a86c30d8434987728f1b12943c6434193320d025cec49b17392f8e32f8ee88a830f2c2a04b9587321e4a26fc4df1e19136626c8e9096e70e6c67c4b2f9e1220224e6c5c513990d461a88ea2801b003468642d9876a0b624a0c63312812c960788ee6866303d41984a3789463bfa454c65f1d3d1fc637a8cd6877319641dc469f80a63302172c69f05c900b6016802a882f0ecc20b466f99b200aa13dc25304f5104e4308d9e8803127c59241958a161bc42aa414f854637cc3c7814f0bae0e5c3c9876f0aee182c20987f10d6205fc1af414f872e1e4c6f985d70f1e0a8c63885770d2e175c32c874d05461e3c01587bf146e18b433789c5161e053c0ca84c71819053e04386590c5a19bc4e88c8d1c66271458789cb185e304448989c7157e096421d8e65180207846068847080212ec068893917f62be445488fb05220bc43728b950d1a011c3828da501c6053a51bc7bf0bae19643a682650cea27145878c0d098e2eb24d8cb73125925ee58c8c2091cb1ec43fc48a1898a13e22a0c4670a82309a151c2a310c9117e2628b8a854709b45f1865b00560a8c22f8bb30c5a131c2108b8a8f9b131c5c546578cae217a369c75b114d19a645087868c9f13145c746218e4e28da2bac41d1479132e3928e210f050a8e432826d02f60a8a164c6df0fe90a8e13688650cb609b44328bb3059209ac32b83af0f26131c151874d005618b433989c5161e272c60889d1169e1fdc4e38a9f0cd2213442787fb0f7e1fcc16d85750a9a132c0a68c8303ee29043b288028aeb00ac31683af0aee2a8c54387af0aea193c252835f0c420364472457389862cba274c52b0f9502c6114822301620802265c4c514dd120e5c189cb1656106e3af89dc864b20f427b42c997660ea45f182d90592219216cc85f059b175c5d242c9814211841d48be3060e0c2414984cb02f2196c015862d04d60a5c0bf866f13a2272c4e287f718222c3c16c82c9059a0f3434a832506b50b6632d8293052e0a5401583a9001e13a416c841b10a6193c241441b85260a5c3f987bd12f615dc36987770a9a0c9c4d842d988361b5434a82d91ac5120e32d87890cd215cc5b88971063e120c1e645738a9a31a40f987cc89d315942b98695150205343b585be899702842308be30cb600ac316826b07520c2414a8307174a131c4298673094a193c4e389d11396271454f8b0b0fee30445878ef30ff613a4265818289d30a4c14a83a901b20414112800f0f2a07cc16282c9059a1ddc1e684e91b51328627c84f707a20fe42488b749937130c0a6875f0cb60dc44968b3d11ee2c744b0854d0ce6085427b4be397c609b2241c48301ad322e1148225017e2b7a630c73318c12506284818b128131ce42b8c3498931d747ac8eca986f129c611c189045107c614081f09833189c4d64a6194c219d2600c18b03c519ee3a987250efd19e6147834e8627194433d867906252b163748ac48daf1b5c1814a39947218a464389ad148a1e143c387351bf52fce22e830697c705ec4324bd797022ada5d4cb810ce92b8608c8ae096371ce42518b1b0efd2dde028804b06e12da6160890191061a32010c2f305ea0acc1ef80211201287e3178a1e96cb0e741814b4d911e28325a5c4c315e12d2639c8bca962b2c540f14b47830609dc1d84b0183562d323bac28301e61dd45864a9b97f6290253dc9350f8e0d52529ca53109d13fe27f8bb6853f13e454d84f6839b196c5c58b050ce61a6435e89d1156e1fdc464824507f6013c2fd81be82f72cfc32e826b0eb60a7c0e68bb314f618b42e48acf02f50a7e59f829f022e1cec08a429f967e1d6c32e826b098e29ec3168d3d023105ee3ad865d0c522c042df85c10e0e2d1c0bd81f50dd2080c14f878496031d6c32e814902862d1c2dc852b0eb619742638b8516020fec60c4b478e0e15ac4c78d7b0d322b1636e8ab6839b1d6c59f81cd0cba09ac562839d0142060c5d9827914f618b479e86231e3d2b163ad8b3f039a19741358aa10f0a1b7c34c86f70ef2181c2948ac512c225a45f08b1d0b722aec2b2857f0c46168a562c0a3098e2b143468a6f17652b16380872715722b141cb8d4a967f1974170c75b11d907363ae8b3f04d60b845d981cd0eba197453d86230c5e18b4733814d02323cf46bf4ae18752060a53dc65d098e29ea0e6c75d0cba131c59f81cd14f72aec5828b8b13a227145708699169e2c3c1fd84f7109e2134248849d14f507363ae8b3f0cba131c314862d0b92053479e85c1127e16fc296852f190e1c1c4838a451752073415f4b3f8cba23b2597c14d04892b8632e84c713a2) (ReplayFast.packedGroup 6 0x38763a8841c9c2f271c4e58b0b1656207434d87869c27373422d8a8f89262a3a6b0ca810d0d1f463e88bf997f21a5219ec3c309820cf222dcdcd09ee116c27d4af7872635821e3caf915ed0b5e1e382d717f1371e14b8dc69aeb357c07580df1ae938163398c0513a201a403a8c4716fe037c0b8468781b20c9e1ad835f064e1a1a5e9c47b09ee2f4c1b54dfd88ce1132362c6df05e61b143c24ded8dbe1d643c24bcf8e662f3a6f1c3971a91374e05285629b9b10947624dab81ee38f26d0c4c5114d0b6e1ad82db06ad07ce0f9848c94531d6c5144b4996921192583c62d160d32de0788cb69b3f16e42e080bb0ad5367605a856a9b2b1d5c2b84d898f063cc41648725156d35fe0c18d4b011d35e632e862b157639e43a18c0513a2272c3aa874f1af113761ca885709b935e60978c471656125c7988c0a8f7b0e9c69c80a5060e2a041628695158e358a1f7c3ef0d621ef26bac4d116fe01a40b94d6589a20dba6afc17502e201d42684d159a2e0bd468a82f29a9f272c4b94c6b82662b72442c13902dd1fb603687ec87f30fe4251802b01e23baa1fcc13f00560fe4077888487f3092c1fc83ab027e020c0b988ab115e2d6459e8a1313962e0c42f876b098a31ac0138b7906e2124c2108425055a24cc1838301120a073c14a800f007a191415f43f9849600ac07580df075604fc041817316b2259c4578a1311562cf43b584c506e213e415683f90c8a108418383011e0a173a6a0c0f701ca2ac269ec471109934e60528297061134d636f86eb0d1934ae1b8847306d9297e6088b2b0b7e1e0c2b28a5f0b452a4e33a88ed1396297c5494d1d93962a4e6088d7e93431c2438a87830b7e268450649cf8b4619944e744c989922a4a68bc4351bc534561428dc29a1b333c73443218cc20c82498c71112613426441891d01820dcc02882be8183030418c4cf98e62279e373877c8a2b1bd44018a3b10ea0d5449a87a10a2a279a677c41d19c328f44014cd986322474520426b8cba1d6c6bd425584aa09aa66bc7c10f8a24e44be8a710a751c2e385884e84df18b439d8b2c84c30c443a9836e84ab09bc13082551983014c7184cbb83ee087a403c135025e2ac23ecc807155d12c63ec84b0819b0e3c066838899731d6c17d869e996f1cec2ee4cab8dee1d6c70a4ca98c6a20545d787de98ef1e0c611cc77141d2f36110849904012f265588ac4974322047a04aa78c5e2a44596899f13a2272c398872501b6039c6238b2b185e2ffc3c28aa70aa52d365a685529653056c18f8386962f01e40128554954f1b0c6054a6b81b63aea523cdd312e527e64e389728f232a7c55f8b0b04521654714882507c61e424f1c7111005239e32c813f1a1e26a445548cf9b4205d22a0c62d0e762f3208fc31d0a8100d608f803515d123364018846916319644fc40e181c22092414c56915551dce58e8a908ecb2ff465589dc8e871cdc52347398e861ce401542db823e0b6a39fc6f51c3914f633b89cb1656274448986f50102110429e878506ce0bca292c2270a4a08a2367c13d0106266c0b6818b13c516362c783430b190cde0ee81e30082070219ac335066e1652186c30d096e0dba26bc7af0ff10da615986e305e50b8e39785670b250b3601580f11a1d018e253842f09f6018c0f84029874a2ca2013c2e3004e0ebc166402785c6049c014802709ae0da2356c3af16510da609382e3004e00a45d68431005618b424e84c514d5009e013825885c7049c1e7802b05c603bc35686cf0c5a0da41d684db059e03fa1b4c6cf0d5a049c1718029077e10c424e836909f51b3e356812705c600ac0778aa704ba10c424e8b548d5b063401442e38052063417144d78862130c684436992ca259c4b48b1316b22c7433b867500620eac04081e102e6078c2fb813702621cfa171c2e3024e093c2188cf500510b8e093824f086200a4553813f17be05cc1ed88b0824f0b8c1318029024e135c1d6842f054600ac077849d09f6259c5ac8d0e85c70a8c014813f06d2259c1718ba086d300a409384d7075a10bc45042e38546049c0358077005204fc26b83ad085e0f04015896312c2259c59e8be116b205c406f8875122e19643b284c500560da416e82e31716188c315858b0b0e32d441887990d59135e151802909ae063412a44d7854600a4093842f09ae00c432744d7824e10bc01482a3027e131401584f912ce135c5ac88cc89af0a8c227c18d04a1053e3b58c0c824f0eac3c98a5b00520eac151818d08c200ac0938b450d9e36541838b6f0bb6095a093c02907560a8c0c68255098a1814018867713a22d3c27b83d109f100a61cc8127029e135c3c98df30bae17441cc8577052e113c014844d063a0d5a014c577052e0e6450a83090602073c0148bc8889f0e646f985d70aee0a5c3b986650e9a04f4302826f08c2131c50a8b4501b21efc227816c89af049c0a78df30bae0e645ca8577052e135c3b9c067154e32a226bcb95024e135c12b466f96e20f3226bc12704ba10c40a78df30bae0f3c22c802b0aee199c128849d03121dcc26b83850702269226bc2970d6a00ac6f985d701de11641cc84d71052233c54f866f045120a60ec81a90492187c41444d781de116431b835f045200cc47381251626031c26b81d88ee703bc3d786370452239c58981e2829f049c015814f1be6))) (q (ReplayFast.packedGroup 6 0x21c37b89bb13ba1d9470a8a07141a04dc0988a13163a15542a98677003e17cc4408e2a8c2b337c01586f70c2a09c4015826b005d13661d088570232136230accdf005600bc12a80870dee37b40298175115622bc4598b97162624345098a0d187e191c16d8d17027a18543ad86650f0205f446c85550d4610745db8c1783ee133412142db90ae20c41ca84ed05b635bc18e8c169bdb09a461fccdf005600bc61f82549b0b03a440344d986be36b426c8c1688373bd44598a0d0835357e45e819e99bf2fdc66f82709a47283c30bcc470c2d337e644802b17ee095404386f704d2014c66288ad115e22cc54f8b13142628346d78e330aaa154c029802b0bba114c79887250d86107455b8bb712ea126452381f70c6a087c0c3851a99132fdc12e4c8381ba04cc0b74c3f810e23ba604c2af1b092fde604802b0dee337a56dc0850eb638543c28a0f188e2d3c0b98afb027a02bc12b82511e2a37340738ada8f9f014c252843f09f6258c4b38a9f16b21f3c72f4b87894a10fc43f896312ce2c2c59588251c521e6c6438c851c422e1a5f3c83d19052e1e36d877e87af1ce454f8d29044a0f5c1a54b6b811e147c13c8182963310fc3798b6a95fb320c26386650eb6252c4b0442988520ad41794aa5957219ac3f5868c93171e142298a0f140e03746238a1317fe209a467c7330dd22cb2118c4a5153e08c23eec85701fd066e317819b16bd1dce79b8ec2847702dc0b8423184620fdc11042318c5e08a4077822301b603b40738231078210bc6918b7f007a08ec2628f28847718bc5d54231966611d4110caf10ee625a20cdc62f0462088412a84a50cee271c4e88a9f169e13dc12a84a5044611d4252822901b6014c0738139033602c2118cb1313922a42110c62f03b6088411d898b046108860ed804703c60fec317822101ce03bc06d8ab110ea00ac0038a191e9a237454888c3138e272c0e08a9f16162cac2f082230162132c1e0847d10422bf470b87dd17421e12110c1db03c60fec31788cf044208a405b849909562cca197c255065e19dc5af89c713a22a7c64681db027e00bc118c05304620882197c2550c520cbc59a8173115622bc59e8b1303c6076c1fd85f71bf22fec5528b19183601343af8d2a96330954644875f15a52a9632e802e865f18a412a813f005e014c0978c8902ea0cbc0ed4a498e661cec14842b1856201bc1794a47893226fe0fb8224932b3cc46f6868d0ea629922d8c4ef098212ec17a83d9176d0d964e58c2f13a22d3c4898c8d0dee10ec2d8808703c63c5417983db08d60d94068405987260a5c18483010d1201644e946618cc216fa1ebc479017a2cca0a7c4c5029d0b7e11580f1148d08ae115818d05be0eb431584210cee272c4e28c11161e0f5c033808100ea01a4184829309b614140708861085a19640a243d78c5608ac33b89d1188e063476e82df8c560384212867713a2311c5a781c512722edc6af80eb106613440348b5e838b124c0e2422b84aa18ac262897313a2272c4e28c47112630445878d0f0cb204fc3b5887d01d6037c60685c106e20ff402286c705be173a093c91f106605c40ba81310fd9038636789bf031a0f441eb83d30456049c4df80e10d9e18ac217843107aa10841c98dd5142a0c7c32e8673138e2a7c4ca835a942b0e4c6ea8c3e937f08ac36781270c5610cc21882a30e722f9c75e48eb8cca26fa093c22b024e1b3c1e884c70eb613dc58c8a8c824f1b3c115842f086610c41e983d110be0b6409e8d99024d1b3e115843104ae0f5c1e8862b0d9e23aa4fcc019101523ae115862b086610c41eb83d111d60a8c39c8b8691d708ac31583d117ee08ac219843107a20f5c1e980e1085e0eac31583d5079e10846ea8973138e2a7c4ca8a1511d5265606c8229023523ae22c83ab0f2a25c42ed815b025623a614a800e81c318ac39c80f101c20d3a115c3d107aa08ac12e862b049e09640778229153e27e2367c737170d08ae12a843508720f441ea822b154a09a413880ef045223a4475899514921b3c39b8ebc8d9f09a40778255082609ec3a68c630d9d3c360c68270954b08ac12987370cee2a9475e4d998e7203c41a78d9902e108ae315822a9e1322447238f0789ee13ec25d843317f5030e18780c29e0b00ac0788193091e303a243ca13121a1b9424382ee81e703cc0314eff953e0804112453f9d62124c24f853e97cb108c27c4bc58e72128c078817117ca249e01f8927169e0d3c1a584fb09ee0f4c00b80b917893ba60158edd82ea03bc1274e4b80fa392a6e9cdad1d1527de09f89f7184126362628c0c90e715dc4c646d7898a21cc687400980120a5436b8edc9aff0e5c08c85c91afd2b662e480a5073a374c56c81830a3a35cc1628ddc9d170f342268e8a9dcf214c3564ecf8cb22cfc79e857f0b7d00a642980289d9b37346d1845a9bbf1d6c6ef483381d620ca762c2c5012a0c1a6cbc7511b2d3b06218842517f539ee2128e7a9a9335240474ebf863a0df4226830686a72b1c4af82c506a60e1a75dc0a50b92227c5704eb99c5a3ca270bc7311c2d3ace27d84f9094a391c25f8bac9d3f2a140ba817100ea3a460998ab09cff057457b4e478926127c5fd4e458d1a1d5c5324e3d8022004c0b985c91c7702940a88ae09c3b1e1c3c186b91c39360e14a8d82950b01a45424e218eae) (q (ReplayFast.packedGroup 6 0x5422e5ccf5098a10943b24343827e1d7c657421d868609741a182550b96020c01587970de622ec0178b510eba087422948bb80561e5c379834304aa172c0418aa69143138475c482781da04fc6628b5f166a22cc3298a0d14711e5e1a182550b96007401588a1104e06940768cc516b222cc4e58a0d0cee19d432a8a38834b215c12a83a701fe351c26d81a50f2d209e5488b5b104d22861a1801d08ba09542e5802b005e13841cd84ad1e860c1c18081cf052a003c64c815d1c0d209e041819b042e33122e5c343049d04a63058128868700ac413849d06861bcc46285cb13ee30845078c47169e343c74980db0fda38fa2e5c4a1003a3ca40ae82c50726172c6ea4343904e12941a18647003a215467184ed105a095c04188bb126e04fc0b98b5912ce228249bc4a11e520e4c22c8937058a05746fe48bb8686209c252864710aa095c041882d09da338c015801d084224dc09f875f13ee05cc45d82fa926f1284794839308b20b140ae8e2d08ce1c641e682cb0d29231621f86f301062f043ad8a0f140e229c6238c8d14262bec0f08c4f17e122ee04183d109de109431f846d0e12255a413c34304a117a6413802a8b971154203845908cd0d0e01588270685101e225845507990d0e2e58343080e020c32c85e917062cd471f89d1026604e4646883f9cca2ac2203c3430b96007423084a1093a124425284071e4d0d0e2e5824b0106006e015875b0cb22e0c4768b3513a204cc09c8c47191a05d40f1834300362f62203c02b098a1d7427c88a712c2259c37486dd167a2c3c595878300461c24382836b109a212432a8407172517a604184c11b9a2de45c28b8f12ca259c32a8b1316b207840f185e902e6011c00d8e4e8b9700ac00e84210b961bcc21f8427107e38fc45d89f718421fb450780db1a3d22ee2508f26907f22fc2e548278de631ea3accafb0d66209a3a9c3931ba91b163a987590d19172e27783d100561b1421285cb09221d965db875b0cb231ec5c188ed148a27143828b408b971b142e5802b0d4b13bc3ad865918f62e0c47686dd139627145958b0f1a7a1a92362c4ef07a200ac00e824b09222dd41fe875b181a342c52b45cb87a200ac25284930496020c2128ec1176e24e42e585e714891a9621283d115f2185c4aa8ab909651a4e09087728c2f10941e88ec115f21a344aa8735096518564018a451479179e3928b1f0e9e2f2a2e5c0af0cee19d440d8e570be62d343c340af93a2272c6238c2f02e605d45ff8555015e007c55844bf8cb619d45c2892b1af6272425f84b90e061d5c66787e707ba1a8461d451b8fce0f743af88a71d2619dc61684b7090f179c49d440389f625944b38969199e2cac58e883e86cf021437b84fb12ca259c4868b5916560bcc5fe83670f090cfe1ff840305e6172c3f242ef98f600aa011cccd0e95007600e833f00460bbc5078b4f17ee120e13684c7129d0bbe01586f717810ad6263875b0097231427b401d8096283c00e404b8c2e0cfa00ec2b5003a0cfc01580230dee1e143c38703010a131c6e5875516ce00b4025812f19a2311215ac02b00460cfc042801d0dee0ad45078bc0856b311c5a78175036e00b424d848f146a2eda0dbc4bf17c904ee1a1802c803b0cfc042802b00461bdc0db801d00a612940ba85dd18f22d5445987250e6212e42178a0d17f6391200ec02b00460cfc04281b7003a39b409d84c311662d9c5068e471329007619f8d23056a00ac011833f036e021437b87871e62007439284b9027a39140b9869317f50ad60158023067e06dc37b8e471a4600ac3c38f310e4a391200ec02b00461bdc3c387250e723cc40db808516ce13dc63c812f026a25945ec890d003a007c177848716d106de04286f7097e108c27c8b7912ca259c4868b5916560bd41798bfd0f0e3cc4362801d056a04bc0db433f804600ac241833f0a35106e60e8966867f00ac011833f0dee106c56d451b84b60d945c1433f975a0cfc24180870a3517b63ae8da0867f120c0118087087600ac37b833f1db63c544b28967121a2d6459582d305e62ff43c287870d8a007402480af0e061a94605433f804600ac2f6848308761bdc3ad8e15114e34b425d84c1067e0f641e345ed8906008c043843b00561bdc2f68edb1e2a25944b3890d16b22cac16982f317fa1e143c38f31003a02bc0248703174117b624180230056094424f8493010e10ec37b83650cee206c3c38a0f140e32344898a130b6b034417943658dee272c1b288d6883700ac01185b50835012e042802b00461bdc5b384f7009622ec4b245b580561bdc3ad86591c2a0874582451b80561bdc4fb448397ee095a20dc6f70eb61e1470a8a0f01b6039c6238b4f15f631d21f1c6f718f5008e24182711912095420d844119be021c01586f70cb619d459389cb139230bc6678e030fce008c2f686a707c6398a241cc8904aa106c220808700561bdc2418b011dea24dc45588af167a2c4c4868a1303c60bd47068b1707be25ac2f6851b12de25d44368af91bf62b4a241cc890056095420d8441010e1bdc09e8173115e2c4c4868a131b5e078c17a82f31c1a319477d8b1712d617b42da441b80561bdc30a841b0eca120a4ddc199135613223b2c02b0ebe293c13844838836096c30a84830055106e015861504aa1d9420d825c8ecb095430a802b0ebe) (ReplayFast.packedGroup 6 0x87437980a704c5107e6438bb7031632ea10ec02b00ae00dc20f821d0056015c4a8898b0106265409d84b092a3131c4a8498b883e015c09e84c71182262c13149dd900e1fd24abc80702e5254627b895712ce1cd43948b2b12a21fd655b8ac50fe9262e02b8aa11316107c10e802b00ae007455c89dd116605cc0ba812f026a04ec0748bc90f0d277655c865d091e126c2638a5712d213e45ba83fd109e212c4ee86150f0d277639a8e2119c1262e02b8aa100f201b402b865d083e123c24d802b003a2ae44c587870dd22b145588aaf01ba2c740f2498b8056107c55c807900ae1974247849b043a007409d873517de07962638a5712d213e45ba83fd07f6213c3aa8ab7100e07940b8441f843a015c016802b083e262c4cac13d02e22d644b388ab161e2f845cb8c0f098e19943ad8cb305a213e4426884f0a5a0f442388f02931700742308752843b00ac02b821d09461ce44abc4c709ee259c5958ab90f0e2b144a8c9511b9636145b3495180f21fb440380dd16d924fe25c84f6843b00ac02b821d0106209e09e817311562c3c26386650eb612c45b3881110991a8e22b8ce706122a0414d86948d132d6c66245e982423cda2e5c46108070e4c6ea8af6843b007472840a78cb62cfc15a875b10362c1202bc0a700ae0962053c05704b6087401580a70b961bcc20145cb814e087401584e98cb21d6c63d8b8311da1ba436e89d1139627145a78c11161e37342e58a270d1a1c14383884709d216e2201c43f0805177e0388a4c89971e7c2198a9882c30584794835b1d7e38b2053c86500af015c053825c88e71a8c01141a58de6069220fc01d1e510a363c287871b2e1d5c3988ab680af00ac02b86f3051a08740d2cbc1141e311c5a78afb09ee13ec44884bb08662edc49c8a6b02e204cc40c4057843a029c02b825701063b5a02bc28d0056029c10e81a500ae03b4544817518f20fdc45688b31a52283404887350976095c2ef843107a738845db409187ee1e0c3c3834b069e1c3c23983d312ad015e0d2802b043a00741c98091088a1d6c22c805716aa31e42298421084a10c425d86e90dba01645db841d0e021a545408301060e0a540558c9902ba0b2c74d4057803a111422c802b01220e4c06c8dad089a0f345b88f45052a3a2c055805702ba107a197c3931d710b966238b4f15f62ac4709421985f21a220d2c0a70106095a0cdc98b0f05058679b8458814f00ac14680a705ca058412a80830de62a9c3ae8b511bfe1e1400f8219141e0cbc6468e5a82c300ac17280a704aa020c146821d003a058441381a482c3020c3178a9103362d7c4e389cb030e04dc0988b0b16562ac4265816085cb029c146802b04aa00bc10e862f1522271c54f8641139630bc59589d1188e2c2c041819b16be132c57d818b02662ac45bf8c87158a313a053c28d014e03b4172802b027e343c4558b5911662f844e58a0d0cee24fc51c40a785ca0a3410e80a7098a13dc5b38c7912d204dc09880e7163a220433a86551bc9029e17280a7051a087403c802b098a012c3ae84f70dd21b744b0896712d22cf45958b1d0f0619dc33a80230c5219543848d65190d0b962f4828d043a0b944a88083198a2d5463c88ad16b2109421884bb153e272c49c867d175125461728083051a087406d80e70cb22e0c59a89d102722d3c558845a888b115c02c87d085cb00ac146821d003a0244076823b151205d463c83f7115a22cc25d8a9f1a5228345ba8ab907a60f541a2821f017a238211dc0ed00da01e4222823b158a2ae4394898a847701e407687ed047618a45c08675138e27446948c47169e05c427d84f701720fdc25d82e5068911160768951088a1e1c4c5c955141d25463c28d7b0caa262a222c7290e6a03b43aa8e210d1a2adc4a88881047618a45c08675138e274454f8d29188e2d3c0b884fb09ee02dc05c83f7043e0d141ef8444847719dc4e389d1153e311c11d8224931703b45028a0f153e34a46238b4f02e213ec27b83f709762dd41e983d5068a08a405c8aac812300741c989750122026c4e9815b063e250c6d68af292eb0e4c230875313a629fc6e94161958a05824b5c9d31e6e179e1c98ec31b060d7a126c22908020932053c28d0056179c5dd80a68bcf18bc3798a91165a27444e58731169e2cac784866b0bcd029e015821d051a21a4053896a84630f5411840a781062a440cd89d1188e2d3c66280a709f525ae146801d08c23a947934955988e249c0b8479793a63cda146c28d049d177e5ac88b312ce28342e5878315721e1439a86dd0d190a36128824b0106362c0158797043a092c14686590eb62e0c47689d1169e1ca439a808309ee13ec6e685cb097610c43468bb70eaa1b744c5428d8c9a0074015812107260d7c2ef828c926f020c39c875b0f06283c6238b4f15f605d464188d11c25093612688248bcf179c34642e18cb20b823cbc79704a11b0621f8b1509f5189e40a86270d821f7a025c4c50eba012a00fc78508a6281c00f8acc918b1ba436e872511773b043464797843a00ac12586590eb631ec5c188ed0dd21b744e887250d1a2d3c2e5c4f709f612ec760421d843a096410e825b043a007401587970922127445d85cb10c922ee25083a91a8e054408c8a7f14fa3ca46d68d631d86023416283cd0d2a1b440e380648f2f08745d647659a8e)))) (q (q (ReplayFast.packedGroup 6 0x4844e98d3f094a22c4232803d160a1c944e389d1153e311c5a78225045205d40b88059016e09ca053c24b005619643ad862f094a22c42328b050e4a27445a7877300b33abc69a405789461ce40cd401d80b2029c00e8f0d00ad029e02c8057005600740c6875d0cba3aac6fb80a704c9007602c801d04e200ac02b8129155e272c59582bc814f00ac36e86e900b2095402b8b83138a2c3c4e58b2b13a232343ad865b01a62ae43fa8a451446029c0a181491562061c03e81db035a06bc11c8e58814f00ac069805904aa015c5c189cb16562ae45228a23147a1ba43fa898f0dba27145878c1113a21fdc646875b0cb608f479183210b7e152475688d9099a1f2c466401d80b2095402b802b0106029c1348053003a1bcc1f4401d80ae04f400e8059014e08f442e826904aa00ac0298cc511562c3c5f08b970c8e0e6c3ad866505a214b43ee8255096a35bc1228243079e1ec40fb882b1e061fec42844ff8d06087a094c23d00b2095400e839b0fba04a46b7423d80b208f427f82708a1f16fc190893089ff00ac02b823d00b2095455789cb165630444e38b0b153e196c06987390eb61df427f84ad0c5e2c3419c8dbd158a263c558852f1b3d13fe02c826488e70e3c348868f0ee108f6015805700b2034c12a80830e7212c2069c05904aa015c00e802b01a6046411e814d04ca1d7c23987b5155e196c4e889cb138a1fdc4498c11161e17042df852d097f066426a884d048a278c38881ad1a122902239c0d3005608f402b8059003a11cc138805904aa00ac37980d300ae199411e84d504ca1d7c0a68465143e271c4e889cb138a1cc439287f7182230bc5878bb9048623ac2ef818b0196144448544738cca135412a82650ebe0534138846513a2272c4e287f7112630445878245033237844758f23109a213c0d6852d0ffa1f2c6848a26847b034c08c8059003a0e9c7048d5c81a700ac02b80370056016412a805701a600b4041813d02da22bc5098b5913962abc42e823d1c1a1bcc4598a0d11562f843ad83f51e4614b43be870708e508f602c801d13d1034e02c801d074e12fc05380d300ae00ac02c801d027a0954041805302da22bc58988ab161e2f845cb875b0cca3c8c29684ff11b208f227fc665027a095443180ff096a35bc6588243109e0f3c0fb8f02847b1bcc029808302da22b445588af11662a7c5cb8b131426333c5068e5b0aa633e43be87251cd208f45db841d195214cc2988e5e89d71d3c3798053010605b445688ab115e2a7c5cb8b13199e396c73484eb047b13340fb823d03a6087a25fc01d00b209540418057074e00ac06980530956126425f813d02da22ac5cb8be1161e143c379875b09fd143e09e825510c61d6c3328f2301fe14b425a8cb11e06213a27fc8af1166333c506877d19f21c9440b87e70fbe10b427f44eb8e9e1bcc029808302da22bc5098ccf1c1a39a42168bb71c421e6c2878d56897f09d412a40d380b209a4053c05700b2166412a405980ae00ac053805901a612fc13386f309420ad225fc6f30cb619d44958d7b13a21cd45a78e211d05034e01580590de6029c02b801d07520464069814d09861d7c3c28a0f112613ac1f340d3814e007425f80d282af3ca4046815715c117361d48a7f1b5a0f345b88421087e028418344bf803a029c08c83a91b5a12fc02b8f2904ee101c6ea44bf814e12fc326802b00b21bcc02b82670cb62ecc534879910d620c225fc02b00b2029c02b84bf09461ce43138b1904d912fe01580590de6015c2e684bf12f62d2a25fc0a7097e007406945cd814e099c25fc05900ae00ac313802b00b212fc02b44cb898e1d6c427884d15a233e449e421d907a387a02cc0a700ae08740158059098e1d6c33284cb0c8e215413384a109ee2584274cb0f147d132e33284c702f613a425086a51709087602c873904390dd60a48ab0843b029c02b802b0eb62cfc5f3826681a704642e683a901a602347944059814e016402b84c3043a015c0a68119003a0ea4015835b1a8e0c2c1f3892d163a2abc2e6864710aa38e4626421d814e00ac02c875f00ae130c0a682a3003a0ea410e84f712c2259c59e8b2b07ce1e0c18589ec843b029c015875f00ae130c252849304ce196c5278b85118a23b202cc0a7023200741d484451b5a11341e6805916e23d1414a83a91b5a11346f1809706e9034e5708aed04f1029e3e7821d00ae029c0698a0f188e2d3c6f58e5301d2037426540d3814e1f3c015821d0de6015c3f587850f0e1c0c09e87571b2a1074729896716b21acc3f68172814f1f3c053802b043a1bcc02b849b091e034c50787eb0f0a1e1c381813b027a1d5c0b8841d16b22edc4b38e8081a7123c24d8c47169e3a045db8939146a034c3f64815900e05c23e7c0a7043a015c016802b0d871bcc09e8171116628345e046c188aa3a3a053c02b043a015c23b80a689972dfc0368a3488ef1bcc041843f131626245078a331c1a154c3c2878715321f9456585f90d861c9440b84cb102a107436087cf08ed262e21f8c47191a2d3c0b981e104723c3a053c0a70056087437982b500ad189e379865b0c4e35ec4958e530ea21d5c398841c8c4f1bcc4b2896712d2333c5958b1d0f0a1e1c33b86750e621c9431340a7894a029a25fc6f30cb612fc6bd892b084e1d443ab87311c8e1a32053c0570056) (q (ReplayFast.packedGroup 6 0x8c611e82310e7200ac3ad8be7003508f602b803504cd04a600e80350c02171405281288463015c00d82a3039a131c4a7896117c20e5c08c801d1a9204ea0e6c01d006a180475d40578056006c263801d006a18042e28057027a19943ad88c10c92037442a8685039a00ac5ac8eb514bd073652a896711120c4a06ec4a30e720c9202bc02b0036131c01a813d0cca1d6c02b864710aa00b40b884e91155015e015875b0036131c00e80350b8a015c4138067010203741688529141103764d18be1169e280c14f8a6480af006c015805700ce209a02bc035003a00ac00d84c70c0217141188561084214a427c8c1505a100d601a805701ba1364015801b04aa2abc4e28b0f13962cac60889d10fee3234132865b003a1d6c0e68cd105922ae43468ab712a625f450e821f00de01ec440814303ea3c8c11f81af0a75087e32d8e331b5e2fec26681f7181a09042fe87ca839b00d402b83a1003600740e640dd8056006c01a825500ae2abc4e58b2b13a232344e38b0b153e099432d862f01ba1ce42568339161a209410f8cd1047a2d247108881142e06ac0378c5903b5087e01a805704ca0e8400e85c904aa006c22e80a51d8a0c1c6b98a810a862d1c2af851f04f1073622e80a51d8a35cc09d40dd803a00d402b80dd04ca00ac00d8255155e272c59583a10592365c798841d0232272c60889d1191a2c7400e813b00ce023c7198daf015a2edc528847e827700742e4802b030604b40a98f2316d6370206ec45d0f79015e015805700362abc71888ef139603a406e8c11165609ac17082d115721cd47a440a78ffe0c6a02bc01b006a095402b808111dd015e01a845d014d00d600d803504ee00ac02b817b003504a644f8ad8806b006c02b865b00562ecc55789d113962d3c6088b2b006a39ec0948f1519a20b2424d848f176e38844e0841c8253045c00e85c9014a0e740c1812d02a62dac2af86430a52167c2b285ba806b015c5d98035087633c400d410d93962cac4e88b4f0056365c7988eb31c8900d61cb8117003a17240528ae10bd23a2c0a98279063a2dac14a80350075015e00d8cc100ae006c0868057003623bc04080671c6203641c985e91ba50436263865d01322abc678849b091e27442128bb71272311c40287b70a2234da053c393003a3b147944057803604f401584c70eb62cfc79e83f505a21c1c0e680991c62206c09d401b8036097412d801d003618042e2802b014e0944076863b04fa1ce43ad805718ed029e015801d003618042e280a7043e0434094864704fb21543964129894a3c544b38b5902510436086827c843321544e6410d872600742a2810d02b60c7c79b845904320e1a13ec02b0726007400d86010b8a15841188457089a116419786d10ee21c6c13e89d302ba0b14233427d803a006c7a84231803a17141c98ec513a6207a10fc01b04a1029e12b801b8036096400d8255005600bc053874d043e1ce43c188ed141e28343298c47163a1acc542851104f9087e00d8255005600bc127821f152227444e58c4702532cac094421f872a138400e8f4317e605865948544803705840ac801b014e1d3410f85310942196400e85c9005623b433a8c7b0e5227445a784fb00b21084052839d1d8a14ca10fc21f0035058600d83e9043d006e00d8159003a35fa05bc2ef0b6d006e01580a70e9a007432c80b71af62e0c170869913a22d3c6e6816113e227fc709845b0e9638fc345801b0dfd058605b8b8313a2311c5428e9f01b229ac00d8393003a3ca404a8160816f196401580a70e9a02dc12584a50c5e11945d589c70b6e12ec260874504622dd22dbc9d113962d3c5958eaf14c90bbe24f849313a2272c5a78b2b14ca0a7c2608bfa814f029c01582ef0243048401742ef814e0bbc1f485310942346c0ac801d0b923c5427b80a5073a12d471685339ae6060a298c3e91759144603a80e902e9111655e867687d32e0c4e88c47169e1acc5428ecd11a23a7a177c0a7043f087c12542bd8d6605c409c880a843f087c432802b09420bbc07682bd16b222cc4b38a0d1572016215ec75b0c1a05d469a87290335087e00e8607043e056456c421f8aae03b4015875b09420074359817102ea04e4405819b002a005c394821f138e2e0a10fca9f1a52087c1a2847911c108f66688d971c8904863ad873918ce1e0a053c02b014e09641278255005e2e0c4e889cb188e2cac090815d02b6003c094845d1e860a547a24121814e095401582591706272c59589d1188e13840178121049e04a63ad8081150a3624535817482430e4c7618e2d0f2d034e2db8674814f029c5c189d1188e32345a780d3024205740ac81291e51048606980a7170627445a78c8d188e00740908d7f025310ec0408f1503c6085c0ba4121888a3b0a069c0a7175a006c73f869280372e0c4e88b4f0876020400d8f14814f1964015875b016e029c0ae824b0c5e12944588465160a1c944e8896b169e016205bc01d049602dc5b78974816f00ac32c875b11da0a8c177802b0dbe1bac32c875b00461c1c38280b70c522e0c4e589c518222c3c2dc8847109a17e42608c5c816f00ac32c875b003a19cc05b89cb138a304458785bf108e213409c85f90982248205bc65900561d6c3398b0513961bac36f8c11165616e43c187070045029e01582a30cb21d6c00e80a701b2) (ReplayFast.packedGroup 6 0xb6015813d003638c433a802d13a2272c5a780a918222cac10c8d9713223674330875705b60a32054c02b027a006c6238b4f0d3e05cc0b8802d043225fc33a8e5713962cac0548d970db60b6e373868c815300ac00e8b0501521d5c022853a84333a0472381cd04310a3601586750d1a272c3988bc28433391c49f8bfa815300ac6088b2b0b760a3405a88a5015102ce01580b30183324c00d40b3805602cc10c80c0856700ac10cc057042733dc00d416b918e2edc1ed8336818302cc0b58659018105ae1c988a081830e4c00d843f170a12d475c40b38426010c05989d1018203ce2d4867481830acc021c01b00560aa437386db0ebe0864079865302d6010c50787830e0e008c60c8ab68087006c01582a90dce1b6c09f875f003a311c4498d0f02e638f405a880b00860db469587150e3e0302079c02b0ebe03cc4d18be1188e280c68780b502510b0e00d801d1d2612f44b08b3d16ee0dbc3848c3c816700ac3af8255003600745a78e93027e311c4498d0f016605ca159c13f00561d7c12a801b003a196447385bf1346311c4498b4f02e63a4c05942a9827e00ac3af8255003600744fb8c21141e311c4498b4f1a1e3a4c00980b3043202d4405804306da34ac38a80c11c223672059c013008a202c04580b311320db44818ba6842700745b78f371d86056c0ae8212853f1d7c26188a684fb324478a8e930cee12dc1ee848681bb00ac00d8c9301b908f625a86d28463007430889d4843300ac12a801b003a1d7c09f85bd13462f846238893169e280c68781731d2630843c180130db61b9c0e280230e120db4021808b057e240c44c41c580363a4c0158725038a1a345fd8e47039b10cc27d416b827e05ac05a8ea682d72f1c094c02b00361e1428b878281e71d7c09f85c081bb14a4015801d0cb21d6c07980dd014a2b840968101959e170206ec02b0eb6196429480dc81e700ac3ad86590a5200742e480dd8cea272c60882d10b8204b409f87728153004c080403589ca13da00dc035003618ea02fc0a515cd006e02f82550152006c332814d09aa00d4311802b0eba00740e68aba815302a402f82588153017c00d802b031a015c12e405f806a18ec02f80a90cca006c0a6802b098a00d4311875d167e05ec5c58f3d155e20e42e085bf160a037421289d10d7a1c1c34c8893169e1a3401181c51a1102a601a863b00be006c054883910c902a6015801d00be172400d80a510ca03741d4876515c1017e015801b006a063402f86490c8e08c412b405f803604fc01584c5006a188c3ae865910fa2c145c5867305d227444e580a9188e224c608807500d2343c1f385bf016626847074035806a04a4138816b0cca006c0a684d500561d7410c805f047a253c4b08b97167a2c3c2a6857309920fcc1f3837104c23b2c63480bd035e0acc5648f03143a25b446d800712a6200c0ff873101e508f602f821902d604a401a801b003a0294573852904ce00ac332814d09aa1d7470f8961172e2cf45f08b0f0ae60f9c1b885c31d9606b40d58a010d9237ba02fc16b043200ac00d8665029a13543ae805f129e25845cb8b3d161e15342b983e706e23b2c6348479017a06bc5648713143a23e418c405f806a046400e81290b9202945708ae700be157210cc129006a09b20b5c129006a096a094c01b00561d7400e8659025209540b584d5029a2abc0e6c9d1139627143fb8c11161e09146f08f231d9606b40d586c7124105ae01a8259025300ac00e80350b92006c3ae812902f6037479e8119139d04a601a801b005604a443280dd898a1d741708c7b170633d406e8d510e522744250848f0676185c44986bf06d504a600d801d006a17241518cf50876275471d40358036063401a816b025209720b5c16b0036063400e802b04ae073410c8231827e13143ae8af1094a25844b3804b16ce2db459e8b2b00ea01a406d83711b2e1e0c44086bf0d321a320e6c01b031a09440b5c01b006a04a632c813f00561d7402a8b8301b23472054c01b027e0634054824a806b006c015801d0b8a00d402bc13f0cb21d7412a8d8b05c231ec02a8b8300ea1a644e58c110b8205ac2df40358036131400e813f00560d842e286590eba01545c189c50586015c06c80348153006c262802b0eba366c4498b4f19420dc202bc02b003a0d842e286590eba14742cb87230d2900d632c8b83139616946088c38803700d400e805704d2006c11e805304aa18042e2802b0252191c4f7865104fa08c4040813d0eb62bac29481cd1bb202a42b041cd80ae095411e812904fa08c4040801b006a0074134802b0b8a191c4f780530ca2073213ec0350c8e015c431839505b613b46b787dc847b015c01a8270825300ac01a805704d2006c0948739197108c601a805710c60074300845d07362d146158a2c825300d431d805704aa04a4040802b006a0074134801b00a617144f786510462274c01e813d0eb62e6c59c89fd15d632e445586df0dd61c945cb8ab7187a263c0d7856b00061fa2118c01d006a171402b89ef0ca209a400d80530056073609e875b1aee2ce2094c057072a00d4431801d0c0211747a187f907de0c0202bc02b0036131c02b86650eb600d411881cd0252120c4b08b0f109a1fec32388551059073601a88550c8e00742e28119072e07343ea89d5189a13b45b582a91285))) (q (ReplayFast.packedGroup 6 0x7dc0d580071136022452140d580a6008c0538647003a171408c83970b4631345b580d506b503a611e80538146008c053864700561d6c00d808f003a171409e805301d20954273819b195e32e434f86db0dce1ca44558be107ea15942ce85a30a3e048c056831683370e6c011885d0c8e007418287b51e86274c446882d012a33fc69d40e98cca00ac3ad801b011e131c34f88ab16b222cc5878967141a213c27c87db0f09028e011825b014e00ac017801b011e00d421f80a309422a2427d807500d2259c5ac8b2b0d66166a051c0a70056006c01a875b0336139c05180e88337029c015802f003600d421f80d9033613ec4b38b2b1c1603a20cdc0d9003610fc015808f014e1d6c07486f50102229c4fe84c1027229ac71f40e98046191c00e85c50b4603a400d839314fe1eec69240ed8336308a053c023038a029c076823f04e209f60478665095a1ce4015875b0036131c21f8afd16361f0c3738b870c6a301a11fc0a7047b008c13640ed8426029e04781c5095a1ce4015875b003603b470c8cb9140a283c50180351a522c2c6238b0f03d62a14273834b1c521acc28881711d3e13841cd830b16fe04b448d8c871c02197c3e18701014e211a0e2c02b0eb6006c0478023038a0e5c13682130cca08f426384a5087e13d44b1896112ca2a7c5cb8b0f1626333c42687fd00261e343738e6880271ffc04782130cca39cc521808f042639cc08c801d00461714033801303062f6c0968d44847b008c13842138046096a0e2c1c5042508c63e08748838b071412a8665011e014c09e801b005632e434f87310e4a22b445588b3153e2e5c5f08a0d07ea19ac55b841d131e3ab426684d3176e12ac0c484fe842700d40f5802304b907ae047802b0eb6006c252843f09f6259c5ac8b2b150a365c3358cf9156e29ac74f41e791162a0c1c983070602027c1498f4a838b023c0abc053027a131c407413b98fe2e8c4ef4117825e39c205ac02b00361bd426381e6811f023c011826881530634132408f816a02a404780d9022e006c094c13d02e22d644b380c1898e3c3a047c0b50046099c047813d018103a600e80230b8a147462640c1815202d400d802b003a008c2e28665098e1d6c52f89671e1d023e0118267016a04f401580a90036007433284c70eb6023c78783470db61b9c4b0896717c22c3c5ac82d107ea21345428711187902d601182508153008c131408f80561e144fe8a0f1406311c5f081710b7e170400980b5008a2f6201ac257004700ac06080a90056006c00e80e90b92029432d813b029a1d7c0118255155e272c608808f0b81008e015875f029a008c32d84c302ae387c250896112ce00d45f08b2b061e04a42df415780561d7c0a680230cb600742e48117152504ee05480e90cb6055c00e80a5073a07140f58aaf13963044011813b022635cc00e80a5073a09e4162802b1d8a377427e847282770e74054801d014a04ea0f5c023003612840e441c58056006c55789cb165627445a7865b003a1724011811704ca060c0e48e81025a1fac24d848f176e388452f415781d202a432d80230056006c12a8bb3094219d44e889cb169e2cac72987eb1c421e1447686db0e521072086cc130b7d03a605480e90cb6055a074c0a9198202a432d8675015204f432d82550056008c00d801d13a2272c62387f718222cac359817102e61fac074880b008a010440285c1047e12e46ca8b9f03fd02a608680a90046006c12c8bad094219640e441578056008c00d867513a2272c6238b2b0a221acc54287eb1562365447682a11af504860278c3c821b02a40158023021a0fa402b410d8056008c06e80a881e70b14540854281bb0fa409040b3802a0af2054c023015200ac12a801b18f61b6c37382e117061ca44e8868d169e010a054cd6704a9010e4488f06805b12ec5fd40238056006c649802d02320364718802304aa00b408c82b30145008e016811901b238c4015802d0232274c01e80d900360074051875f027e343c10988ab16b222cc02182a9167a2f844b389cb141a1b6c3738e930f06071407980230b7e1c243298dc906d9028e4e9801d012a0b141c9815d19ce02761c984591d460e1a047c5290a4100ee21f8b84805b00b4060802a805b00b40158361072600b400e835f06b6352c6b18f2905260a5c1be8381063a15147628695079a1b442088064805b00ac00d8c93003600ec12a802d003a172406e80a50a4100ee047865b005a00ac00d803b155e10fc5c289cb1392130c5958ccf013a1bd4792810d05922a5c49587510d42008a04ec01d0b92055a01dc08f0056006c01d86f5087a0a7c016801d014617241cb818302a609e45b58e2513a900ee016801d0146023c32d85c901ba00ac00d83a915c204b401d84c30cea2e144e889cb0842224c59582aa807700742e480a307522b840a9827916d6027414a81eb0075023e0168259015200b4015801b01661bd4047875f1e4a1e143298a0f140e28345a78ccf163a09f454b408f803600ac01680a901661bd421f801d0b920e5c0ac823d0306309c18f808e816700742e480a515c2054428f82310b4102a6432802d8166196c09e802d192a02a2016c0b30cb60a340158aaf139630444e88c47005a0e9c09e8e31166a1a7c542801317b202d42df875f1e86222c5418a6c851b02cc32d80a984aa) (q (ReplayFast.packedGroup 6 0x26c1cf80d5116628345ac89cb12ce22b4694808301221284053409b812602ac04d80db01ce03a6125800709421cec078823b191e363463c88b3108a08b2073c00701261bcc137824a81b702ac12b40d78c0a215447240b5800e1cec0788e230de6283c65b8d6712a9026e003809b04be02ac04980f1016a095c2ed86591be2214c3048675060e27445b88c47169e0f343ac889108d22edc067c49b039902d605580930842101c23482570cb22e1433a84c113a2311c5a787590b66248a055c09301aa22cc50680ab16b2272c4b388ad1a52020c04884a1000e029e05382508123001c39d80f118f2024427d40ab800e033c04d809301aa2d644e58967015615dc05a843f10a637c426b85db0cfd033e0498421016b03545ac89cb01062a245c182508157001c3c98859014f19dc33a8ecd0c4a2e0204dc0ab000e024c251873901e2026c3a68783140a283c6948c47169e0d3c13f8923014d026e0038093126e128c39c80f1016a033c04d830904fe0d3c69489630226001c13f84a3025a366204dc0670136056c0b240cf800e024c25180f10842048c77284e308c2309c711812d195902d6003809309461ce4078830b0696249469488b312c6281406a8e2308c2375406780b516e22a0417c80db079a0a6407486a2816b02d400340cf800e1184053c0a7061102ae003809309461ce407880cf01ce2dc416280ab04fe0bdc1a789251a5222cc4cb896301aa043c2bb838505363b7c1e6820501ae15942c986370495043e08782991676044e5df8c26821f11640878c268157001c04980f10946033c07382c516e2044c2bb838507061a5c08c830900ce04741e683cf0156026c05680070aee1a5c251873901e22d546c68c7907ee22b425d8bb71a522afc48c88fd06960d3c18d828f0ace14342c840ab800e019c25180f1015612ec63c411d88d202ac04d820501ae186c24640ab800e019c251873901e202ac06a8ee518f2004445686cf07ee34a457c8763069d0466049800701e2128c2108ee508c2048c234873909f62d544b1896700f234a45858b5906960d3c35987ed11fe246c147831b0f3e0472089c007012603c425180cf01ce2dc43c9879502260f24091830900ce04640b2cc27096a31e208cc00700ce056c2ed81188247108477284068227001c04984a301e211647508c27025a176c42f81130612019c08cc09b14ba2d52089c42108c6092c2ad887e81cf039c0898577053a0a6c59d8e9882270e241c5845905322cea073c301060610840338b54819f001c04984a30e7203c4185834b124a34a44598963019e2dc41628a8101aa036c20383cd01ce0c2414d82990d2a03a6196800e81cf029c00340db86560ca434a89231dbd035600380831b19033e00380930e7203c4251830b069624944598d2912c6248c05ac307014f019c6c640a387260a4c14a802b08b22cec74d409380260e4c53f8dad079a0d7c015cb7108b20e4c14a8b3b1d860e1c18f8bbd00561dc2032c8cb07260194761835b06be0c7c4de88e880cb0e4c59d829508562ba4541837b060100ae00786d1038e0b2c17e806480370e4c53f801a8027001c1c980130bb60a92009c0130726216401540138026023e1c982a48113217c6f9406f800e142c5658b6117a1004e00385db0726004c42f802b9a861e4a009c02b1e6e00d41c987b900de15dc009879280df0a5c35a40139e6e11641c98789002500d6291800680573cdc00d8023872615dc14b8b5315d1006e22c8393002738b42f340078026008c1388007003600dc015401d8fc61f0c19b401b80460974009c0070056006c3af808f098a004c00e80350cca05347178961172e2cf45878e7303320fcc1f381a718d2332c389851519b2200a00ec02b000e006c00986f5098a10f404784a509e6259c595867b1a1a2592009c007098a00ac00d875f011e004c037801d094213cc4b08967167a2c3c5958093006a19940a684c918d2332c1308cee806b008c01a825a803b008c009864700de007401a80a5000e1314015801b0ebe023c2e2811915c2084c2d1812d04da19942b280cf09f20d1c0b2896312c200f45cb8b3d17c22c3c2b981991ce60f9c1b885c31d9631a466581ad15aa2b7c38985cf187a269c24e87a30111004e003802b0036131404784a5006a01bc2798965162625845878b3d172e258c54f875f0046096c13683b9029a09f457e8573034e0b547398c6919960dc41d487c50356328c56f87fd0b9e004c56a878d01130a2c44a406f806a008c00d843f04d900d6003802b003600d437a843d0bd900d600d8007031a008c01a80d900a726dc36b4035811e006c0158007027e131401a80230c8e06343af801d0b8a168c12b8565087e3c3c36b85ed12c2259c07380db0db61b9c59e8be116b22cac1b885bd0b7e2a143c185cf0be60b0a01ac007031a07ac01a40078046014c13880d5011e028c074866500561d6c00d84c7087e3c444b0896512ce2e5c587890d165639cc6658093000e02d43948ab7011201bc03d8ab08113006c01586f5011e39cc21b873f06ea275a003c02b0eb6028c2638665011e03547888961161e21343fd80530046029c323801d0b8a02941ce8007030635cc08982c516ca35c44174007811e028c33280e9098e035400d8f1112c22e5c7398965162610fc029801d025a09e456b82450022) (ReplayFast.packedGroup 6 0x12ae7308006895312a4003448d9b1a001a163c2c7000d121e3bd80068907264c003447f9b4a001a239cc03000d11964c0800688b7354c0034455925e001a21bcc41000d04960928006885728ac00344119992001a0b3c167000d101e2ec800687cf176c00343e198ae001a1dcc983000d0e864378006870b1db400343839866001a1c0cc55000d0dee63e800686eb266c003436d8afa001a1b0c589000d03be077800681e303c400343478b16001a1a1c581000d0cee2c38006865f18cc003432d8c62001a195c509000d0ca63128006864b15fc00343178af6001a189c583000d0396072800681c7038c00343058ad2001a06fc0df000d0bf6285800685df159c00340f781ee001a07ac0f5000d03ae075800685d3143400342db8a26001a07cc0f9000d0b363158006859718b400342c38e82001a15ec733000d0ace395800685571cbc00342a98e4e001a152c73b000d0a862c78006853f1644003429d8b2a001a14dc637000d0a662c98006851b2b74003428b94ee001a13ec527000d09be39e800683d71cdc0034119812609440f58859023213141304119800e024c128800b03d621641d580d904de04fc68786d70ed62db445688ab084e10cc5f18491157e2cf45878939176e0dbc48c830b06ae0a5464f81250ff602b442487ed06321f0408c870914e109be049825103d62164130c00700160eac3c9823f800e002c1d58577110e0c7c1be816706a10466003863302da22ac4578be1161e284c08c89ad1c7e1f1467988488233001c295865f023108f61498455061107ae04980d904a212940f5825683f7001c03c806d03f6129431b8d5309ea258c4b08965153e2afc5858b0f199e08d411e8be3058e1cac3c687ef106908f600386370ece1d8434688810ad2163c2a58e6884772c3c78b88a880bb001c31b8ca50e56398455b8bfb0ffe0174410421387563b0c6138455063e28520fdc007094a18dc041843f09ea258c4b28967153e2afc5098b590c8231940b68139026623546d241778f3a2b2c40e87e30ffa08c2093c0070c62204c2f187211091048e003816f115622bc5f08a13023315e42dd40e98a56197c57540db8f6231ca049c007003e0954049824f01de18b434486768127097400fc0070126036c0748113139634bc003809301d2046400f873b0936123c09381230495049e074801f0126044c4b3811909f212f4109824a803f024c06d80e90226272c33b8007023207ec27783d102ee024c06d80e90226259c4e58a2f024e18941258083084a0f1c2368471003d07f609f83e6803f044c4e5867514aa1d745c08655109218fc5128c870f961aec00f84d083f705dc04980e90226259c08c88d309f212f425b83c707b6092c0cdc08303c505de003809301b603a40898d4e824f1bcc45f851a8233024c06d80e90226272c33b8007012603a4089896709f613dc25b84bd0496020c2188ec102462edc39987270b16066a089c00716b22cac08c81270c421ccc6fd8ac50f0903a600380db01d218b4049811303f60b32089c00701b603a43168093022612940fe867713a2311c5a78e9302ed044e00380db01d218b4049811303fa001c316822b19d5044e0898d188427001c041848f09362e7457c8933115e22dc4618b13142607060f181e1039a36440e0804f0a9d07360f181e11b2217ec2a740e98126131400380e9039a036c049821301e208ec11e8425049508f64518b788477001c247849b173a2be449c88af16b222dc5898a1312ce272c27c8b75010619dc33a8625135a17cc2fb854f1b22076a109c007023a07f41158b8e83fb001c1d5885319f903a604984c501d1016e003848f09362e744998bb700b622ac48284d1167a2ad2074c1fd01d2092a0fec00701b6073404980f1023a19dc4e88c4711262d3c093891f09f23a4c484895b045610cc259846d03fa05a455a41fd800e03c406d8093023a21f20e6c093098a0732061c007096e12f4089898913a219dc33a8625023a03c4109823b0afe343c4568b5912ce27845cf87ed03fa04c4061423b800e01e403680f1022628cc4fa87ed1102278449c85e312c610cc2fa8d290fc608b61f0834e8427001c078817516aa22b42198d2912722edc4d688fd0be6154c2a786ed0a1a161433c41eb887e3b920e6c24b01b6024c04181c7800e31e427b80f112d20eac58e80310ced04761d5803081b7024c262800704a203bc06d8093023a12742488257038b001c0418b79084a3b040918bb70e661c9c0cdc6c5148a114a08ec00701de04720b2c0070f0230c4362411d800e2db408e8c7909ee04c409b87330e4e01e43f6896711021b1456288d68247048c4a341198232001a091c0071aea22cc50687870c42291208ec00709ee259c08ccb591656049c3c386211589044e0038b4f188e049c4f0410f800e03bc1a140db800e024c06d80f104a2128477540e98106317a06dc00701260eac12880ef1a1e22ac59e813f098a3b8a055cf01000d026e00385810b063292049c0930136095404180ab005e09746f3824e8157036c05580e790b6097405ac0b5000d036e003825d10c202d62ed8df08157001c39c8255010603c412e862b12e631544e389d113962afc6238c2f1e3a05b42868139000e31946d940a7984e0e3c195866e8137026c1cf80a7012602ac05a80e88157095c053c0070126))))) (q (q (q (ReplayFast.packedGroup 6 0xdc12744e780a609a2253c27b049d02ce0298269016611d6129824e8167014c134802f01662abc4e58c1107ea0c4c17040b384d238c401740218042078a029c05301de02cc23a82cb059e09542628b8c88eb014c059847501de10f436b447581660da60c6825c826303bc68788ab167a32fc0408441115e24341b4813f0ed618e44568abf153e0b8c0988ef11a2a08a437781891b8504c6040844101de343c457890d06d204fc3b588ab167a18e44568abf05c632fc2538ef11a2a1bbc6e140b380a603bc05982cb026210f423a86590ce616345c589d100ee01ac2608c471c7e3a440b84475887a0b2c67544738cba1f32098c05301660b2c07782cf04a902ce02980b30ba22164098843d08e6095c0408a891be511ce059813100a6131c648896716b21a7a098c85907e102ce02980ef0dea02cc21e8e0b0eb6283c4538453188e2d3c25d84c100ee01ac0b881611cb9043e21e86f5098e07a46488b79114e0af4154896700ee1d545ac8815156d02ce37a80ef04aa217401784410102139c2ae81750bba1d543a78395115e0af44a989491626243448288fb05ea09fc1ab835f063e049461a80110f32160c64e80c880a703bc059805305963aa2029c0b3021e03bc0c68052821f02cc087827b04ba0b2c0778ea88167043c2c982cb073e04c412f80ef0cb219cc4e38a9f0b2a116423a8229016611ca2cac22f0b2511ce2ca847288eb0e7c12f84a108e611d42bb447388b23b0c1bf8b3b052a1792059c67313a2311c23981c90165167e09e84c719662bbc0b685c115a2069c0208707187916562bb8597052e17922c9c5d106bb21646f84131821e0e7c42d825504f609741658677138e27444e589c51392311c6088b0f199e04c476487930d2e1d341ae83eb055611d611f8a7c87d70b2c54f864101de08a432c837d02da17042df806903ae37144ef8c8a86fb03bc1658a9f044a04e40998ab110ea2adc46e87c1181a11d477f435d90b60e7c12e86590f261d347648697059619dc4e48ccf138a2c3c4e38abf09c203bc282823f08422a0c032846905c6129c11887e3108e1e642a34131821e09ec12e82cb01de095433b89c7157e0a64182829d1392333c4e28b0f13a2311c54f81310cfa08a432082fb02da01a40eb835d10da277c4b7869d0a310bee165864101de089418281390b5e322c43a87c311ba39d460641d18cb20b2c0778677138e2afc14c830513a2311c4e2899f02e22a140e8835d0b563a22098c25510b60e7c12e84e10a0a1084541846904c204c42538dac8263196416580ef0cee271c55f8299060a27246678a9f13a204c403a80691a9a21d450c893911ba1f1410087a70fc6122c16bc69b0f5904c66468c4701de05b40f181e10272061c56f8ab1036a24e2090c46d03f9043e09082d701de0b2c0878255133e19dc03a806913a2272c6238b2b02e2149c09888811562166c16dc6db0dce2ada16bc121059603bc16b82db05f60df41c983eb019a028e10280a306050df607780ec85f7019c4cf42db9982048216bc12104aa09d4017412185b60484087c0ef021e04fc68782fb0db61b9c5ac82a9083a259c7498161176e124425b8b6c82c310cc24e84fa8243048416d80ef0b3e0e4c1f580cd040a028c0b08302840b0e4c5b882c515020df42cb869506ae1c6416b8295079a003c1028da887d70e4c25a859508b103361c98e2d07d6028c06643eb87260dfc1f582931c9215121f5ca8107260dfc2c982d7052629fc1f58357063e325a2cfc0ef05b603b625080ec8b3b019c30c8b6e81db0a942b3875b01d9165e1c985968b371e143c382bd0d89048616d869f116628344558b0f17c22e5c2638cb90eb632cc168866b057a0aa40d381208b2f0df444345959a020a4c181837987260de41ab459387262a041bf8a7317f10dfe5b88393079a36b41bbc393079a25c418e80c506ae0a5409242db85b6097217dc75f05f6343a17bc715063503360668d6c85b70b6c1528cb885b700dc1cd885d03ce141454182db1b59079e6b7829307360d5c1bc837f03cd0b6e1cd825501de04f417b84b51ade13f41e7829305b630940b642db8cca04f43ad88ad11562e5c5f08b0f13ae090c16883f5109e00040c381f705de269c118832f05b61e842f842f787361414541831d039f0d5c14a82f71aaa04920b3c1cf02cd001e1bb80068b23233c00340e181c2001a2c7c6cf000d16366478006846b08d4003422b8456001a2c5cbcf000d16266ba80068b0f2f1400345859c0a001a16fc2df000d160e52480068b0320cc003457f9a82001a2becf1d000d15ee66b80068af32c1c003456b9e16001a2b4cecf000d159e6ef80068acb392c003455d996e001a2adcdab000d152e6bc80068a8331ac0034335866a001a299c541000d06560ca80068a63318400345278c42001a291c58d000d14864a080068a3f20a4003451d8f22001a171c2e3000d146e36580068017002c0034517951a001a28aceef000d144e3a180068917122c00343bb8776001a288cd33000d14364a280068413082400343418682001a285c9af000d0e361c680068327064c00345099cee001a27fc9b5000d13b676c800689d3334c0034497892e001a272c973000d138e592800689bf318c00344d989be001a198c331000d13264c2800689873c6c00344b3912e001a0a2c145000d) (q (ReplayFast.packedGroup 6 0x199409e82d702ba10fc27a896312c2259c5858b9717c22c3c5ac8cb315a206ac0d781ad0556019c2a2816d015a03ac04d88811daa16ea155c18d027a19942e882ab073234842b042d7827a1994263843d18a2303c43b896101be03ac040806b172e2c3c43a8cb3048623742024191813a116402e40fd8006127c2498019007e063407e819102b90aae2e886811be506ee09e8665098e2e5c5f08cb3048616ec0d68305166d064621f813d098e3c3c43b896112ce01a45cb8b59196605c40d68581127105761cc85d10c062dbc2b18af71ab2003413e40fd887a06ec43b409d8756339c79b82c5023501761d58af71ab60b14673809c807f094400cc003003200fc2c3848c8033000c43382cd05560e6427289c713a2272c4e28b0b169e2c3c00c84a502ba017425d84c119e603f40c88e2709fd06460998003059a13944e38b0b070603bc54f8225045227145878b3303220df207ec0ef0006373c272405d859a12941c1865910ce2b4427a858f084e017467987c31819006600c80fd02bb000c43382ab0cb213944e28b0f098e2b444e58c1113a22d3c3fb8c47138e2c2c1cc82cd070613d42138cf309922bbc189859e81fb000c43382ab0cb2139400c84c7027a27443fb820319660e64249849f02ba037c07580fc82bb000c27289c5161e272c60889d1188e271c55f816d00820baa00cc00305560b5c27289d1169e05741a18019069204e42c08e128693000c21f886705560b5c27289c9199e272c608865907321e4c3a685770d2e0bda1a1c86707320b3467484b50f2615dc14b85e5058a2bda17bc5bf0b820bbc6e28e688033000c155801882bb2dbc0ae42eb99e619641668c0d109a17043e188110af505761cc8af7058a057400686c10aee3b0a00cc49f092613944e28b0f13a22d3c62389c7157e272c32c82cd112205c40ba8bb7026604e448c831516fe13fc00c829d054209bc40885af0462211a16bc4e513a22d3c623843d1922125c27d88910976127c16b8bb68557000c166822b0c9d00fe5ac803e8243136424f83e481670a44175405387561e52004c00904f900fe4e584e4800702cc01f800300a606342628251024204fc3b58659055610f4648845f0dae25841a189a88557047415d8dd08243014c01f818d04a202cc07884c5027e343c36b8b6d16b2109c6d189cb0085034e1948676807f00fc06980b3024210f415542d789b204cc5ea412180a604840018399007e034c0598af71d8a1084155cd1b09f104860698659024200fc059805317220826787824a824303c471880d2807f000c01f80531bea034c0598659170627441048b4f0241082602980b301a612d417b803f000637d425d84c11706272466789cb182227444898c470cb213bc1e383dd07b20f3c04e8497041201ac16b80df0b020aaa16bc4970cb205c40998ab1055722044bf87e30fce1f0c3e088410dde14ec55b82ef0b71082624b817502e60bd417580df02721b8c746419d8102078a04ec3990a8a2bdc162815d1c5a0274011412189f60724210843d142900fe0698d1b01a600540594017873e1e4a00ac0cf01e212ec2608bb717f624e448c8043138e27446948c47091a05c4359803f1562005400c8017024213bc493834505560c6a090c0431392333c4e28b0f138e033c27d8abf1482196406e83290be20b8c29187a10462200c2d7884681bb286c2f187c30fca0b5c3f140d38006164c0298263010202cc12880d30ade3c3a069c0530166131c12840038b2a034c02980030166131474984f9192213dc21980dd141e311c449819d02420f1a0cec0f11a1d03763ae85270cd61e0c3c282bd054a1f6c34683c7110611b4238884914b2224c1b7836b026e0afa051c0d31e1d00761c980a31d85000e059805306921654001824b087e034c4488f0f09f612ec00e40d392ce25a45958b1d008615c200ec3c707b60f7400e8571140e28346678b1d0fc6210c33a401d9192010c4e889c9191a333c00e40b98f0e1e0c36d86e701171d4434640438cea19dc1948b808007000c4b38b2b054a1e0c078859516b205c44b48b1d01a5000e15280f10166010c78781e909f213dc2138433091e2edc44e80b9141e311c0b88175007e000c04540b9891e0f4a021c0f1016603742d5817102ea00fc15288910976010c5028a0f1a522afc493849b176e24e444e89290006022c55880b9017614541044003800606722d5c8b3141a010e44884bb154a010c24d8bfa81bb0d2406e85948b5319dc5608298869304f417b85ab01e203ac06f85a90b2a02cc02985b302e617144b48b1d0b860d240f445c585ee014c2d580f101d6037c2d480b31922170e40585b7807a2bda2d9cdd70b290d261a3867685ef131c059428b8ad626b20cec019002e0a9448c819d140a34a455f834905ee0a7a0cec2a50fd60a2c3c186db083a1c34387819d053d16ae71885948b53165405985a5887e33c2087c6f5087a131c0878c9103d2229c0758967057a0aa43aa8b59156e16044038f3487a70a943f5849b07a61e0a2cac0530b2a094402980eb01be02cc13185a3898e3c3c4b38b59165615c46a689568ae319ac2b8459580a6165412845a189ce1e0a2cac0530166098c2c1c4c7087e3c3c5bc896700ea2d6459581710cd6201c2b8c4e70f0e1e0c373857089cf0af41548ab68167014c05984e708ea) (ReplayFast.packedGroup 6 0x86211ac1eb0eb61e0c5078221988e2d3c0298171092e04cc5bf8ab10a7d08660358251027a05c44598a0d0eb6145a109c4a3069d017616681eb000619dc02e85a9138e272c55f8b2b053a1e0c34e870d0d72140a0adc2cd0cee16a44e88c47169e05c40ba8e1301763532090c26901fb0b344cf40a780d601d60ae826880d7029c03a84a51db6303c12b84a5181e0a6c11084e50cb212ec2608745138e27442c6858f153e311c03b806b12720894698817080eb029c001807504aa21840408175115a22ac5ac8b3d139603f409f8d29014e095404080750006218414d80410ed621f431c85d1174a0eb425684a907ad03f61d18ba509ca1742053c00300ea03f412a846116de12940908739075604ac1838c0f1dd62a04053412180060a6c03a80fd04aa12945b78461181e3bac1cf812b060e09fc54080a71d4a142c2e885071b25029e1cf8a15052e0a4c0ad80a681fb0484252800300ea3bac1cf80fd03d3174473740fd894a088427286590982271c4e88745153e311c07e41df8ba20222090c00300ea0a6c43083b3174a17447548416814f15dc34a8459014d01d60f5829b0006077c0f48255094a07d43c187870eaa1d3c03a805912c62a7c585824c80eb01d4281829d0d3604820fac4a503d60a6c5028a0f153e2afc5858b4f046a089414c882310fe2bc420080bf08fa0fdc59941e983be07ac0e588b104b9077e0f58cb883a3311c48a40758d3a140a034c3ef0ff1006e54087d2801b160c06f80eb0b45000e00d8003001a07ac0e8813d09621d6c332807500d2145c5078a03140e311c5f08b0f199e01140b882d107ea037c177888105b625fc2b687e10f8214d43ff8ca709a6213a0e8c003001a07443ad8517141a2c74272825c83a3006c006800303971d6c28b8a0f02d7311c5a78131808a384a05cc80d0fc5011654285811d3d006e0b5800d04aa006c001813d026202e40b8817301be03ac40580451e45067e09c89f882d7095c006800302bb07ac17040b983d6268c5f08b4f140602e2098c1eb16b222cc4b38a0d0173086405c412198de209204ac0df01d603c4077829111f623fc43681c3009a067c0ef405d83d6006200dc00d000607ac37a8787141e244c00d82550882020417a827f00ba0364078809519b9041e28f82b70771025602e80f101d6003400181eb0dea1e1c507891300360954220808105ea281c66782b10b0223fc2808da70521017600d8003001a07ac37a82550102177200dc003001a07ac37a8787141e2d3c4898c4700ba006c0f586f50f0e283c5a78c47027a07a40908c5080bb10f40408a851e2a3c3c0ba82f30b02124c24f83ff1271006e001800d0036095a029c06b1109006e0f586f500330b34596400d801a00641d9801b0006014c39c80f1003200340208255059a13942d489c713a2272c4e289c905de2c2c6238c11161e333c04a84ad066601741f54095801a0196020824e80bb0c1417787670b5e2adc6a6816c80a70034020825d001a006402082550006139432c89c713a22a7c623805300ca036402e8095085a03f6166858d1d3e075c7a68228812b0034020801900a6017403280d9000613944e48ccf138a2c3c4e58c1113a2311c4e38659001a095400c80410b1a2a140b880750266220404a826f056612ac3b387c107d6205c3f14095801a095400184e513a2311c5428171026619642c6807516fe237c4e28b0f138e2a7c1668019008216a40e88bcd05f5017627080650236025402e4053800613944e48ccf138a2c3c4e58c1113a232344e38b0b0cb20b3400682550032010416f876b027e0b5417b879b07061f8c3e187c50b0a05aa020c18d099d006600c800d04aa000c020880907e2000c0c68251053604c2020c0f104aa0b341674019801a0eb400c801b90120fb200cc00d04aa02042208003059a139432c8107138e27444e48abf188e3234667819d003203bc600818702da04cc09c888112ee146407e829c803311d4006c003001a128c07880190ba2006c020839f181e014c210843f018f2dbc01989e480a7000c39c84a301e213ec4b18d29157e0d3c13f859d060603cc2af850704a20a6c14e4041894603c4775401b801a000c251801901e23b6c30185d1003500fe2dd88450b79006e21e80030e72128c07884fb16aa258c4b38b4f00ce01dc0358d29157e2d642b08563069e0d2c35981710a52141c14282dd05ce2ac419a829f065a0bbc2d78ab7175e1b32006c003007e129414d80ef003217440ae83ab001a131c332813d003610fc6ed84f48037131c0778eeb16de279400d84f5084200ce0798306803703bc332813d098e238c0fa896312c2259c54f8b9716b208a4659816d008209ca006c03f01de000c2528eeb0032057414d800d087e00cc27a896312c2259c54f8abf16162c3c5ac82290c820e0c0c5801b00ce15140b680ad027222044bb851905420a742d68ad1095500ce00683ab096a006c04f8545012a2cec18f8667070e309c5b88359018e072a00dc5d11be6014c34085d10ac20eac5518d8101e60c0a006c3ab16de003411e8458801b17443018b6f0ac6003400d8213018a00cc092400d8ba227941d585770ede00342a1415d8006129414d80ef087a3b6c628837b12c625944b3807700d6333c5ac81710266147444080fd9a0612aa01fc0fd0032000c01f818d098e))) (q (ReplayFast.packedGroup 6 0x1bcc04180ef0536119417483810e9e1d547108ab7176e201c24c84ea80bb000c0f586f3010603bc14d8465027601743be874f0eaa02aa04ac1eb00061bcc00c40518006020c03781eb0de62bd45078a07188e32344898a13199e38344ef87690a02000c041855305e60bd402880950a8205ba045c0ef03d607d43c34081898e19a202ec29b01de28145038a9f199e291c4ef87690fce1f943cf87c51275014e55f8eff060a0a82020c2290d560a72015c4491b5a146c08f80c502bd000e001805d00a6214c020802b01de01dc0c68099049e20e4125407781e20e645ca83a10aee1ac461a40538056010407880df01b201dc3ae8099010209541de84c506b60c2c0458a0f046a160402981370c7d022e02080f1005601dc04c808101b209541de835b0616131444981fc81031d7407580810116311c0b9813709a2160411a8a0d163a19dc33a83291169026602080ef089d01de02080ef00ee092c05b82550056017402080cd084610bc07780f101d6037c034808b013205a43fb83c708de080a066c25519e202de02080ef04c501de015805d008203bc07880eb01be020403b8069013f00bc21d808b191a2d3c0ce8dcd129e3c541ed84bb078d022e4e88a0f016e19dc33a82c90b161d3c1948bd680d319745578b35139604d44038b2b11020b242c5808b046900ae02080ef00d200ac04f84a70ed6131432c813f0575027e0158069008203bc02e818d0342092c262875d01d6037c04f8431084a02dc6238893169e162427b8bb708da11c41b7836b026e173c35f86c90f0a068c42440b793a2283c33b83470f05027e27c8b8f12ce0d1c7ab402b80060104078805d01b20e4c53e802b10a615dc5ca402b816e0104078839301b2027c53f83a11b5a00ac1e640b7808203c41c9800308c22dbc50a8d61060d027e001805d008203c41c9806501b501a602e804101de01a4227859280d30104077844f00d201de02080ef04d201941284069808203c41c980030c02017442a846116de28545a283070daa1a1a032c75b00ca268c50783f506261e0a032c4c7188e1fdc5a78b9b1966075427c405d808203bc078805d00ca063412882cd0456193c127406580ba010407780f1000601940ef806909ca27446238b4f0262092c27289d1169e311c32c82cd027a39e426c85810a7d01a602e804101e20e6400180d900d211845b78a15060e2a0419340698006017402080f103be13944e88b4f188e03bc098806480bb07ac02e875d0f06283458e818d008203bc272825080bb017403b806909ca1d6c05b406980ba01dc434804101e2000c1c981cb0c0e1184034812a80ef017402080ef0396098a03ac0f101de2bda02ec04101de01d202cc49d0922015e5fd8bb70d1a38840664041813e155c020405380ee042a020c0590082027c02e8057000605d40b880810cb2014c687813d0322067c4b48b1d0ce60b2c125419f9d623b1c6d1419190a6058e0d98b948083027c2ab805904aa020402b80411dd1027e02c805d00ae000c429809f16b2259c0b1819104ae063478281de8323016402b81630006020421d8f1510ee1b5c12884a103bd058e020825c813f05c40ba813d0102095a02cc05916b2272c5c1809e81db010c76640a789ae21ca04fc05d00ae000c42985d10b260634128825d098a04fc4608a5a80b3017402b800310a60164303846109ae343c43940599a1e017402b817500ce027c0b8812d00b2000c1cf825f1c62011432c8e8b0cea03b44e88b4f1d99027e687859280b3000c1d98d0f00b101ae0b184db0fb901664298ba508ba104c0358b730ab20c1a02bc0590aae1d6c02c805700a6319c11a405780b2155c02c809f0006015c0538d0f02e205d4096806704320fa412540ed88b20e4c761820508cd027e001805900ae029c165865901da19cc2c689d100ce311c6878171072604b400e81cf033d01660538251013e015c3ad819100a62d644598967141a162c16487830f0a0aa402c8d35083a124424e8ced14dd014e0b8849700a63a420c8c235141e2d3c7588191044108d616485a0844313e427d84c11c7d03361548782813f029c128800300ba015c0538221115622cc59e8a0d0eb603b43c18785057a0aa428186b70d7e027c262813f06e1027e001860110aa0e4c0e787f909ae1ec434a8459177a08d4066809f040a2cec1c3423587260c2414a8b3b0039073e1c98457089a116418e81cf1b59088602b8003014e05c40ba812d00ce04fc07682198726007422b819f94e61f4200ec4590039015e053805d005e015c0cf41a1849e000c017875d10ae14cc1d380ff1afa136a0cfc0a704b9056e21d8cf0814f056c05380030342017412a8aaf13a2311c5318dbb01b71f7406d8d6e814f056c0534191884638fa0adc13d0eb605c445588b3172e2f845068cb305a20fd43c28783009e17ec35e82ef057a30f2053c269000601740d0860100d609540408175116628344578b1311562f841fa8567060a13742108f47089101ae22e86ae80bb056c02e806b00ca029c272822113a1056e10c84e513a2311c687821909ca2744623805d00d608d40ad873902ea019c0c8415b843213944e88c47138e2afc035805d094e0b3414e8299060a05c40ba815b033d08d622a821980ba01ac128827b014f0174035800304a2063460784a303bd0176053823500ba) (q (ReplayFast.packedGroup 6 0xc00880c9002603c400a80850df205d421e86d9115e2de466788430fc9005606480e7002601bc00180930016004432c867513a22d3c00a820881cf032400980f100220b3427287390946267c4aa89d080270044064800300de00341cc80e701b2004c04286f9087a0e8413f82f51222223c58e8b99067619da057c43d00061be40428011059a13945c689d1015e0cfc5a78a8f18a1039e00880c90006039c04286f91a0e10f40ba899f16f222bc16682cb08d60cfc07ec90d078e0f6417a40e78022039c32c867513a2311c0ba806f001a03241cc825f08b2000c049806701fa2bdc1cc823f06fe0d441c440fd801a01bc162800301260e6403380830d820d4422c89a481cf004408580c9801a004406480ef08e90326006806f09c20e8c0088003019211d442d85050842039c00186f900220b2c12a80830cee27444e589c9191a30bc6678e5b180206544ef8a110fcd032612a80030022026e04180fc811717ec60d40118022026c045843d0006021454480c88023026c008800301160214262843d00de09440778b7880230044064c06f04a10046006809b011610f4001808501de05d45ac8967165e341c001808501de05d45ac8967112232440068c53087a1be4457890d05ea09fc509839906be0d5c18f8125002230d42d8879915ca241c17e85370191026e037800d00060464045c25d00df0634006806f04aa026c21e80030df2021404580f107322e6c457890d05ea09fc1d0409b80de0954263800d011603c406c80ef018a04a427b806f04aa022c06f80eb01de04f43328127098e258c4b08b0b172e2f845878cb30486026c5bf8e9511be2c2204dc665027a000c29781b9013616ea093c4c70786109c27a8961172e049a094c00d00de022c07780f101b20954062812b084e04a2095c06f04aa003404580f101b203bc062849f092603ac06f8bb70b6e2dfa094c665027a01bc12a84c7011603bc07580df0f8a04a447988f7199e295c05c412984aa124c33284c7024f090c5be81f8823f03c41cc8577052e0e8208bc2e90521022e09e8ee100de022c13140b98172212a087c0ad1429022e045806f045e0952085c003001a219c05a408b80de0954776800d011604f4037825510b2131c460800d00de09541cf825f0216112c1cf8793142a08fc1ac410b801a0e7c1e6831d1b5a0d5c11f8c9f090a0dda045c06f04aa131c001829b094a116c09e866511c607dc08580e1084e022c0b688ad11562afc5878ad10031042e252800303f6312a045c255084e131c14d84a5000601b403c8e411d6d01be006808b01b203c4077810b04a601bc0ad80c480df003403782528217003404580f1073203bc06c810b10b2192c418882d0742187c6b4410b811601bc0778268818b0e6412f8e8680df131c21f80eb01be000c041806f018a2c4c50981e303c204f46328665041606ac1218581110223d455b8c1109d21c543b08aee818b131c4b28f0e8117022c22080030df2020c06281751a2622bc589890d142636bc0f181e105ea2e6432281ab07be0b046c888b91209031604584410006020c09e816d115622bc5cb8b13000639940418e5b027a199406284cd13ad022e045800d0b4a094a045c08b025209a2045c08b087e000c04184c7027a19940b688ab115e2e5c5898cb3022e36da045c003010604f40b688ab172e199460b808a819b07dc121408b8006020c09e816d115e2c4c4558b970cca236472d8a1316b224e4062808b096a32c408b81ab035e26b41468c6d0a41022e006808b10b20e7c0018083027a05b44558b97115e2c4c50580c5800604f4041866511b2396c49c8c01121d02ee25c849309e9022e0018083011609a421f806f098e04f4332816d115a22ac4578b59157e2e5c5878b1312ce090c5688c7f11b213d42378e47093e1a3400c8761024d026630e8df081170a6c0018083027a05b445688af153e2afc5898a13148e137c72d8c651b6200665db8bfb083a12ac1778298801b022c077801904a2003404580030de6026457a8b2d140e0cec5098b9880330064087800c8133000c006808b068e0d8433b8b891731003600c808b01b2000c00f818d011603640018019003e003407780990175003600680188177022c07780d90006006400f800d04c5006612a8019018a02ec06685090a79033604580ef01760942062c01901160364001818d0125006600c802f0177000c12a8083011603bc3798269155e272c5958c2f1c060d843c340b78f8a0cf2045c08b00061bcc05d408b811602dc45180028117000c04586f317820694507849d0922311c5a781711122060204cccf10fb2026205dc75b08a502de361800281331084201408b8132022c12740998116000c12a808304ba0256165899e8117000c12a808302ea22bc5098e0d0de622ac5f085dd062e0fd202ec255000635bc27e829314fe0de40b382fe80a30a4c1bc83008033000c379801904aa0254028808b04a1014600186f303d61e1c5078b4f188e131c0408e8109ee03842498bb71272014406f80eb0fda37a479f4051800605c40978818803301440018019012603640f5878a80a31104028401980ba000c23b81eb0de60064134405d8006020c0f586f301de0a6c23282e900ba02643be8a05141e2a7c55f8c47148e0a6471b816d081602ec558409980ba10b4070800303d6) (ReplayFast.packedGroup 6 0xd4230805d07ce06346f9885309ca2744623806900ce05b406c808e80d30eac184829719b50176009800d10be00d42308605168a1efc554813d0022131c0c68665142a0c7c053806901b20fbc02e4069801a217c1d5879307561d342bb884f052e29640e88308806b04f40018083006a196c33a8069198500d6006801310be0eac0c68035023e1e4a01ac18d0006004c00683ab00da2e542bb8597052e371c01a830280db04f4001808302da22ac009800d0756009c6798011098e199409e8b97048a2c3c5f0800d000621342e0884f0ffe01ae2968f0280d303bc07580d9002600440c68aaf018a27445a78069100e384a034c01100062abc4e28b0f13a21fdc646865d098e03ac06f8083001a080c07d820b10f203840cd404390a62e52018c599000500ae2488ec08027000c009802b01be03ac018808500d100c601580ef031a00342e580310057004c0018cc7010a004c021818d000601e401b802b027a1d6c2b4402b80062aec4e389d11396104455f8c47165614c44ee81708027004c00d80eb01de098c00186f70022131c4a7843b12ce02045ac8b2b057a0aa44ee8c28803732ac0014013802603bc0188262802700ac131802b0022131c006801302ea372c5bc88ab07a212445cb8b7507f632ca009c00d0056004c0c6806708c2181442a839301ae3a2c1838b450796006a01bc00d08c2043c01b406580060af437485dc802706340098031001a11841c98dd500e901761c98ae8806f0e4c00180670fda0c241838ac5052e2a0453c403180ca0042009c01304c600ae008800d132a000a009c157002300ac127802b04aa004c00880f10006002c16582cf012500ae12a80130022000c041865d1a0a1232009c25d001a00ac0098857002203c4001825501060634134813d0cca05b44558b970062305c0c9403188ba026433f86ae80570974001801104aa020c24688b3141a0a9457a8037002600341cd80da802b1bdc2ae401380260044078800304aa020c0904013801a004c43080130536004425682550e7203c40018083002a05d43ba88ad115e311c54f8d29157e24341a0822509520d2c14c80bf08f21c540c98b33040223741aa88750dca10a200ac0130022002c0018093031a00c2009c29b002212b412a873901e2000c041800d091a22b44598a9f161628344e140118026093c00a82cb01de095402e82cf075a00ac0068857002601ac008405d8056004c00a8003005e19dc08989ca805700ac12780138026005412982550006020c0068037072a017406c80df01d601a422e87dd14fa1f446b7405d802a0954021c0030d122aba009c043002a094c00182cd03d619dc4e58b2b00ba03ac00988070b221e0c3a787f4802703ac06f806d01c21974129800304aa020c2a582cd0cee2714587800d01f62d8c43c84cd0025017603680e1059a095400182530cee27446468c47138e2afc0f58083053a05b402e82e9065637a46af81da80db09540018083059a19dc4e88c8d03c206bc0d5819b138a2c3c006865d00ba037c075858116fe01b4769887880db063c643405d84aa06bc0d582cd0006094c33b89d1188e271c55f81eb01060a740b682e9065626ca021c25504ea0052015c0ef002a095404d8002802b005412e402185520af437b8020802b063400a800d10c6000c12a8083072a09a4077802b084210d409e866502da22b445588af172e284c28284b51962090c4eb81ab035e074c1f08aff10e100c60018255010603bc09e816d115a2afc54f8b59053600c4195818b0a420a7440b82288057003413480ef10c60e5400a800304aa020c09e816d115622bc5cb8b13180219940158505096a35bc6588243079e06b40d7895880570e5400684fd005500c600180ef04aa020c09e816d115a2afc14d84df06ea1d34228401586d20034431801104d1004e57c894d0885004600683a700ba03fa006c08b012a10f40458011006203c400a801302ea2d644e589671d26003403681c70086368a036c095011601b4009801100de003400184ef018502560088003006203c400a8013011605d45ac89cb01a619d44b380cf1d2613944578ccf14262d542478da317f626b450d85f30bea039c2a9408b80060054009803101e205d44578a13121a01bc12a80950df211045cc824718120e34158832b01150256001803100de024c005824e8063005400980030062025437c843d015e032419d8b991312311c4898b4f02e60bcc1b18c90819300c404a843d00061be40098011002a19dc5af8b8d13a20d8c58840af80620254057843d00061be40368013002a05d45bc8d07115e12dc25e80fc812b004c008801500de00340018093023a03644cf406d8022005402dc0ef012900c60098011001a09541d6803100b6110400186f9002a004433b899f13a20e844898c8080b701bc001809301b200340098011075a00c44cf801580260044037800d0006020c042825501260054005811916b2259c02d80c309ed016e001808304aa0324213801500f201b4042801309de016a064c0c9002a004c001808304aa004408c88af16b2333c4b389cb019e3a4c27d867501a6123c6d18bfb135a286c085411980de000c042809301b2343c009410b8bea1f94073cc430fc5032600a80110006020c12a8bdd002500560378003010a024c06c80130022003408e8ea88027)))) (q (q (ReplayFast.packedGroup 6 0x1e543a6878d17720d840c580ca808b0a6c1c188250992321465e81ad1b5e17fc03d8f48806f00dc01fc00304d900de00581eb098e1d6c41e8f0e8017000c0058258803f321426481b51151002e0058012802b140c35d8eca8027000c138401180060992006c42d13b1002e129865d0eb6144a001c015001a004c00880030016011400f4015802600fc125400d806e003400a895d0005003600a800307ce00dc006805500b6214c6f9405b802a19640088003010a0b342728c0513a204e40998c47169e05d424b858116fe14fa02ac00307c60052022c01500060b2c04280ef133d00de00880370006004c00f80d900aa005201bc00d007e118400880030026007c00a8037142a0f9c32c810900d2019c2c64037801a00fc23080110006004c00f80370ea6046a01bc0150cb200fc165858d006e307a01fc0150022016c0228839007d016e00a83e900210116022800d007e017402d885300ed016e022803f00ba005402d8013013d017620c8014807f005400180830aae00fa02dc0150006020c02d4045802a0044272816b13a100fe009801100063a7400f403187923352010c7390425006e070884d109e1ffc1fe8b74802b004c12b8013002a094200cc4a31e29005600880150942000c06a8b5912ce004c0058f15003d00560108015003204fc6148b5912ce0044262894e8033004c12b801b0732003442f8031003600fc00c800d10be005402280eb01be004421d8003010a00341728f15004e2d5c525896512ce04e4486858111022dfc47f88bd00ba019401a82d305220e1438b40358dca1bc401a8e270d19011600c80111db6005201fc0190022005421d8003010a0dea00cc01b0732003442f8019006334440184019802a006407580df0022000c17289a3008a2d644b38e13129e160409c852f007e0db42ea40458006004417289890926127c21d8085150a04c4022888112ca259c48d8b13121a0c542da80358dca1bc42744019806a00540088003010a05d45ac8967115e284c48688ad157e124c24f843b1c26070c6e68e47176e23f402e806509be0064372852d05a6045c2a84065865a178a02eca131626073400140358036003442f8011094a00340b140318c7a184c6b586948037006c010c01304ad006e0088015000610ec00d8367003600540098251002210ec00186f7010a03bc662849d092222bc4598b13121a284c506802118122fec0b2401b8026094400880150876000c37b808501de33144578b5916262434509896718020bcc00d84f107fe000c627801303c2177c60d401b80061bdc008808501de3314457890d08760bcc5098b13093a124406840158026095c0098251001a00541d580110006020c00d8013003e03640b38031027e0fe473e88ab082a2cf43a684c517be361c1b84031801a217c1d58b9516ba15da00ac0110006006c009801f01b20044001808302ea22cc5068b5912ce31e47728065097610c400a401b8026095c00982510022000c009801f01b2020c00d8175115e2c4c4558b3d001a129424e8167092200c41d5813f082a1d3407484c50c7e0dc418582ad088e0d5c18382950842049460081d9015a178c56f82b917f500c60088491093a000c009801f01b2006c0088003010605d44598a0d0a4e071425e8bb717f629142cd401b8026094400880030026007c00684a5093a124442a82610022000c009801f01b2020c0ba88b3141a2d644b38065002b00440018dcd176e38843c1878505522912009c18d002a004c0788003010a05d45ac89cb155e006a00ac01b002603c422a800d002a006c00188530169005600980030062021400a40318062000c00d801301e2331c03c801112a2126c247865d054a0034557892b11da2c74374874f03c900c6018801b831a01b4131800d00ba215401a801b027a004c0788003010a05d44558b970022131c0c986650199006e009803501e2006a01ac00d00da181402e80110026118403782630942004c01a801080df2154053406d8022004c00180d516b2259c036843b00de131c278406f80da003402e885500260044247806f032501b60018013002203545ac896711562e5c4568d2900ba03c4036808100ea0e7c12f84c70cca04f427882430842022c2348479079a0d145b8827f0601022e00884c70006004c06a88ab172e04f43328243196606bc0d68b5912ce12244578a13115a2afc04180f1001a3b040dd83c513e614b446e81ff0bc60c1419583bb0df61552040c06d0006004c00880d516b2259c4578a1311562e5c4568a9f010603c40068075098e32cc332813d09e212240d681ab035e074c12189d70a4a107c1f081230aca21c414489b90a5a1bea03ac06d0006004c00880d5116628345ac8967115a34a4041809080db000c009801101aa22ac5878b9700ba0034250848f093601b421284ef1d8229045138cb30cca06ec0d7852d0f961c2c581406f8022004c24d848f00da10945db800301aa22cc506808301e20a940328e1c80db000c041887700210176008801301e207ba01ac9510005004e01a8003010a23bc00980ef00ba098a009c03500ba01b40098035000602145cd88ad157e199409e818d001a195c5ca874d0aee05f40748b390d2e1ebc1778355106202ac4fd86230e8e0a72036c0110006021426384c304c501760088185006b004c0068003027a) (q (ReplayFast.packedGroup 6 0x3942bf807d0a5e177c2a7869d00e90116022801f0e72002c251802100320b3422286590966271c4e58c11157e2a7c3ff84c1107602d4166873901f219f4114822509be120c0c48b7a808b007c39c800b0946008400c82cd088a1ff432c84b3138e2c2c4e48ccf006220944e88b4f0fee2afc54f87ff098e13d40708ec1084a286c49c80830066039407b857f029208da019c2cd0afa137c03a4031859a33a421f84c11cd21b842644019807e00c400c80ae805b13040164031807e0194067803110be37c2018c00b015e007c01084a3006203a2010c01f0016128c01082cd006600e66938be900dd00ce06180a5008a033401c806308c200cc50440638016008402280cd10ce37c201cc01f0e72002c2518021059a19640618045019a12cc4e38b0b10461ffc4e88b4f157e2a7c052806319d213d42108ec106120c1c7628a1b0106035404280b9007203cc2af40838e720b3441280f9015610ac2be4063803e1ce400584a3059a196425989c71616208c3ff84c7098210dc04180b4808b0574010c045015e00fc00cc29b003e03e400584a30e7200643ba806312c62d3c54f8d291616089411480210696209423c80bd0bde0a14713831b122e14e41e2893514f6197c0da85fe808b034c00580c3018e03ac07480af007e01140f440c7814a030c21080c7087e00cc02f40c78186034c06340eb8eb6007c0058517141e2d3c25184fa814f202406780a71749038e072830f069502c612980ba815703e462c8228813b0a3c742851880e7050c2df406d8946258c5fa405d80e6138c1a5829d061e0a3202ac2e9156100c6263801f0e7210fc27a896312ca2d3c5858b13199e017402a401f813a02d4005801f020600c421d806d09ca27445a7811b09ea130454589cb185e244c64689c716160b3432c845f0156021c73281951c662fec5db80d1006a23f414882f08157002c00f8103006210ec03684e513a22d3c08d84f509822a2c64689c7013a0b3432c845f0136046405580cd0106036407180f5010a019c0f081e31c6606c2041cb0b153e0b3433e8229030e06245fd893912ee2e7c029842b0a3100c604e8119003e040c036800b0236196427289d1139627145a78c2f161e00c4262876b18d2263427a82d51d82289c0588067014a020c35d80fa8107109404187cb05fa17e42a740b1823a002c00f810300da13944e88b4f0236046404e8031098a13d421284310cb22714587876b05aa24e45cf8421139630444e38a9f01560b341838309055a0a540758085016a0334058818703a6075c0a2814b0f65047600f8103001601b427289d1169e046c08c809d0062131427a8431084a271458789cb1822271c54f8659059a03640738105045200f40c38144806300c422c809f8526027c79b4031813602ac0878031012e0c7c04c8c268063026c055803100463b0a08dc09d0016129405a409d803e040c036800b02b6027207dc52d14c1027603682cd0016197433889d1169e131c27b806d059a007c081800b0cba19c44e28b0f139630444e887f70232127c249809d029a15cc3b5898d0b821b1c781409d894a02ac07d831f063a025c04e8e8a81f702ac07d411982ba01b208bc84f06e21b24781406d80da033c00f885f011302ac5d2406d815e0224036800a8113007c03280cf0111019603280e88007000c2e6405f8006017a08ac0031dcd00a600180288227000c69c41118006378a087c00306a5042e00187bc8213000c16c410580062b1a081c003054503fe0018b6481fb000c0bd40fb800628da078c0030ef103be0018db881d7000c0a840e98006096a073c0030229037e00183a881b7000c1d840d780062b8a046c0030119029600180a481ab000c08140d38006174a067c0030bad0336001878e8197000c0bf40c980062b9a050c0030141025e00180968187000c1ce40bf80060ed205dc00304b102e60018278816b000c5d640af8006099a056c003074902ae00183ae814f000c1db409f8006257a04dc00302b102660018a74812b000c0a9409380060412048c00302f1023e0018ad68117000c08840858006060a03bc003012e0c7c1cb8077070d0196001806504cd020e3fe87ff11750206195855480fb01f403cc071156101de17c8a8680eb0cac3d54065801607ac3ad8be6803f000c00f8bad0006007c032886480df000c432406580ca002c32c84a5039101b60f584c50eba21ea032c00304b6007e00f806500d3000c5d9401f803e0b3400580690cee272466789c5161e27445a789c716161974263843f19d202ec565849f017208c43e187c505662a3c0bb89ac80d3219c03480030d5901a632e82cd098e07ac55d89c7139627145858b2b161e132c56883bf093e1322032c00b0b4e007a02dc43f164500de0018efc803f000c133800304da000c00584a5006e175c263843f09ea258c4b0896516162c4c667805b00aa1b8400f405d8dc20a6c1c18825099232143eb81ad0cc639aa00fc0031cca0a6c1c18b0f172e007c3328e7309563bcc44087ff15390156585829b13be003402a8ca480b7000c0058037075e175c022c4a50536131c21f84f512c62c2c1c18965199e2584587866515a201144ef8c8500ab0acc73440458006131c252843f09ea2584587866515a22e5c739829b12c62c2c1c1896516262a7c5a78ef30ffa25244f586fd008a) (ReplayFast.packedGroup 6 0xc017865d04aa19d44e28b0f139630444e887f7138e2a7c165801b034e007c0198df7006100ce0fb82411b6a088a018c003001600bc32e875b04aa19d44e38a9f00322714587801b109e21343fd82cb05c20af415481e70462042c0c48a8304460c740f9401b80060b2c00c800b005e197412a867513962cac4e88c8d138e2a7c26684d300360b8433582bd00ad006e21c818903ba08cc11140198eb6000c00c800b005e197433a89c5161e213c42687c108e20b8415e82a919dd00663ad8003001600bc26984cd0cba095433a89cb165630444e88c8d05c219ac2b88df7057a015c4be843907b607740d78239035614ec79140038016006c00980030ace283c5a7801909ee000c00984a1015d007e18280728007002c001801b819e0d72001c0e90066000c3ad801b0206004c00c866509ee0ad44b08b0f013e213c42680af003e10942188030803703a4332809f003500c636e86e900621f2c50e89331002254a018c6dd0dd21d6c3328039018614ac0d7803108d207dc4008e8b04822b1403388f5182230bc190854f02920152018c1af0a5600e45db8939083a01f417785b9133a268c54f8c8d0fee076c1228241030e083c105802582923ada00fc6650eb613d44b1896112ca259c54f8be1161e2c4c5098b2b109e2134332875b0072007c3be8025006214b42dc85c106260c940a48adf045100c63ad86650072139c03e8c011359009662787c700fa139a00fc6650eb61ba436e80311802143c0a48e6503c206bc555401b8026006406180d3014a031c02f8d9309ea14a47458961063a2f8444385c1003e04b40424003813e02bc00d801d0cca1d6c0198013003200e4012803509ea10840018093142900d6332875b00720094379800b12c625844b38a9f172e2c3c11d8b2b1996213c426877d0f8a0af41548355083a28ec4018c87078207dc197833117d6088a012c6f30eb610fc27a802512ca259c3e08b1314262cac73285df0efa2ac4273401b80160074332875b0066004c00c80c301a6029405780c7007e13d400d896312c2259c54f8b97161e2cac0d38ccb109e21343be87c5057a0aa41aa841d1476200c1e081f7011e107c06c8084806703a402e80450026006405781030cca1d6c0058491093a00e401984251d8238fc5208a1b144e01f401a87851406281c5878a13109e213462787cb0d16200a01acbb70eb6002c37486dd148a015c3d482ef14062cac2908be1161e16e4427852b18b900ce24886650eb6002c453803500660aa430a884c80bb01143ad8013003203a4063805f0cca14a445384f912c2259c5f08b0f165616e4427878305de1aec15e8502808b011400c86f31782283c5a780131e1e00fa022c75b0026006407480af018e1994248849d09f2229c4b089670db61b9c5878b2b1b1e015a01cc3051ce6050c08640358cca1d6c01a877d141e280c5038c8d0fee2c3c5098e73109e19942ef8e65156238fc0d687c9007100d624e84910cca1d6c00586dd0066213c4268f03006a00e601c88f111e62afc58981e103ba01c410d8217058d00e61228241029208541068211058e07746468998806b127424886650a561f2471f83c51476278c2dc89a3191a1fdc73281e11ce601e2019ca5914aa32343fb8c111ce6290c018c54900fa16e41778ac4804b294c3f2401d8136116403b801c80430a5405c401f811609f200dc0a50186006c05c8095052a1fc407f840f08c5006e05280c3010a0414087840d1d89006600984c701d1002e00f800b09460064262801b059a2eaa00dc01b053602ba00dc01f00160064262876b09461ce4010801b004a00c46948b0b0ab6038c41188250ffa1ffc01c896112ca259c59e890d07e613b44408e3501c21e9401a8cb505d9009600d8021003e002c00c84c50ed6128c39c83bf084625e4157896312c225944b38d29157e2c2c59e890d0ab6038c411882507e61ff45bf8ab11102285c01a89db05da021c02e82850bc208ec3d5401b80160064262801f09461ce40188b0b006600e44b08967161e2cac012801a8073007c00584a317ea0062019c01f0e72002c25180311616209455f8d2900420064262876b077e00cc07c803912c2259c5878b2b1762042405a83330f3a3d3a01cc01f0016006426284a309e6109401f4033803e1ce400584a30032038c262876b069e137c14e82e906560a3c47d88fd168621b450b814b17c61eaa012cca50992197c5684021803e002c2518739004200c46948abf1616208c41287ff0072009439c855b0952386c0194039803e002c251802100321dac4bc8961167a18e40a680e880670a7455981968043007c00584a30e7200c46948abf16162094012822d004100c600f800b00da0062012c0f9015d00861a7829d0d5217ac012809c80372ec4084401980320b34005801f094600e4018806f0066011401880190cb20b34010801f0016128c39c84b3138e27444e28abf16161fdc5a78b0f104613d43ff80e100362dd43b383fb048a0524271847e808b006432c82cd0042007c00584a30e7219b44e389c5157e2c2c5878823104a0ccc1538ad10f3a132455b8987115206f42bf847e806700c400584c700dd00c600c8659059a008400f800b09461ce42598445138e27444e589c90ffa1ffc55f8b0b169e30bc66788250062011427a80e11d82109449c8a1b0066))) (q (q (ReplayFast.packedGroup 6 0x2c3c0a787c50f8638fc4648337031626b2002c0010006001405d8009002a02d200bc80314622a6a00ac659098a1d7400582cb0ce62eac5c5857913962714248810316562c3c7608527072231a2004c00101d10016002800100dd00160018005098a000405180e8800b02ec000c00309aa000405f80150ed619940a68005014211841838109055a26c41b840058006002c0008015029a19943b58019000a13540048cf10cea10c44e889c50fee224c5878573061a045a004c85300110056011801900060014034800b1cce00fa004c0cf017e2e92002c001017e006400184d50016001400b8103002a197433a89d1139627143fb889318222c3c004803706161dac0a68be30a9a15cc00f898d18d20dcc23e81ff0812013414340098016000400b80150cba040c00c80030ed6002200bc0050016000400c8003002e197433a89d1139627143fb8c11161e008c42980270ed605342a68573131a31a42e0847d00d5008e00c80170006135432e803a802f002c0008015817e033c67240058016000405f8019000604540668ba50f2a21643a6865b000a01a4004c14d09aa002c165867313a2272c4e287f718222c3c2b9819911d617040d38ecb109a102402781bf1c9a278a002c00b0002006406b80bf019a2e9442c87950cb61d3405281150006135433a89d1139627143fb8b4f18222c3c00b84f5034e3b2c66587c5000a039c6ac803714fa144438e8ac2800b38fc4be814d0a761702000c00100d2006400080030eba135400280af0cba293c678867511da1b7437489d1138a0aa43468b4f161e3b0469e8cfa800b006400080030eba1354057865d149e19d447680a3138a0af41548b0f00290006001875d00320014332800102060064001875d09aa00fc1658abb08e62c144e287db12950006001875d00320004002c2a50439000633280050032000c3ae84d50012108401280230dba1ba400088ed0a1a0aa401640238006006400280090842009421284310eba13543c2804b141e281c24887f714262edc00b80230aca2dfa000c00b000a2154001801900121084012875d09aa1b74374802b0f7e1fcc3cc803100022132018ca5914aa2d3c59584f70a4e00b624888ba800310940168147002e26ac000402d884a00b4293868d11063b0415f849117a500b65078b2b191a1fdc5a78521004613dc62e8e3f035e01f40f68ab080571d7426a884f189229641548b4f0d1a00ac27b402581be0294089830706120ab414a8c9b01a609f46c940098032000c3ae84d509f225845cb8b0f002e3b2c42687fb004617b400c800319e2135427c896716562594589800500161aec0048bb1107e139a011c1411ce1002605280df01a621540648d9314420022002c019000600143ae84d51e1e259c595802d12c22c3c0d389631a522a7c00582a501f212843bf834b0db60c4455b841d147a02dc292832f13590016332802280030dbc012871308f6000400288368047000c00c875d09aa3c3c4b38b2b12c22c3c59e8b97087e332c00b8ecb109a1f14011402d857a279a012c37106de0afc38989008047000c3ae801909aa17b429386e70d1a220c48e82bf06e20dac0a0847b0631006600580db003202c442d80cf1749006600180a900061d74009865d0af2004c32e80030eba095433a89c5161e3b2c4e58c1113a2224c3fb800b029a23ac79186c7097d005e0a38d44800700940378025016a000c00580c3003202c432c8675138a2c3c4e88b4f04be009401182cb0942006c27a8ce90842214c01a80168037196433a89c7157e0b2c07c82e309422a7c112801b1396304400584c1097600b449c8b9f00a600c401482fd0d1a1d9c29685b9060a2cca018c6590cea271c54f82cb003600b407c84a10cfa2724667800b087e0372011c4590136030c7618033040a025c1c3835100450096012803100d100d63a68577109e1efc54a4031803200c40018aaf138a2c3c05884c70032002c42980030cb2030c20a874d0aee21343d785468063000c55789d1169e006406080b0804b00c400580c30006006405884c70cb20b2c07c84a10ce6271c4e889c5153e34a455f87f7169e2c3c1138229067213d41ea8025006a2dd41fe8c0d0e9a105201ac4a101f208a41ea82e315a2109c5fd8bb70d1a2464161831b00820d32012c4a101f208a41ea8b0d084a00944eb40318016000c00c80b10062039c06240338186024c04a831f06b236b4337838a8063002c00c8033000602c426382cb006211cc2108a1501260442019c0c3082a02642bb809716b900c61658a66803b283c5068b4f163a03b200cc003003a0062010c00b17f6037200ec2a505c1006e07c8c368033000c00d80e7018629f46b1869515020064203801d011a2bda00ec0c30606008404240198032006c07380c3013e02946e9401b803a000c00c8103001609dc061845d0fba01446b74019803602d400d80690032131c051800280370064001801b003a0b2c32c8673138a2c3c4e58b2b13a22d3c3fb875b098e33a46068ad1034e13d43e287db08661df415e82a909ce08c446481f7176a090c02381be8037006c00ec09f0039006e00c849d0922000c165800b0cba131c55d89c71396271455f8c11161e1d6c00f8c0d15a2069c42687c51c7e2fec4be8a4113c616e477c852f15620ba407a82a08033004400c800b0eb6) (ReplayFast.packedGroup 5 0x56c0004005807e002c00188550cca00342638001000a033c003814d129e25845cb8b3d161e15343b5857306de0dc4427884d08fa06bc3898ac9100625b450e4005801a000421d800b0006215433284c70eb6253c453896312c2259c37b86df0dd62a7c5f08b0f165602bc30080d3109e21343c187bf05523ccc1aa8487147614a42dc8325062600144f1400d8176004c129825500220b2c3ad86650cea272c608801f138a2c3c59589d10fee32340018001145235ec164858b055234d44a98a1d043e01ec59040098cea2e240ca4005892226fa001c00900de00140018009016a0b2c33b89c9199e27445a78c8d000210f4533822102c2373425d88c9001a0cdc0c58020801b0004001843d0bc20082004c0050006131c77b8000800b02bc074800b000a033c42c8007000600042638bed12c625846948b3d161e022407c84a10ed619940a68ccb137621341b78dbf0e26200c1618574800f02b45d2400581d2000c00086f508362fb2001c0070162095400180010882002c37a82a50f0e283c50389131426333c4ef87e70012021c0ca8d17000a380a004c2550006001c00086f508820a943c38a07199e1f944ef8a0d163a280c5f08a0f1226002c3ad826b0cb200bc2b5828b0562269c2dc82ef0a3e01ec4ed4007814e001c128800100060a9437a800b000e00bc3ae877f000603e400086f504aa11045038ccf13be281455f82a50fce1f9400487c1053a0a642f586a70771001e05780010dea09542208003054a1e1c5038ccf13be03e45028d2903e22a7c3f3800d00121d6c003400980021bd412a8a07199e003422087e713be000c15280f9140a34a40f8800b065e2844010849500c1001e07c82a5044e001c49c85eb1359000e00180b1002500161958a108007004400086f50016004c165867713962cac0018c21005d000e00086f504aa110400982cb0cee272466787e713be272c61789d1191a002c0018087032a38cc6008a108007004c32e80010dea095422082cb0cee272466787e50f8200343f389df13962cac60889c7153e002c3ad877d057a139c4be8ef906260ee433e87a3091607dc59884ae8003000405a800101d2196405d8003059605540058005017e000405d8003001203a44298659059619cc4e28b0f029e1efc63489d1169e32344e38abf098a040c08a8027082a2e9400784f5084231c200ac9e31caa1f2a007c1030ff61efc1658491105a182c5a2860f0842113410380cb01220d6c1af871d09020c8c14a87770492003c35b81a9007a077410b818b08fe1c1400b4009800202d4000806f000202ec00482cb0006131421f865900b619c44e889c5191a)) (q (ReplayFast.packedGroup 4 0x2421d80871de23b4433a4007800e0026002806e800f0044004800d09761304262800f0cb20014000843b000e021c33a801b13a2272c6468b4f185e078c78a8ecd07b623240e181c08023002400684c5001e0014001800b0052159c00e806e8013003425d84c1098a003c32c80030002002c081843b0cea27444e58c8d12262d3c6178f1500220d9404388530012009c1e38bb701a2399447e80b280230004006800f0006040c32c867513a22d3c78a89cb165613142608005001600a4164858b00b202d2007c00501d1001e37b8785140e284c5018be1141e244c21d8d2d010e02041798283050a0a046278107176e16fc2dc8907009214b41604005800a316c000800d098e19940028003000e040c00787610ece03f4005876b005213dc0db84f90936123c03f8bfb00121a32007c00518b6001479d8001001a000c0038103000a06dc26384f7091e126c5fd8a2714820044007866500162f845878c0d002a2132008c00f000e00140018001001a040c07e8665098e002c01480cd029a03c429485c113461fdc4498b4f0ae6171c1f98e97033d003e003800500060004006810301fa1994263800b0bc2003c616852b13a2272c4e28b85169e3044587842f09ee16e4606884d091e0bbc00b400f805203340a680f10a520402003c005001a) (ReplayFast.packedGroup 1 0x50002003400786590006390c0374003801e196400680030002002c25a84c501de130425d80070e9a1d843ad8767005202b41c782ad0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok649900 : (runProg 6 (evenMask 217) (s649900,get4 s649900 0) p649900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h16 h24 h39 h40 h44 h63 h64 h80 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s649900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3120 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3823,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1353 25),Z2266⟩,⟨⟨Z158,Z3327,Z158,Z158⟩,Z894,(R u89 Z1484 89),(R u80 Z2480 80)⟩,⟨⟨Z272,Z3496,Z272,Z272⟩,(R Z1037 u116 116),(R u80 Z1651 80),Z2681⟩,⟨⟨(R u80 Z397 80),Z3653,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1190,Z1933,(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3181 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z693 u16 16),Z3854,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1394,(R u109 Z2326 109)⟩,⟨⟨Z184,Z3372,Z184,Z184⟩,Z927,Z1514,(R u49 Z2527 49)⟩,⟨⟨Z293,Z3530,Z293,Z293⟩,Z1072,Z1757,(R u113 Z2726 113)⟩,⟨⟨Z496,Z3686,Z496,Z496⟩,Z1235,(R Z1973 u118 118),Z2960⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3229 63),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),Z3872,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1414,(R u109 Z2363 109)⟩,⟨⟨(R u1 Z213 1),Z3422,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z962 u17 17),(R u63 Z1560 63),(R u49 Z2586 49)⟩,⟨⟨Z314,Z3568,Z314,Z314⟩,Z1114,(R (R (R Z1813 u97 97) u103 103) u107 107),Z2753⟩,⟨⟨(R Z538 u9 9),Z3745,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1257 25),(R (R u39 Z2002 39) u40 40),(R u63 Z3004 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3308,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z815 80),Z3898,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1440,(R u39 Z2400 39)⟩,⟨⟨Z255,Z3447,Z255,Z255⟩,Z998,Z1587,Z2636⟩,⟨⟨(R Z350 u103 103),Z3614,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1148,(R Z1869 u116 116),(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3778,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u25 Z1297 25),(R u41 Z2085 41),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,Z3829,Z671,Z671⟩,(R u25 Z1357 25),(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z164,Z3332,Z164,Z164⟩,Z902,(R u89 Z1491 89),(R u49 Z2491 49)⟩,⟨⟨Z281,Z3505,Z281,Z281⟩,(R Z1041 u116 116),Z1723,(R u49 Z2688 49)⟩,⟨⟨Z471,Z3660,Z471,Z471⟩,Z1196,Z1943,Z2874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3206 u94 94) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z697 u16 16),Z3859,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1402,Z2342⟩,⟨⟨Z188,Z3388,Z188,Z188⟩,(R Z933 u81 81),Z1518,(R u49 Z2531 49)⟩,⟨⟨Z298,Z3536,Z298,Z298⟩,Z1082,Z1765,Z2738⟩,⟨⟨Z512,Z3701,Z512,Z512⟩,Z1239,(R u39 Z1988 39),(R Z2968 u57 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u63 Z3233 63) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z776,Z3878,Z776,Z776⟩,Z1427,Z2370⟩,⟨⟨(R u65 Z226 65),Z3428,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,Z1567,(R u49 Z2590 49)⟩,⟨⟨(R u39 Z318 39),Z3578,(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1118 u24 24),Z1828,Z2757⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3760,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,(R u89 Z1273 89),Z2069,(R u63 Z3018 63)⟩⟩,⟨⟨⟨Z146,(R Z3314 u127 127),Z146,Z146⟩,⟨(R u80 Z819 80),Z3904,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1447,(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨⟨Z259,Z3455,Z259,Z259⟩,Z1009,(R Z1604 u127 127),Z2640⟩,⟨⟨Z354,Z3618,Z354,Z354⟩,(R Z1169 u24 24),(R u39 Z1875 39),(R u63 Z2805 63)⟩,⟨⟨(R u80 Z603 80),Z3792,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u89 Z1317 89),(R u41 Z2124 41),Z3079⟩⟩⟩,⟨⟨⟨⟨Z35,Z3167,Z35,Z35⟩,⟨Z679,Z3842,Z679,Z679⟩,(R u89 Z1370 89),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z175,Z3338,Z175,Z175⟩,(R Z908 u17 17),Z1503,(R u113 Z2507 113)⟩,⟨⟨Z285,Z3514,Z285,Z285⟩,Z1046,Z1727,(R u49 Z2698 49)⟩,⟨⟨Z476,Z3670,Z476,Z476⟩,Z1200,(R Z1947 u40 40),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3210 u94 94) u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z735,Z3863,Z735,Z735⟩,Z1406,Z2346⟩,⟨⟨(R u1 Z199 1),Z3395,(R u1 Z199 1),(R u1 Z199 1)⟩,Z942,Z1523,(R u113 Z2557 113)⟩,⟨⟨Z303,Z3553,Z303,Z303⟩,(R Z1094 u81 81),Z1773,Z2745⟩,⟨⟨Z520,Z3708,Z520,Z520⟩,Z1244,(R u39 Z1994 39),Z2985⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3237 63),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 Z807 80),Z3882,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1431,Z2382⟩,⟨⟨(R u65 Z237 65),Z3434,(R u65 Z237 65),(R u65 Z237 65)⟩,Z980,(R u63 Z1571 63),(R u113 Z2613 113)⟩,⟨⟨Z328,Z3585,Z328,Z328⟩,Z1124,(R Z1841 u40 40),(R u39 Z2790 39)⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,(R u25 Z1289 25),Z2073,(R (R (R Z3048 u107 107) u121 121) u127 127)⟩⟩,⟨⟨⟨Z150,Z3319,Z150,Z150⟩,⟨(R u80 Z823 80),Z3911,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u25 Z1454 25),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z263,Z3462,Z263,Z263⟩,Z1013,(R (R Z1627 u16 16) u24 24),Z2644⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3635,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z1173 u24 24),Z1907,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z615,Z3799,Z615,Z615⟩,(R u89 Z1324 89),(R Z2143 u44 44),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3177,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z689,Z3848,Z689,Z689⟩,(R u89 Z1381 89),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z180,Z3351,Z180,Z180⟩,Z923,Z1510,(R u49 Z2523 49)⟩,⟨⟨Z289,Z3522,Z289,Z289⟩,(R Z1067 u17 17),(R Z1736 u33 33),(R u113 Z2718 113)⟩,⟨⟨(R Z480 u9 9),Z3679,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1231,Z1965,Z2946⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3225 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z741,Z3868,Z741,Z741⟩,Z1410,(R Z2354 u45 45)⟩,⟨⟨(R u1 Z206 1),Z3413,(R u1 Z206 1),(R u1 Z206 1)⟩,Z953,Z1556,(R u49 Z2576 49)⟩,⟨⟨(R u39 Z307 39),Z3560,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1103,(R u39 Z1784 39),Z2749⟩,⟨⟨Z530,Z3715,Z530,Z530⟩,Z1248,(R (R u39 Z1998 39) u40 40),(R (R Z2995 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3304,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u80 Z811 80),Z3886,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1436,(R u63 (R u39 Z2390 39) 63)⟩,⟨⟨Z247,Z3441,Z247,Z247⟩,(R Z988 u81 81),Z1581,(R Z2626 u116 116)⟩,⟨⟨Z334,Z3602,Z334,Z334⟩,(R Z1144 u118 118),Z1862,Z2794⟩,⟨⟨(R Z586 u16 16),Z3771,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1293 25),(R Z2077 u103 103),Z3056⟩⟩,⟨⟨⟨Z154,Z3323,Z154,Z154⟩,(R u80 Z827 80),(R u25 Z1464 25),(R u80 Z2468 80)⟩,⟨⟨Z267,Z3467,Z267,Z267⟩,Z1018,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2648⟩,⟨⟨(R u80 Z388 80),Z3644,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1185,Z1929,Z2840⟩,⟨⟨(R Z639 u9 9),Z3810,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1343 25),(R u41 Z2184 41),(R Z3104 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3130 u45 45) u57 57),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z648 109),Z3826,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1354 25),Z2267⟩,⟨⟨Z159,Z3328,Z159,Z159⟩,Z895,(R u89 Z1485 89),(R u80 Z2481 80)⟩,⟨⟨Z275,Z3498,Z275,Z275⟩,(R Z1038 u116 116),(R u80 Z1652 80),(R u49 Z2682 49)⟩,⟨⟨Z402,Z3654,Z402,Z402⟩,Z1192,Z1934,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3182 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),Z3855,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1399,Z2329⟩,⟨⟨Z185,Z3375,Z185,Z185⟩,Z928,Z1515,(R u49 Z2528 49)⟩,⟨⟨Z294,Z3531,Z294,Z294⟩,Z1076,(R (R Z1760 u97 97) u106 106),(R Z2731 u118 118)⟩,⟨⟨Z497,Z3688,Z497,Z497⟩,Z1236,(R Z1974 u118 118),Z2962⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3230 63),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z748 u16 16),Z3874,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1416,(R u109 Z2364 109)⟩,⟨⟨Z218,Z3424,Z218,Z218⟩,Z967,Z1561,(R u49 Z2587 49)⟩,⟨⟨(R u39 Z315 39),Z3569,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1115,(R (R (R Z1817 u97 97) u103 103) u107 107),Z2754⟩,⟨⟨Z544,Z3756,Z544,Z544⟩,(R u25 Z1261 25),(R u39 Z2003 39),(R u63 Z3005 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3309,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z816 80),Z3901,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1443,(R u63 Z2401 63)⟩,⟨⟨Z256,Z3451,Z256,Z256⟩,Z999,Z1593,Z2637⟩,⟨⟨(R Z351 u103 103),Z3615,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1165,(R Z1870 u116 116),(R u63 Z2802 63)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3780,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u25 Z1298 25),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3163,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z676,Z3830,Z676,Z676⟩,Z1366,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z165,Z3333,Z165,Z165⟩,Z903,(R u89 Z1492 89),(R u49 Z2495 49)⟩,⟨⟨Z282,Z3506,Z282,Z282⟩,Z1042,Z1724,(R u49 Z2692 49)⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,Z1197,Z1944,Z2875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3207 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u80 Z712 80),Z3860,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1403,Z2343⟩,⟨⟨Z189,Z3392,Z189,Z189⟩,(R Z934 u81 81),Z1519,(R u49 Z2532 49)⟩,⟨⟨Z299,Z3540,Z299,Z299⟩,Z1083,(R u39 Z1770 39),Z2742⟩,⟨⟨Z517,Z3703,Z517,Z517⟩,Z1240,(R u39 Z1990 39),(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u63 Z3234 63) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u80 Z804 80),Z3879,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1428,Z2371⟩,⟨⟨(R u65 Z227 65),Z3430,(R u65 Z227 65),(R u65 Z227 65)⟩,Z971,(R u63 Z1568 63),(R u49 Z2591 49)⟩,⟨⟨(R u39 Z319 39),Z3579,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1119 u24 24),Z1834,Z2759⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3761,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R u89 Z1277 89),Z2070,(R Z3023 u57 57)⟩⟩,⟨⟨⟨Z147,(R Z3315 u127 127),Z147,Z147⟩,⟨(R u80 Z820 80),Z3907,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u25 Z1448 25),Z2435⟩,⟨⟨Z260,Z3456,Z260,Z260⟩,(R Z1010 u24 24),(R Z1605 u127 127),Z2641⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3619,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R Z1170 u24 24),(R (R Z1896 u33 33) u45 45),(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨(R u80 Z604 80),Z3793,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u89 Z1318 89),(R u41 Z2125 41),Z3082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3168,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z680,Z3843,Z680,Z680⟩,(R u89 Z1371 89),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z176,Z3339,Z176,Z176⟩,Z920,Z1504,(R u113 Z2511 113)⟩,⟨⟨Z286,Z3515,Z286,Z286⟩,Z1056,Z1730,(R u49 Z2699 49)⟩,⟨⟨Z477,Z3672,Z477,Z477⟩,Z1228,(R Z1948 u40 40),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3222 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z736,Z3864,Z736,Z736⟩,Z1407,Z2347⟩,⟨⟨(R u1 Z200 1),Z3397,(R u1 Z200 1),(R u1 Z200 1)⟩,Z943,Z1525,(R u113 Z2558 113)⟩,⟨⟨(R u39 Z304 39),Z3555,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1095,Z1775,Z2746⟩,⟨⟨Z521,Z3710,Z521,Z521⟩,Z1245,(R u39 Z1995 39),Z2987⟩⟩,⟨⟨⟨Z113,Z3301,Z113,Z113⟩,⟨(R u80 Z808 80),Z3883,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1433,(R u39 Z2387 39)⟩,⟨⟨(R u65 Z238 65),Z3436,(R u65 Z238 65),(R u65 Z238 65)⟩,Z981,(R u63 Z1572 63),(R u113 Z2614 113)⟩,⟨⟨Z329,Z3595,Z329,Z329⟩,Z1127,(R (R Z1843 u40 40) u44 44),Z2791⟩,⟨⟨Z568,Z3765,Z568,Z568⟩,(R u25 Z1290 25),Z2074,(R (R (R Z3051 u107 107) u121 121) u127 127)⟩⟩,⟨⟨⟨Z151,Z3320,Z151,Z151⟩,⟨(R u80 Z824 80),Z3914,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u25 Z1458 25),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z264,Z3463,Z264,Z264⟩,(R Z1014 u24 24),(R (R Z1628 u24 24) u64 64),Z2645⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3637,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1174,(R u109 Z1917 109),(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z618,Z3800,Z618,Z618⟩,(R Z1340 u94 94),(R u41 Z2181 41),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3178,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z690,Z3849,Z690,Z690⟩,(R u89 Z1382 89),(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z181,Z3352,Z181,Z181⟩,Z924,Z1511,(R u49 Z2524 49)⟩,⟨⟨Z290,Z3524,Z290,Z290⟩,(R Z1068 u17 17),(R Z1737 u33 33),(R u113 Z2719 113)⟩,⟨⟨(R Z481 u9 9),Z3680,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1232,Z1968,Z2957⟩⟩,⟨⟨⟨Z87,(R u63 Z3226 63),Z87,Z87⟩,⟨Z742,Z3869,Z742,Z742⟩,Z1411,(R u109 Z2357 109)⟩,⟨⟨(R u1 Z207 1),Z3415,(R u1 Z207 1),(R u1 Z207 1)⟩,Z955,(R u63 Z1557 63),(R u49 Z2577 49)⟩,⟨⟨Z308,Z3561,Z308,Z308⟩,Z1104,(R Z1789 u33 33),Z2750⟩,⟨⟨Z531,Z3716,Z531,Z531⟩,Z1251,(R (R u39 Z1999 39) u40 40),(R (R Z2996 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3305,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u80 Z812 80),Z3893,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1437,(R u39 Z2391 39)⟩,⟨⟨Z249,Z3443,Z249,Z249⟩,Z989,Z1582,Z2633⟩,⟨⟨Z340,Z3603,Z340,Z340⟩,(R (R Z1145 u94 94) u118 118),(R Z1865 u116 116),(R u63 (R u39 Z2795 39) 63)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3773,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u25 Z1294 25),(R Z2078 u103 103),Z3061⟩⟩,⟨⟨⟨Z155,Z3324,Z155,Z155⟩,(R u80 Z828 80),(R u25 Z1465 25),(R u80 Z2471 80)⟩,⟨⟨Z268,Z3488,Z268,Z268⟩,Z1023,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2650⟩,⟨⟨(R u80 Z390 80),Z3647,(R u80 Z390 80),(R u80 Z390 80)⟩,Z1186,Z1930,Z2841⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z3813,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u25 Z1344 25),(R u41 Z2185 41),Z3105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z658,Z3827,Z658,Z658⟩,(R u25 Z1355 25),Z2268⟩,⟨⟨Z160,Z3330,Z160,Z160⟩,Z896,(R u89 Z1486 89),Z2482⟩,⟨⟨Z276,Z3500,Z276,Z276⟩,(R Z1039 u116 116),(R Z1654 u94 94),(R u49 Z2686 49)⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,Z1193,Z1941,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3184 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z695 u16 16),Z3856,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1400,Z2340⟩,⟨⟨Z186,Z3378,Z186,Z186⟩,(R Z930 u81 81),Z1516,(R u49 Z2529 49)⟩,⟨⟨Z295,Z3533,Z295,Z295⟩,Z1077,(R (R Z1762 u97 97) u106 106),Z2736⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3697,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1237,(R Z1975 u118 118),Z2964⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3231 63),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z749 u16 16),Z3875,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1418,(R u109 Z2365 109)⟩,⟨⟨(R u65 Z221 65),Z3425,(R u65 Z221 65),(R u65 Z221 65)⟩,Z968,(R u63 Z1562 63),(R u49 Z2588 49)⟩,⟨⟨(R u39 Z316 39),Z3570,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1116 u24 24),Z1818,Z2755⟩,⟨⟨Z546,Z3758,Z546,Z546⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2067,(R u63 Z3006 63)⟩⟩,⟨⟨⟨Z139,Z3310,Z139,Z139⟩,⟨(R u80 Z817 80),Z3902,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1445,(R u63 (R u39 Z2402 39) 63)⟩,⟨⟨Z257,Z3452,Z257,Z257⟩,Z1004,Z1596,Z2638⟩,⟨⟨(R Z352 u103 103),Z3616,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1166,Z1871,(R u39 Z2803 39)⟩,⟨⟨(R u80 Z592 80),Z3783,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1314,(R u41 Z2122 41),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3165,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z677,Z3831,Z677,Z677⟩,(R u89 Z1368 89),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z173,Z3335,Z173,Z173⟩,(R Z906 u17 17),(R Z1497 u94 94),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z283,Z3510,Z283,Z283⟩,Z1044,Z1725,(R u49 Z2693 49)⟩,⟨⟨Z474,Z3666,Z474,Z474⟩,Z1198,(R Z1945 u40 40),Z2876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3208 u94 94) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z722 u94 94),Z3861,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1404,Z2344⟩,⟨⟨Z194,Z3393,Z194,Z194⟩,Z936,Z1520,Z2548⟩,⟨⟨Z300,Z3542,Z300,Z300⟩,Z1084,(R u39 Z1771 39),Z2743⟩,⟨⟨Z518,Z3704,Z518,Z518⟩,Z1242,(R u39 Z1992 39),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u63 Z3235 63) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 Z805 80),Z3880,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1429,Z2375⟩,⟨⟨(R u65 Z232 65),Z3432,(R u65 Z232 65),(R u65 Z232 65)⟩,Z972,(R u63 Z1569 63),Z2600⟩,⟨⟨(R u39 Z320 39),Z3581,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1120,(R (R Z1839 u40 40) u44 44),Z2787⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3762,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2071,Z3034⟩⟩,⟨⟨⟨Z148,Z3317,Z148,Z148⟩,⟨(R u80 Z821 80),Z3908,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u25 Z1452 25),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z261,Z3458,Z261,Z261⟩,(R Z1011 u24 24),Z1606,Z2642⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3620,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R Z1171 u24 24),(R u109 Z1905 109),Z2817⟩,⟨⟨(R u80 Z609 80),Z3794,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u89 Z1322 89),(R u41 Z2126 41),Z3090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3175,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z681,Z3845,Z681,Z681⟩,(R u89 Z1378 89),(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z177,Z3340,Z177,Z177⟩,Z921,Z1508,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,(R Z1063 u17 17),Z1732,(R u49 Z2700 49)⟩,⟨⟨Z478,Z3675,Z478,Z478⟩,Z1229,(R Z1950 u40 40),(R (R Z2889 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3223 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z738,Z3866,Z738,Z738⟩,Z1408,Z2348⟩,⟨⟨(R u1 Z201 1),Z3399,(R u1 Z201 1),(R u1 Z201 1)⟩,Z944,Z1553,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z305,Z3557,Z305,Z305⟩,Z1101,(R u39 Z1782 39),Z2747⟩,⟨⟨Z522,Z3712,Z522,Z522⟩,Z1246,(R u39 Z1996 39),Z2990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3302,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u80 Z809 80),Z3884,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1434,(R u63 Z2388 63)⟩,⟨⟨(R u65 Z239 65),Z3437,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z984 u81 81),(R u63 Z1573 63),(R u113 Z2616 113)⟩,⟨⟨Z331,Z3598,Z331,Z331⟩,(R Z1142 u94 94),(R (R Z1844 u40 40) u44 44),(R u63 Z2792 63)⟩,⟨⟨Z573,Z3767,Z573,Z573⟩,(R u25 Z1291 25),Z2075,Z3052⟩⟩,⟨⟨⟨Z152,Z3321,Z152,Z152⟩,⟨(R u80 Z825 80),Z3915,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u25 Z1459 25),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z265,Z3464,Z265,Z265⟩,(R Z1015 u24 24),(R (R Z1629 u16 16) u64 64),Z2646⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3639,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1175,(R (R Z1920 u97 97) u103 103),(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z620,Z3803,Z620,Z620⟩,Z1341,(R u41 Z2182 41),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3179 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z691,Z3852,Z691,Z691⟩,(R u89 Z1383 89),(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z182,Z3355,Z182,Z182⟩,Z925,Z1512,(R u49 Z2525 49)⟩,⟨⟨Z291,Z3525,Z291,Z291⟩,Z1070,Z1750,(R u113 Z2720 113)⟩,⟨⟨(R Z483 u9 9),Z3682,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1233,(R Z1971 u118 118),Z2958⟩⟩,⟨⟨⟨Z88,(R u63 Z3227 63),Z88,Z88⟩,⟨(R Z745 u16 16),Z3870,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1412,(R u109 Z2358 109)⟩,⟨⟨(R u1 Z211 1),Z3417,(R u1 Z211 1),(R u1 Z211 1)⟩,Z956,Z1558,(R u49 Z2578 49)⟩,⟨⟨(R u39 Z309 39),Z3564,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1105,Z1801,Z2751⟩,⟨⟨Z532,Z3719,Z532,Z532⟩,Z1252,(R (R u39 Z2000 39) u40 40),(R (R Z2997 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3306,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z813 80),Z3896,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1438,(R u63 Z2392 63)⟩,⟨⟨Z250,Z3445,Z250,Z250⟩,Z992,Z1584,Z2634⟩,⟨⟨Z343,Z3608,Z343,Z343⟩,(R (R Z1146 u94 94) u118 118),Z1866,(R u63 Z2796 63)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3774,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u25 Z1295 25),(R Z2080 u103 103),Z3067⟩⟩,⟨⟨⟨Z156,Z3325,Z156,Z156⟩,(R u80 Z829 80),(R u25 Z1466 25),(R u80 Z2477 80)⟩,⟨⟨Z269,Z3493,Z269,Z269⟩,Z1029,(R u80 Z1638 80),Z2651⟩,⟨⟨(R u80 Z393 80),Z3649,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1187,Z1931,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R (R Z641 u9 9) u45 45),Z3814,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,(R u25 Z1345 25),(R u41 Z2186 41),(R u63 Z3107 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u109 Z3141 109),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u109 Z660 109),Z3828,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1356 25),Z2269⟩,⟨⟨Z161,Z3331,Z161,Z161⟩,Z897,(R u89 Z1490 89),(R u49 Z2490 49)⟩,⟨⟨Z277,Z3503,Z277,Z277⟩,(R Z1040 u116 116),Z1712,(R u49 Z2687 49)⟩,⟨⟨Z470,Z3658,Z470,Z470⟩,Z1195,Z1942,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨Z61,Z3185,Z61,Z61⟩,⟨Z696,Z3857,Z696,Z696⟩,Z1401,Z2341⟩,⟨⟨Z187,Z3380,Z187,Z187⟩,(R Z932 u81 81),Z1517,(R u49 Z2530 49)⟩,⟨⟨Z297,Z3534,Z297,Z297⟩,Z1078,(R (R Z1763 u97 97) u106 106),Z2737⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3699,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1238,(R Z1976 u118 118),Z2966⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u63 Z3232 63) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u80 Z752 80),Z3877,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1425,Z2369⟩,⟨⟨(R u65 Z225 65),Z3427,(R u65 Z225 65),(R u65 Z225 65)⟩,Z969,(R u63 Z1563 63),(R u49 Z2589 49)⟩,⟨⟨Z317,Z3575,Z317,Z317⟩,(R Z1117 u24 24),Z1822,Z2756⟩,⟨⟨Z555,Z3759,Z555,Z555⟩,(R u89 Z1272 89),Z2068,(R u63 Z3016 63)⟩⟩,⟨⟨⟨Z141,(R Z3313 u127 127),Z141,Z141⟩,⟨(R u80 Z818 80),Z3903,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1446,(R u109 Z2412 109)⟩,⟨⟨Z258,Z3454,Z258,Z258⟩,Z1005,(R Z1602 u127 127),Z2639⟩,⟨⟨Z353,Z3617,Z353,Z353⟩,Z1167,(R u39 Z1874 39),(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨(R u80 Z602 80),Z3784,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u89 Z1316 89),(R u41 Z2123 41),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3166,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z678,Z3832,Z678,Z678⟩,(R u89 Z1369 89),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z174,Z3337,Z174,Z174⟩,(R Z907 u17 17),Z1502,(R u113 Z2506 113)⟩,⟨⟨Z284,Z3512,Z284,Z284⟩,Z1045,Z1726,(R u49 Z2694 49)⟩,⟨⟨Z475,Z3668,Z475,Z475⟩,Z1199,(R Z1946 u40 40),Z2886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3209 u94 94) u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z724,Z3862,Z724,Z724⟩,Z1405,Z2345⟩,⟨⟨(R u1 Z195 1),Z3394,(R u1 Z195 1),(R u1 Z195 1)⟩,Z941,Z1522,(R u113 Z2556 113)⟩,⟨⟨Z302,Z3543,Z302,Z302⟩,(R Z1093 u81 81),(R u39 Z1772 39),Z2744⟩,⟨⟨Z519,Z3706,Z519,Z519⟩,Z1243,(R u39 Z1993 39),Z2983⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u63 Z3236 63) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u80 Z806 80),Z3881,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1430,(R Z2381 u106 106)⟩,⟨⟨(R u65 Z233 65),Z3433,(R u65 Z233 65),(R u65 Z233 65)⟩,Z979,Z1570,(R u113 Z2612 113)⟩,⟨⟨Z321,Z3582,Z321,Z321⟩,(R Z1121 u24 24),(R (R Z1840 u40 40) u44 44),(R u63 Z2789 63)⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,Z1288,Z2072,(R (R (R Z3046 u107 107) u121 121) u127 127)⟩⟩,⟨⟨⟨Z149,Z3318,Z149,Z149⟩,⟨(R u80 Z822 80),Z3910,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u25 Z1453 25),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z262,Z3460,Z262,Z262⟩,(R Z1012 u24 24),Z1607,Z2643⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3632,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1172 u24 24),(R u109 Z1906 109),Z2820⟩,⟨⟨(R u80 Z610 80),Z3797,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u89 Z1323 89),(R u41 Z2127 41),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3176,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z688,Z3847,Z688,Z688⟩,(R u89 Z1380 89),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z179,Z3341,Z179,Z179⟩,Z922,Z1509,Z2522⟩,⟨⟨Z288,Z3521,Z288,Z288⟩,(R Z1065 u17 17),(R Z1735 u33 33),Z2705⟩,⟨⟨Z479,Z3677,Z479,Z479⟩,Z1230,Z1951,(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3224 63),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z740,Z3867,Z740,Z740⟩,Z1409,Z2349⟩,⟨⟨(R u1 Z205 1),Z3412,(R u1 Z205 1),(R u1 Z205 1)⟩,Z946,Z1555,Z2575⟩,⟨⟨Z306,Z3559,Z306,Z306⟩,Z1102,(R u39 Z1783 39),Z2748⟩,⟨⟨Z529,Z3713,Z529,Z529⟩,Z1247,(R u39 Z1997 39),(R (R Z2993 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3303,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u80 Z810 80),Z3885,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1435,Z2389⟩,⟨⟨Z244,Z3439,Z244,Z244⟩,(R Z986 u81 81),Z1574,(R u113 Z2617 113)⟩,⟨⟨Z332,Z3601,Z332,Z332⟩,(R (R Z1143 u94 94) u118 118),Z1851,(R u39 Z2793 39)⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,(R u25 Z1292 25),Z2076,Z3054⟩⟩,⟨⟨⟨Z153,Z3322,Z153,Z153⟩,(R u80 Z826 80),(R u25 Z1460 25),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z266,Z3465,Z266,Z266⟩,Z1017,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2647⟩,⟨⟨(R u80 Z384 80),Z3641,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1176,Z1924,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z621,Z3806,Z621,Z621⟩,(R u25 Z1342 25),(R u41 Z2183 41),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3180 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z692 u16 16),Z3853,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1392,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z183,Z3363,Z183,Z183⟩,Z926,Z1513,(R u49 Z2526 49)⟩,⟨⟨Z292,Z3528,Z292,Z292⟩,Z1071,Z1751,(R u113 Z2725 113)⟩,⟨⟨(R Z484 u9 9),Z3684,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1234,Z1972,Z2959⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3228 63),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),Z3871,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1413,(R u109 Z2359 109)⟩,⟨⟨(R u1 Z212 1),Z3418,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z960 u17 17),Z1559,(R u49 Z2579 49)⟩,⟨⟨(R u39 Z310 39),Z3566,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1112,(R (R (R Z1812 u97 97) u103 103) u107 107),Z2752⟩,⟨⟨(R Z536 u9 9),Z3724,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1256 25),(R (R u39 Z2001 39) u40 40),Z2999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3307,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z814 80),Z3897,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1439,(R u63 (R u39 Z2399 39) 63)⟩,⟨⟨Z251,Z3446,Z251,Z251⟩,Z997,Z1585,Z2635⟩,⟨⟨(R Z348 u103 103),Z3613,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1147 u94 94) u118 118),(R Z1867 u116 116),(R u39 Z2797 39)⟩,⟨⟨(R Z589 u44 44),Z3776,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u25 Z1296 25),(R Z2081 u103 103),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨⟨Z157,Z3326,Z157,Z157⟩,Z883,Z1471,(R u80 Z2479 80)⟩,⟨⟨Z270,Z3495,Z270,Z270⟩,Z1036,(R u80 Z1649 80),Z2652⟩,⟨⟨(R u80 Z394 80),Z3651,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1189,Z1932,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z3816,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u25 Z1352 25),(R Z2195 u44 44),(R u63 Z3109 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p649900 ok649900)

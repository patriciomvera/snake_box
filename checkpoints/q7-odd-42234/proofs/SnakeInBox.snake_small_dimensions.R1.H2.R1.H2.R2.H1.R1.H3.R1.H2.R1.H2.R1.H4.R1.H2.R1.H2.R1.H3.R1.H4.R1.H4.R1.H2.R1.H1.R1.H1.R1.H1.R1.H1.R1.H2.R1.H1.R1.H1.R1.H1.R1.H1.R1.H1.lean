import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 1135028616763637916)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (lf 4228177943) (lf 132505178595529) (lf 1957999)) (node (node (lf 6644080675) (lf 102265856147496) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 999917878962176198) (lf 3080313))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 5838675991) (lf 3195205) (lf 5838675991) (lf 5838675991)) (lf 97318524526761) (lf 14698537163) (lf 128108474212521)) (node (node (lf 6241361941) (lf 3441009) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 14430150867) (lf 132507192058063)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 977398781112287384) (lf 68726792364093))) (node (node (node (lf 3422724115) (lf 3178785) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 1261025489527685140) (lf 3342675) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3959840803) (lf 14027432133) (lf 15973843114)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 1531274456545771540) (lf 1657386792662171728)) (node (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (lf 175925887369248) (lf 121510733439179) (lf 210015244632158))) (node (node (node (lf 7748434236364146507923) (lf 3522857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 128106595147973) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3490139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447603) (lf 14027448523) (lf 16980517101)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 8389107765) (lf 990909030104334484) (lf 141303419347121)) (node (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 945866985711370435) (lf 68725718605853) (lf 141304358969585)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 1867876) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 3506535) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463366166) (lf 131955422757064) (lf 69826572574799)) (node (node (lf 6644129827) (lf 119858042454056) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 999917328870719638) (lf 3080313))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 11745468587) (lf 138554572243056) (lf 11745468587) (lf 11745468587)) (lf 12027664488512367419458) (lf 1004422578034032798)) (node (node (lf 118207768879251) (lf 3227975) (lf 118207768879251) (lf 118207768879251)) (lf 97318457409704) (lf 5167996997) (lf 136904835670185)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 14698602707) (lf 17114718439)) (node (node (lf 10773132750418941878306) (lf 131953475846196) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139650796044462) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 3422773267) (lf 3178789) (lf 3422773267) (lf 3422773267)) (lf 7315234853) (lf 1035945575865450695) (lf 1603340847750594596)) (node (node (lf 84122774184073) (lf 3473749) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 15906480325) (lf 1941613)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 119311307530389) (lf 1657386792527724592)) (node (node (lf 1026919682631049378) (lf 117661166649416) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5570601027) (lf 122610245001371) (lf 1720444884026638398))) (node (node (node (lf 46731190509587) (lf 3260715) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 50031738724379) (lf 3211615) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995733) (lf 13893198023) (lf 15906676941)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 47834326425623) (lf 9445818464107210014896)) (node (node (lf 95668787273890) (lf 138552693194836) (lf 95668787273890) (lf 95668787273890)) (lf 55530236715075) (lf 12839492372788972978204) (lf 141304291852528)))) (node (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 2064508) (lf 128105521160357) (lf 128105521160357)) (lf 1026932878649893058) (lf 69825364418639)) (node (node (lf 954848893111279762) (lf 3350935) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 1486237360290627659) (lf 136904835915977)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 5704933443) (lf 13503521126143398363182)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 1040447) (lf 136903762043081) (lf 136904835801273))) (node (node (node (lf 148439304618014) (lf 3408153) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082649251) (lf 139654889193596) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 117657945956498) (lf 3490121) (lf 117657945956498) (lf 117657945956498)) (lf 1466419) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 14698569875) (lf 17114718383)) (node (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 4228358193) (lf 12765570287955625001034) (lf 141304224653501))) (node (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 40136939708425) (lf 130307766132901)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 5436465223) (lf 68727060930637)) (node (node (lf 86441664369572614550798358) (lf 3506557) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107771) (lf 121510599237829) (lf 132507192107185)) (node (node (lf 56627600613411) (lf 126457259802696) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 999920078253801626) (lf 141304358756543))) (node (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 128107132035269) (lf 1612349146650951718)) (node (node (lf 10404224882845128286226) (lf 3309923) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 16040714439) (lf 139104396091621)) (node (node (lf 88521357631641) (lf 1245208) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 1540278906820018198) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 121510733455517) (lf 3195139)))) (node (node (node (node (lf 13423018121) (lf 3326221) (lf 13423018121) (lf 13423018121)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 122610245099727)) (node (node (lf 1677910035) (lf 3473729) (lf 1677910035) (lf 1677910035)) (lf 62125695672361) (lf 13758980291) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (lf 136351858360472) (lf 5839151123) (lf 17114734831)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 119311307448473) (lf 136904768684216))) (node (node (node (lf 13825851550) (lf 3195163) (lf 13825851550) (lf 13825851550)) (lf 837765199746654370) (lf 127008023060679) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3178833) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 14027432139) (lf 16040960171)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 51132995624981) (lf 1974385)) (node (node (lf 125906229436579) (lf 1523770) (lf 125906229436579) (lf 125906229436579)) (lf 175926021685296) (lf 12765570287405265141786) (lf 140754468700348))) (node (node (node (lf 12013723795) (lf 3375401) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 1477224663142154248) (lf 129757943210148)) (node (node (lf 6789122479188201341064) (lf 3539287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136125476) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 990910679573217476) (lf 141303419363537)) (node (node (lf 56628003266595) (lf 139651399532616) (lf 56628003266595) (lf 56628003266595)) (lf 14161584323) (lf 51133398294605) (lf 140754602934462))) (node (node (node (lf 10182981059645553156114) (lf 3506485) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449600047) (lf 128106595131529) (lf 130857454854310)) (node (node (lf 102814874558611) (lf 3424613) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 119311441748167) (lf 203416228479026)) (node (node (lf 1333088032240467976) (lf 138552827412566) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 11953868503918762827842) (lf 139103053717661) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 131956025983066) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 1135028616360984732)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (lf 170428463464486) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 2886000675) (lf 109962437656616) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 999917878962176150) (lf 3080313))) (node (node (node (lf 147339658756124) (lf 3293455) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 5838659603) (lf 3227973) (lf 5838659603) (lf 5838659603)) (lf 132503030849709) (lf 14698504387) (lf 136905372803273)) (node (node (lf 6241624093) (lf 3457393) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 14698586323) (lf 132507192058031)) (node (node (lf 55528357437477) (lf 1474612) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 1117012018962530456) (lf 208915598770268))) (node (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 963883583378350274) (lf 55531981545509)) (node (node (lf 1261021641035644936) (lf 3375445) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840787) (lf 14832771277) (lf 130857723052202)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 1531270608053633044) (lf 1657386792662171696)) (node (node (lf 810742502202319010) (lf 138550948364346) (lf 810742502202319010) (lf 810742502202319010)) (lf 1597507) (lf 121510733373595) (lf 210015244632126))) (node (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 110514274869385) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 14027448519) (lf 16175177933)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 990910679573102740) (lf 141303419314385)) (node (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 68725718556749) (lf 141304224751857)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 1884262) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 1663051) (lf 136905372803303)) (node (node (lf 981886983818403986) (lf 3539303) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 1728595) (lf 69826572574767)) (node (node (lf 11208532131) (lf 1376296) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 119311441764553) (lf 141303956185305))) (node (node (node (lf 13691617436) (lf 3227925) (lf 13691617436) (lf 13691617436)) (node (lf 102815948431523) (lf 139654083887216) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106405347394) (lf 1144036915530088606)) (node (node (lf 118208171548823) (lf 3408201) (lf 118208171548823) (lf 118208171548823)) (lf 131953275027628) (lf 7315497035) (lf 9150666052579048063176)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 14430134467) (lf 16040911055)) (node (node (lf 10773348923201055662114) (lf 136351522422836) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139650796044446) (lf 52233044189211) (lf 1711436585126035516))) (node (node (node (lf 5570256915) (lf 3195173) (lf 5570256915) (lf 5570256915)) (lf 7315365933) (lf 1035945575865442498) (lf 1603336999258325028)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 15906611405) (lf 68727060930661)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 121510330785989) (lf 132507192107241)) (node (node (lf 1026919682631073957) (lf 119860189937736) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5033746499) (lf 120410684874907) (lf 1720444884026638398))) (node (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 119310502125705) (lf 1612349146651181126)) (node (node (lf 50029859659795) (lf 3318163) (lf 50029859659795) (lf 50029859659795)) (lf 99517816152213) (lf 14966972619) (lf 15906676909)) (node (node (lf 2214846489) (lf 116558433779736) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 126455112851618) (lf 139652204838996) (lf 126455112851618) (lf 126455112851618)) (lf 46734412128323) (lf 12839492372788570325020) (lf 141304157634800)))) (node (node (node (node (lf 145140366901257) (lf 3244301) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447385737) (lf 2080894) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276696404162) (lf 69825364418591)) (node (node (lf 954862087250813074) (lf 3375425) (lf 954862087250813074) (lf 954862087250813074)) (lf 3288719401) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3162479) (lf 1946378261) (lf 1946378261)) (lf 101716906541208) (lf 5704933395) (lf 13503584177088541343790)) (node (node (lf 12013854883) (lf 136350717116456) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 119311441666201) (lf 140754200363224))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (lf 11745452195) (lf 127007083520195) (lf 6778806339)) (node (node (lf 117658348617879) (lf 3162443) (lf 117658348617879) (lf 117658348617879)) (lf 434227) (lf 6241755205) (lf 9150666052579047833768)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 8043744303020015894674) (lf 140203773452495)) (node (node (lf 125905424130211) (lf 116560715481146) (lf 125905424130211) (lf 125905424130211)) (lf 4228358177) (lf 12765570287955625000986) (lf 141304224522429))) (node (node (node (lf 12013707411) (lf 3211559) (lf 12013707411) (lf 12013707411)) (lf 12684992683) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 119307280490633) (lf 3424599) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 6376005711) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 121510599237781) (lf 141303419363561)) (node (node (lf 3154452519) (lf 131954818023496) (lf 3154452519) (lf 3154452519)) (lf 97322144410151951708749891) (lf 990912328639266970) (lf 140203773386943))) (node (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 114912455598217) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 3342691) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 16040845519) (lf 132507057823949)) (node (node (lf 10805821596) (lf 125354526933016) (lf 10805821596) (lf 10805821596)) (lf 139100906021021) (lf 1540282755446259734) (lf 811091)) (node (node (lf 26940786663461) (lf 126458199326806) (lf 26940786663461) (lf 26940786663461)) (lf 55530505183301) (lf 139103053766861) (lf 3219847)))) (node (node (node (node (lf 13423149193) (lf 3162383) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (lf 7583703085) (lf 14698520779) (lf 132506789388457)) (node (node (lf 4093911069) (lf 3342703) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 6107586627) (lf 16175194319)) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 136903762026649) (lf 1153058409375531192))) (node (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 118211393151171) (lf 13060754226330580041762)) (node (node (lf 13745439023113) (lf 3211601) (lf 13745439023113) (lf 13745439023113)) (lf 483379) (lf 13758980293) (lf 15906463915)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 175926021685280) (lf 122610379350227) (lf 139104060407996))) (node (node (node (lf 14161207443) (lf 3408169) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 1477224663142137864) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3359067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125460) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 8117540287063797563540) (lf 141303419347177)) (node (node (lf 6912532515) (lf 117661971955796) (lf 6912532515) (lf 6912532515)) (lf 13624729795) (lf 68725718605909) (lf 140203706269886))) (node (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 128107668971721) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 122610110881991) (lf 1728691)) (node (node (lf 1333091880732508168) (lf 139652339056726) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 11953940561512800755778) (lf 1135028616763703500) (lf 3326211))))) (node (node (node (node (node (lf 141841429446674) (lf 3514795) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716705222823) (lf 138553095848026) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 1826911)) (node (node (lf 117110136283283) (lf 3506487) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464470) (lf 114912791199944) (lf 62129856897103)) (node (node (lf 3422871587) (lf 116559507521576) (lf 3422871587) (lf 3422871587)) (lf 516155) (lf 972895731106496662) (lf 3080313))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 5838725143) (lf 3342661) (lf 5838725143) (lf 5838725143)) (lf 132503030849705) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 14295916739) (lf 140203907735759)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 1117012018962432152) (lf 208915598770236))) (node (node (node (lf 3422740499) (lf 3244321) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 1035941177416278210) (lf 59930162274341)) (node (node (lf 1261025489527685128) (lf 3391829) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550840499) (lf 15906513101) (lf 15839346858)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 1026915284316102818) (lf 139650460008506) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4765294659) (lf 122610245066955) (lf 210015244501054))) (node (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 119311039013063) (lf 61029808365607)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 14966989007) (lf 16175177901)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 1761367) (lf 141303419314353)) (node (node (lf 127005338443943) (lf 131955623329876) (lf 127005338443943) (lf 127005338443943)) (lf 42336097181763) (lf 68725718556701) (lf 141304291885304)))) (node (node (node (node (lf 13020446866) (lf 3326217) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402121) (lf 1966192) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3440955) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 50033081294923) (lf 132506789404873)) (node (node (lf 981886983952621714) (lf 3178861) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280873) (lf 5839167571) (lf 69826438291535)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 516143) (lf 136903762043093) (lf 141303956185273))) (node (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 138555109113976) (lf 11611234467) (lf 11611234467)) (lf 12027736550504854511682) (lf 1144036915530023070)) (node (node (lf 118208171532435) (lf 3424585) (lf 118208171532435) (lf 118208171532435)) (lf 131953275027624) (lf 5436448837) (lf 9150666052579048063144)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 14430134419) (lf 16040911023)) (node (node (lf 10773348927599370608674) (lf 138550545711156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1144019321196232862) (lf 51133398278171) (lf 1711436585126035516))) (node (node (node (lf 82814444134824463330082835) (lf 3227941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307651620) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 101715094462601) (lf 3539285) (lf 101715094462601) (lf 101715094462601)) (lf 12550824083) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 121510330785941) (lf 141303419363565)) (node (node (lf 1368103) (lf 1638472) (lf 1368103) (lf 1368103)) (lf 5570617411) (lf 999920078253867210) (lf 141304358887647))) (node (node (node (lf 29139004497941) (lf 3457325) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 128106595147913) (lf 1612349146651181094)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 16040714443) (lf 16980484301)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 1540282755446358086) (lf 9445818464107209818288)) (node (node (lf 126455515512999) (lf 119861129461846) (lf 126455515512999) (lf 126455515512999)) (lf 55530505150531) (lf 121510733455565) (lf 3162371)))) (node (node (node (node (lf 110512261243017) (lf 3260685) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 126459138850916) (lf 101716705222793) (lf 101716705222793)) (lf 1026937276964839618) (lf 12913148743045081579550)) (node (node (lf 954862087519248530) (lf 3408193) (lf 954862087519248530) (lf 954862087519248530)) (lf 7583703087) (lf 13893214411) (lf 128108608430249)) (node (node (lf 4093878299) (lf 3211631) (lf 4093878299) (lf 4093878299)) (lf 136351858458792) (lf 6107619411) (lf 13503584176538181550126)) (node (node (lf 12013887651) (lf 138549740404776) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 136903762043033) (lf 140754200363192))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (lf 12550791339) (lf 118211393167559) (lf 6778806307)) (node (node (lf 117658348609682) (lf 3195211) (lf 117658348609682) (lf 117658348609682)) (lf 3959857203) (lf 7315497029) (lf 9150666052578913616040)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 1744981) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 117660227125306) (lf 99517413499043) (lf 99517413499043)) (lf 4228259873) (lf 12765570287955624935450) (lf 140754468831452))) (node (node (node (lf 14161191059) (lf 3227943) (lf 14161191059) (lf 14161191059)) (lf 15906218155) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 119309428007061) (lf 3473751) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 7449747535) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 119311307415701) (lf 132507192074449)) (node (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 999919527894007962) (lf 140754603065566))) (node (node (node (lf 10182836931263069331474) (lf 3424565) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228243495) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 3375461) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 10805821592) (lf 126454038577176) (lf 10805821592) (lf 10805821592)) (lf 139100905971885) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 26940786647049) (lf 131955757547606) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 139103053766813) (lf 3227907)))) (node (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (lf 7583703081) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 6241394717) (lf 3375473) (lf 6241394717) (lf 6241394717)) (lf 34638710399003) (lf 6107586579) (lf 16175194287)) (node (node (lf 55528088969251) (lf 116560312827956) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 136903761928345) (lf 1153058409375531192))) (node (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 127007486173379) (lf 1876069)) (node (node (lf 18143619768329) (lf 3244369) (lf 18143619768329) (lf 18143619768329)) (lf 417827) (lf 14832738507) (lf 16040681643)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969645944864) (lf 122610379350219) (lf 2089087))) (node (node (node (lf 12013756563) (lf 3424553) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 114912455614661) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 3391835) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387137825643986964) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 990910679573217428) (lf 132507057856721)) (node (node (lf 6912598055) (lf 119860995244116) (lf 6912598055) (lf 6912598055)) (lf 14161600707) (lf 51133398294557) (lf 141304359002361))) (node (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 119311039013001) (lf 127558852591782)) (node (node (lf 120409073885339) (lf 3506533) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 1513254010252525640) (lf 139104127590573)) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 122609976631495) (lf 1720498)) (node (node (lf 1333091880732491784) (lf 1785946) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 117111478853827) (lf 995415378645057692) (lf 3350935))))) (node (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 139652607492186) (lf 97318121824393) (lf 97318121824393)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (lf 170427658059798) (lf 131955422773452) (lf 62129856897071)) (node (node (lf 6644097059) (lf 117659019165736) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 999917878962077846) (lf 3080313))) (node (node (node (lf 1679517) (lf 3522835) (lf 1679517) (lf 1679517)) (node (lf 1342097980676988962) (lf 136355548954736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687948871) (lf 1144036915530088654)) (node (node (lf 87421443301523) (lf 3211591) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 1679437) (lf 132506789159081)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 14295916691) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 105015844126878) (lf 1117012018828214424) (lf 208915598639164))) (node (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 1035945575462789314) (lf 1603340847750594628)) (node (node (lf 1261025489527668744) (lf 3424597) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12148170915) (lf 14832738501) (lf 15973564586)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 1531274456545656852) (lf 1657386792661942320)) (node (node (lf 1026919682362613922) (lf 116561655005256) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5033730115) (lf 122610245066907) (lf 1720444884026638398))) (node (node (node (lf 46730922074131) (lf 3244331) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 128107132035271) (lf 56631493189671)) (node (node (lf 32437539397651) (lf 3162463) (lf 32437539397651) (lf 32437539397651)) (lf 103915996995749) (lf 16040730831) (lf 16980484325)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 52232641470535) (lf 9445818464107210014928)) (node (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 12839352759550854397980) (lf 141304291885296)))) (node (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 2031736) (lf 101716168319113) (lf 101716168319113)) (lf 954875284611965122) (lf 69825364451359)) (node (node (lf 810733705035423890) (lf 3522875) (lf 810733705035423890) (lf 810733705035423890)) (lf 8781505959783715651750) (lf 1486230763086635074) (lf 132506789404841)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 6107603027) (lf 69826438291503)) (node (node (lf 12013838499) (lf 126455112319016) (lf 12013838499) (lf 12013838499)) (lf 516127) (lf 119311441764505) (lf 141303956054201))) (node (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 12550774955) (lf 139654620758136) (lf 12550774955) (lf 12550774955)) (lf 113812943986883) (lf 1144036915261587614)) (node (node (lf 86871620378770) (lf 3457353) (lf 86871620378770) (lf 86871620378770)) (lf 131953275011240) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 14698569923) (lf 17114718415)) (node (node (lf 95119098552483) (lf 139650057355316) (lf 95119098552483) (lf 95119098552483)) (lf 139650795946142) (lf 52232909905947) (lf 141304224653533))) (node (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 119307280507017) (lf 3359063) (lf 119307280507017) (lf 119307280507017)) (lf 837768498751226002) (lf 1695823) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 117112149942421) (lf 132507192107217)) (node (node (lf 2751782947) (lf 125357748158536) (lf 2751782947) (lf 2751782947)) (lf 6644359235) (lf 999920078253867162) (lf 141304358887615))) (node (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 119311039013061) (lf 1612345298024710182)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 14966972615) (lf 16980484269)) (node (node (lf 1297054836638056472) (lf 119856968712216) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100906021045) (lf 1540282755446358038) (lf 9445818464106941382832)) (node (node (lf 126455515504802) (lf 1753174) (lf 126455515504802) (lf 126455515504802)) (lf 55531042021443) (lf 139103053766869) (lf 3187075)))) (node (node (node (node (lf 11275534473) (lf 3293453) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160329) (lf 131956697071716) (lf 128105521160329) (lf 128105521160329)) (lf 1026937276964864197) (lf 12913288357382577569822)) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (lf 136351858458776) (lf 5839151171) (lf 16175194343)) (node (node (lf 801734203301724323) (lf 139649252048936) (lf 801734203301724323) (lf 801734203301724323)) (lf 4228341807) (lf 136903762026697) (lf 140754200232120))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (lf 12550758563) (lf 127007486189767) (lf 6913024067)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 7315628109) (lf 16040960203)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 51132995625029) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (lf 4094042145) (lf 12765561280206010400794) (lf 140754468831420))) (node (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 1477220814650114056) (lf 129757943210180)) (node (node (lf 119307817394313) (lf 3490135) (lf 119307817394313) (lf 119307817394313)) (lf 29140480991253) (lf 6375989323) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 6912548903) (lf 138551887888456) (lf 6912548903) (lf 6912548903)) (lf 13624713411) (lf 1810525) (lf 140754603065534))) (node (node (node (lf 10182981046451145187346) (lf 3473717) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449468967) (lf 119310502109321) (lf 130857454854342)) (node (node (lf 120407194837147) (lf 3391845) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 1712209) (lf 139104396091597)) (node (node (lf 10805805208) (lf 131951596797976) (lf 10805805208) (lf 10805805208)) (lf 139100905971869) (lf 122610110882003) (lf 679987)) (node (node (lf 1333091880732508196) (lf 136353804124246) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 55531042086981) (lf 139103053717709) (lf 3285391)))) (node (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 131956831289446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3490115) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914795126824) (lf 13893198019) (lf 136904835899561)) (node (node (lf 4093878293) (lf 3408241) (lf 4093878293) (lf 4093878293)) (lf 94902964506261946789871642) (lf 102157552558725185994768402) (lf 140203907735783)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 1117012018962530504) (lf 2072701))) (node (node (node (lf 1812111379) (lf 3522847) (lf 1812111379) (lf 1812111379)) (lf 7315234859) (lf 127008023044291) (lf 59930162520133)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 15906480331) (lf 15973843146)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 1531274456545771588) (lf 62129722499121)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (lf 175926021586976) (lf 122610379350171) (lf 69826438225983))) (node (node (node (lf 14161240211) (lf 3457321) (lf 14161240211) (lf 14161240211)) (lf 15906218149) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 3440987) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387141674136010772) (lf 7449862223) (lf 16175177957)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 972894631594852500) (lf 141303419347153)) (node (node (lf 10847144907794660253730) (lf 1736788) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14161633475) (lf 68725718605901) (lf 141304359002353))) (node (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (lf 3422871575) (lf 1513271052884099148) (lf 9298240007367613317292)) (node (node (lf 3422855203) (lf 98967321215016) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 122609976533143) (lf 2039929)) (node (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 125907571876035) (lf 1135028616763703452) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10642b84c45814215c2621c24704820f02620c2b3060930fe03682da96cf01c45b34c3d86960eea61dc55305f530e615a834b05b130de0cc86c915a530d634a8676901f203c0114c33948624e2618c50d185f01c42a04c2d87ea191a532cb270c8d1fbe3f78a649857108c2b64c298f0201c449f8b290a81309e1b087a6984b01c416d4c2387ea191c47d853e96c314a45b04c2180621c4441188eb12311f1e1c587c69167250c459437d87ae12ec20a437b86fa00941bd4c1f8a46173a60ec7b90f6e17e45c54c1b80b202ba60cc4c50982195a60bc723182b079c33c4c13956e12925fbc44117ed3046263840e981f002c21f8c0d8cee302e33e872303d130264e6859113dd301e2638414980b1c8c3b74c038b0611942c44a758bea29d2600c4370ced2ffe38b867697fb1a3433c4bfb83c2087a5fcc8010f0122be49288ae97ef1c8433b4bf58d92195a5f9c52317e30b143be4bef84ba00aa5f6c3910f852fae0e6867897d30c3c3cb4be7861e1e525f2c7a317c72c444a34be18b2a1e625efc70316612f7638c8abc90e71ffc4398adc97b72c6416f4bd992ae23d25ebc29d07220ee25eac3910f892f4e573856c97a324ec4694bcf951615b25e6c957119d2f2e56c88f497931b843da4bc7884619aa5e2c6c9178708943604bc18a461df25dfc1bf0d361b7c32c4b9189a62e42473c94311cd209647687fd80621ff44124bbd86ae0c8a5ddc3d508892ee61b787ba976f04141a34861900e21825dac70d0f81217649d885c97672eac3d34bb1964e2b525d7c6c90f492eb6205865697171bdc5c54bab948221d25d4ca41118d2e9e3818ba58c6219aa5d1c6310cdd2e8631887030cd92e7e3118b9d8e661f525cdc4390ced2e66144803894f329e44aa4b978d161e4a5cacb8f11292e4e402893f0f092e4626a87c0971f252c4394b8d96561f0247bc94b11ed2e2e37c802a9713296c42c483391de20ca5c3c7030f852e065c08782970b1a8c3c94b8390fa255c4494801900224e241bc943106d2e0649c893b112d2dfe3548b1c96fb05941d74b7b8f8a137c3e14b79858a0d0240ec03101e6207441cc94510712dde3658ad2913322644384b758946174a5b9c78516261f125b8c56d09ba1f0244cc80912aa1f1242fc36f0681200e42f83b9100622625b7c1bf0d4219625b6c72f0fa92dae49e89070cd92da6206802a96cf14342a14b6586a21e9a5b1c80310bd2d8630c8b5f894217525aec4010ab12d6e37e802a96b31c7c3eb4b578f0e1e9c5aac93716a7252c4a44b518ffe25243d34b4f962221c25a6c58d0f312d2e2c68796969321cc3ff885b03f12d1e55c8954968b296c4384b438c0a160a5a0c61d0b112cfe1818b3d95ea21f259dcaad05b12ce638c87d4966f128c2ea487b900e21ea59ac72700712cce2a188c5965e2312598c80912aa1f0a597c7ff165b24dc3c24b2b96261e12594c80511952c9e2a188fb91f624944644b2591962c8e4778878964322ac58fc94b11892c7618687989637192c58cca9510ed2c5e3818789162b1f0c589c9351623255c4aa4b0f883219f2586c66b16172b6449a4b098c962c1e5578786960b24e449d89209607186c2c447f78fee03ca580c4210cd52bfe318864a95fb1fbc431822690ab24cc42a4afb86960c8257cc7170cf12bde19088899012222257ac80915e724d43c34af188722b82577c6850f2522c640288b095db1b9c3db4aeb8b2e1e4a574c4270ada137c3354ae791a624ec4ad4ae5887219f2571c81f115324cc45447f380621fcc40e48658a2a181c213856c8fe71fcc432822695c314842c58584955b1e1c434caad10e51fde41e87f710d2089a56fc4390d2219f256ec2b506ae0b6256dc2b303ae0b74337887115b3255c4804ad7898e00aa56ac3f50c952b4e318864895a304dc30084bd09961b1255bc4bd156d2b3e290858d0b052b36159895512b6202440088711126220416d83bb01720c1237ac65b0cb2132437a802a9597196c32c84c9081d2b262788abe958f1cd42788038958b08dc3634ac383c61a4c33e4ac18e2e1b1a55fc28d00712af63f087d4957712fc2e94ab992ae216255bc4bf0f692ad63bd83330b9d2ace1d283a300712ac639287df0fa92abe47b8aad929624da555c0a501462922554c97100e2268a553c883120f24944834aa580c61502551c2d91543066432e4a9f80b21df254ec3a50c4a1f6a54dc5270ef92a663ee8a0e952f04142e74a95900623ea549c0a106092a461fa853e951f075c1814a8d92e20284038856f0a822a2e53c88ce95130cf43be4a8788462732542c53f13bd2a0e19b877c95031ffc43982da94ff1c643eb4a7d8ffe23142a04a7b80d6150253cc809118529de32e86570d3e070a52fc005034e297a53ac5f3005529ce1b98a5694e31b04363826114df12fc0154a6d8fba1f62535c7310d8129a640e881180461fcc4084a678fde01ac532c7ed0009298e25186c494c3001452fc0230fda250c4074a5d926a296e4ab887c94b3206c4a188b894af1bbc376802a94ab128430f85cc94a70e643e14a518d96293e1b087a4949b10e42c04a4b893a0f82524c1db03ba291e00280310fe2251440e4a45903a00c2521c7a3148320044a64a3f924e255c49a4a3d87ae1afa51dc1e30cf928e6202855e946f06c417c4a358116157a519c1270055) (q (ReplayFast.packedGroup 6 0x37c43c24b0f839a2c3a6fcc6bb0ba537de16c8875927621d26fac1bd0cb137ce37486bf0976195a6f8c949126d37be09583409bdb057c1a04deb8a2a276a6f4c6e30dca00aa6f3ca570f6d3796117833e9037206c0184de3884636526f0c4c70cb9377e12482d89bbb09e413b83029bb708bc1314dd982420b6a40bc02311d6205a6ebc6091bab14542b64dd38d9219726e8c2b301420c1c64285729b9f2d4c4684dcd8c6227823f8c7f10009372e11a828e914724cc4514dc9846a0cfa6e3c77718e522864a288a09b8b1aa43ca479b8d5216743cd4dc380a2049c04a4dc1831a07226dfc01501b136f639486789b77064c0c8833e9b7300542ce80e09b6f02844b54db595ce31ca4a4c94b12921e926d9c59d0f3136c639487da9b5f1c0433b4dad83b618e43364a5994b200c26d5c237067d36a621885849b4f0d246d2c19905b134561668d149b4710c42c04da18c361f6a6cacd950cd5367e34f879499731b2c6c94901997224026cec6a91931366e35487989b33127c1f04d978a2a27726cac7730ae1364e3a187a516a6247a6c8c4090cad363e1a3833f025229c26c6c72913c5362e324864d0c660fe2482c93b120a19b26c4c2bb07320c8a6c3c5230bde1ee460f8d858b9a09840948ab70055360e21b867c875705840b28ace87530eac01983a89b03108c3c08c790ae535fe1d086130f8925564aa8a529afb1dd469787c29af7241449d895b0f8535e64c58a0d142626e46bbc29d07160ee26bac44309c613c43b54d738bf217dc0154d718422083c2444d6f89a215b26b6c02700520de2585c783161619ba6b5c2f905ea04cc0484d69898a1412611c631184529fe3f08a7e9acf0aec6b2c3850605358e3528c60925324a43bc4d6183661962590cb2108ad351e0eb8d470cd5357e2bd8d5b973219fa636cd5b0fc21c643eb8ab318d9357639383a30fad356e3118ab09ab30a94393876e9523143c5484b858b222e126aac25906f131b63f087d50fae188c3128c6d0f2616441d3827f0ed21dbc37b850498db1f843eb87d50c4618943518d55074e09fc6364d578a4216342ae4d558eba141426187b49a9f06946a78ca49aa705842c44d518252174a40dc9431035353e58c82d8979719ac5e5864699071de4641856c9a9b1fac3ea49139286244a6a5c3830fb5352615a82d891f714fc47d864a9a1b34342b64d47954e0c0a6a2c7dd0fa9350e3f087929a830a743a44d3f8bae2d924a8c2f10cb520165b28071100a254269ec5c10ef9231e49d88c70a7d34de3658d369a772ea429f4d399276231a69bc3f50a7e290e52188c69a6b25343d14d338fba336a47cc93b11f134be697895c95b7069456d48ad927622b2668c58b19a134c64a688810609221e44e8886961b1e043188b0c9a5f241c3354d2d812e1622695c05d020d34a6004843f015e1622693c5290ef934961b082da9a4718c43658c2c9a431c043604d1f87ea151a68ec2b10ef9346e38189398f0224e449d8d1992b62fb268bc6cb0ffd345602b83409a271f7c38f87d49a23108c687c56d0cd6343648388d495eb2bd44804d0b974e32343e24d0991a62532683c7170ed5341634981e30cf1340e4a58949184d3406342867899ff2cbc5b248d39276234c2b64cfd887e1602491c925124533ee164877c99f31a645d64cf78a421602591c1bf0d12196a465c8cb16460b6a67ac3f519e7231429f4cf188462e92677c703084633b65e987c099d702846398391190a0c12674c36f15d914ce003800b0a65339e1828a5b11853396344865686030c043384ce38eea0c0a670c30515560c0a40fc81f0061337e211857099bb1a0c32b4cdb8e521f5266cc6f118b5335e3ef8b3899ab1c043b64cd3967a0c12668c5211499333e3bd84a314c60cf42ea4ccd846e0d1a665c6cb0c8d332638c87ea998f14546394cc58a161df25d9cbb305b1330e364865899830cc43624cbf8a4a1df23ffc7ff12921e8a55cc77903f22ae44934cbd8e061f02619c7830d9630ca65dcad9128d25563a089551973255c48e4cb78e6e1afa65ac08b01c532ce5f187a699631e8c5f187c0995f30cc3c14b2f965e2522656c2b305b1329e0318ca69957021417d4ca9862a022c18c4ca787c6157a652c1a515a52f665ec887c994716545f44ca183e61d0a64fc6c90c8d327656c88c295c710a45718030993710e43488591090d32662c88798992f01c416e4c9583ae19b2649c39117aa32461818c8f92b6220649d8880991b256c645c93b120932260d282d916322b52643c8c50a812026404895517a9321646b88ef1109320e468894b12512a2e286842307ea15b4545853e99030d243d34805900a232c62f4bcf979e317a63fc1a505bd31f614e81fa98f71ca43eb4c718a1a31c263ccbcd126931de46b80a1070a0aec4028885060931d64628c5e98e702842b74c718ade2e4e5c988d698df230c0508809119e15ba632cc6505b531b6370876c98d70a743a14c6986920b62633c50d0a7d31965e6887098c71c043ea4c61861a1e5262fc50d0a8131765838648947f1de451f878698b71f7c3db4c598fbe1ed244dc3bb100f201c44d4c5785760c12520ca4111f131561f9864698a7145c3f74c518142313e1c28304989b1b243dd4c4b83ae19ba624c68b0fc61e52417c87d12ae20ba3f8c9450fe129a65348030988f) (ReplayFast.packedGroup 6 0x277c4c58ee71412143c6d34ef18c6e3bbe31c8a469b4f0ad43c28937163e14fc1f186e715da369c32e4eed8bae1e1418d8941100e3bb2773c50f056a06943c18937163e2e3c46b835305ba18cc31a807300d61fbc4078e778bb239c240ccecb13be27f4287898b1422206418d8e7714123a2c4b880711dce21e45c78b29112a15042eb8eec9dcf0ad47734e8b8b2a1e4c342869714163a2c5064e7793160ad418d892d10e221e45c78823165222543188a0b1dda175c61789710b2a2e5c73b4eed8f721ed41a486e11af13bae34286971dd3282c3818a0c9dcf0b6c1a48aec9dcb1b9c32e4353856a0d4a29dc2dd0ee614ec3254ee38e06294a770cb4512593b7e28885130fdd3b2e7658a111412268c15a898b14260c6c1c5892d069621c45c788891622225419087c31af2089438086e10d813b763028097159d3b6e28e87f49db317e452b4ed78db6008c4884ed58b1a1e4a769c1a5194f23dc5c7864b194e0b72768c51b11ad3b3e0ea81d1148d3b361a582da9d97304c5084ec98cb6195c763c25f03853b1660c850486a70d4c761c1a105b1304e3738c131d6335cc3da4e77869635e2609c6fd0f6e0974129865d0d821b1420284ed1825206673b88191422284c7588e69141e1e0449a8b110f821c0437386bf1d831ed475fc7b7156e3ada758ca1313de39a47588eb89d7b0f8c75dc1990cb53ae637387b50f6e195c2638eb7826e17f275ac00b03162b2a758c69d0d0a1a5c75889dd1396280c500850d19dd3ace57387c09d631a7434286970a2a28345058eab99de273240cce7710323aac5084eaf900e2582756ce3b0732075c7564eab94263aac4d14ead991e399a755ce6906360e2c1a587c512b6258443a88071a9235e40cc8ea98de23a7a753c29d07713a960798077105620ea751c39906093a8627884429d3f1a5c32c4e9d8d0a19da40cce771cd220645168e6b146120664d1863d1cd20ad474e8a2f132e27ec50385150f0a24dc49a8b8f11ae2f342b6856f079e0d2c61c82db0332066c01e87f910321b9c211865d0816276274ece691d0a38ea74dc525080a0f8274cc39d073629a274bcaad12593a5634587949d271fd443382269d2303bc5304e8f808616e2746c6910f2531a663487b69d170d2c744c29d11dd3a1e1fd8005114936363188d8c9d0b256c4008e169d071e144fb4e81856a235a737ce6f01e139fe3fa883a9cfb0fbc2154e779346282473b898a9cf738ec73cc8d712b139de7348899142539d62eb86c90f6939ce15a877910f624b2738c3f70a7d22661c58899125939be41c8a449cdb14542b74e6b8f0a24d45888e3a925b0d2c4964e69942627f430489ee9ccf0aec1814e6584521b0a731c6231cc3189401c4e5f89ca13bc2434e5d870a396e1a883b89cb308dc6c74e5788de11d43b54e55814215ca729c01103f93946206865c9c9f0a1c14581969c9b079c3404e4b846e37a43604e499bd21afa723c03709d6391636388f30471390e34686769c8313bc27583e08167058c0594e3f89de112a71ec15f020d38be4a28e2e9c770e643e24e398c4e13cc316803302c61cdc33985849c6f13cc39b862b806618ba313c62b006a189a71ac7530eb61afa719c2c70ef938c617b82fd058e0712717c523080a128c2b086bf11e6174c3748a329c5b02844b74e2b8016065425286c69c47388c4dc4e299c4e18042ac4e278abe04d42ac4e2585922a6a4a2c5ed1289388e3d283571345388612786c09c3f0f5c2008d289287001c16489429c3b309c3d186cb1349386e33c868108d21ad270cc3570d96252c709cbab0f49384631881d711ae19bc2b4c569060d34a635f88f30dfd2e0e36089578cba23c60c688f09297069456e49458b7a17c4479802a9287021449dc2f905ee09740e249338a46128c24d85bd08221562498c597125f1a443cc492d856a069416c492b870a0ee2494c523080a249e25183e0924b165c48bc69d0f3123ce35f82550d8d23c612881c291df0aec1c281d7060623ae5c183b891c3068c56948dd8566384a46dc52b1a51224613d8e1080472244011400591220012406c891101900c647580308ff323ac3fc4815922e20523fdc9170ff51fd649987f4909b24cc426482b926620aa45ac9451169212e4a2884a90c7250c431485192862142413c93b104d235e4a589289183252c46e488b9296222a411c957104522764ab88da82a322740a8404d913a0132447c89d111d20d644e883487a723bc1e9489f91de2382436c8ef11ad0936492824c8ef324c43bc483f925e1de2413c92b0ef1208e4938778904324b43bc463b91e618ea40cc8f10c75147e460851e87a7227c1e9424d90da09320a8c83f02a10136413804c8063208c0184815904200c2011c8190045204e40980228ff7205401140058ff600123fcc7f900091fd63fa8004979718c45e54e178f0a283a585c63116151e6e188879a9b071a1c6c14db9862236e242fc2c510bd385634e8c989b8309446e048cf8d3e1e6243ec0a10f0a24d44ab887d119e19fe1848305039a1ddc623867e8fdb18c431b8639000a06ac3f689431091384e3ba82bd03521922708c24f0555383e09b86031c1b00a41c04e0b89421732704c4a10d89381e22086809c0b128435f4e038ed2139c3b84e01889e1d026ffc4a10e561afa6fec4a109e937ee29485809be3))) (q (q (ReplayFast.packedGroup 6 0x3dfe28b856c9efb2d4c5a14f7b85321b4c3a14f79921e1b627bbc58d1eeb1a143cc4f7381be038409681729ee314342b64f6f8d222e6a497c59d125d3db635f87af0b9929362c88a4c9ed70e2c753c34b1d4d3d9e2cb8f3e9e5b355c78a8c1e9d0b3d9c2e6431d90320c743cf87e499a71a64626c6df0cad0c76742831c987f197452ec8f10d890f9634186f10cb10c7615a831d1422262c5078e3b0c0a0f944b88a5d1cd2163c1c585210b06025c6694a5d856a18145088785126e222c29185ef0b9e039452e43e58c0a283c62689fd1cd21834307839914a60f944348a0a87cb148450782b519a2273400887851e5a24dc49e8935171e22bc52d8c3f1bba0c141818a45012e02640e788110b121fc420c83e508ad34b61128320989b02dc50782b50a4617bc2e78f150aba15841f18785126e24f449a88f7115e296c6268a09081627342d2801108ae10641cc8d2d060931367768ecb069231327b4c8c10b713d9e0af85d29ecb20544234f5b89161afa78ac12700a2023a773c1270ac1361e445889494bb0e2c7af486983ae1e0c52e8e6686ab0ad41aa431d9422283c71d89df13160ad46c389fd0c1a183c7738a0910d23cb43c2831d126e17642d5888b10223d6c5228f150f853d8e3438b9a863b143c3c28937163e2e3c460853f07c61b9c32e819911e2352436286c109161c042db831d0f85361e4ef85a910d21e1449b8b8f11160e2c3e18b7b06960ad416d8323064201ac0a48d869bb31b9c3dd435586aa37627b0c4b710213d7e1a58322987f0ad41aa8c3e90d31e144348efe903320644d14f5d86b21e9411f83209eb70e741cd8a449eb31b5c4704ea385763a8a7aac08302712cfe0eb8b3e9e6712e42824e8b85762d0a40cca1313163a2c15a881906ae27f41c58f3310e221ec4448b1112a60c8c3e285ab184d3cce1c58f551e66277c15a83571a920d4c16d894b0332066c0318a091eae251c58887c30f8a3bac76a8e689eaf27f415a83570636388c61386c9096e175c2f088131aae39a44f787c50a2a256c4ac882711160c8c32c80ef0d0a1fd431b8a0a9e6727f415a83570bb6309c4a6894710ea2c4416d894b0f8a01c45048f331cd13d564fe8a0f165e0d5c15a8c270f0a24dc49a888b16220c8c2d587c491a7108c4694f538a42157a7a8c13101c53d3e5f187c49d173a2c5094f4d828a010c0794f4584e2089a745ce8b0b5220644c5838b103b0ad41ab8f45141e2bdc4a6894710ea222458882db06461f0c3e28b7b022600fc79a814910392bde15a8357184e1e9425b8af70bce045c09083231e970b6c43a888c8bcf179c471c7fb11c53d165978357056a309c3d28f451e9304847a3caad05b53d1625b85e711ca3cb40114af7856a2bda7a1c17d047a089a7a0c03d0a3215ba79fc40b0ab13cf66a483531e77066c5304f398a32010c2b74f37880a1562797c2b506a60b6c3fd803f107a03ca796caad06a53a2e50988190716262c7978f2d056a0d5c79b87c512b6256443a8bd116a6222c16d894b184e0c8c0388539141205144b8856f1d1627ba79bc2b506ae0524309832313de223443a82db129601c45048f339d1625c2796cf2f131616a479982b506ae3cd479687c29e6b0ad41ab870b0e1e09cc5068a0b06421a2c446888f10ea254c6a4894b0f4a06646618a089e67262c2d482b506ae3cc45bd8f2d92b6256443a8b5311163bfc1a98c270646178c7968837101d3cc615a8357102a206c41e8f31184e1e942f185e5101e2bde1a9823f15ee21c2798c2b5129a251c43a88891e5a0c8a797c2b506ae385c49b893516a6222c58887a506421f0c3648d21844a3482796c2b51dfe0b6c03580f294f7144c53d4f2b920e2082794c63119112dc63088b709e4f13742b64f258c222f4c5da43eb90360fac52248199032268a791c9a90e06269a789c06f018d3aa63dc87b70dfa29d26c2c68d17350fae40783eb0fe1226e31a86330fe1206640c831b1426284444d89df0a4617bc6a88d85141e1814735489b9426262c2d4831b07160d2c44d8841125a352450481991e261f0c4b088071d5235e2789ceeb1e3921061a5838b056a21c443c8b8f11122c44594889506460c843e187c507760ee40a4827309be044414b881b148a1ff4420880f107223b40b780f30c2a01c428c8c5f0966150a44dca0f1656262c5098a0f07160d2c7768a0906361f0c3e28e171136250437888071af1226e26f834b0f0a3c4c4a0814311353c8628885130fe13c7e0c88238968721fc4ac83050f8a025c5a14f1d8dce1962786c59d1e193c6e28689fa9e3303942e74f1784da09dc0fb4f138b523c4a78ac27306513c4e3c28937171e3bfc44582b50f6e1ed41a485d706460c846c38f118a2601ac64343eb8a220fac29f4f0f87ea1932746c5911d193c3634e87929e171b9c3da4f098b3a3a32783c59109113c1611686c09e0714342b74f018a1a209a77fc2b506aa3bf603982da9df700440fd4ec78cb6195c0c58ec69df31b7c7794ef78dd6197277ac01108b53bce34186589ddb06945568d489d9706943264da794521c0c5114d8784e620726c2c7b90f6a36142e74d518bde1ed437385ef0f721ed413085231b0e3544099802b156e174c0288e3c9aa3098429185ef0aba15842cb84c9082200ac1eb8d509033268c7658a111032283c5568eed13fa) (ReplayFast.packedGroup 6 0x42162f187a2a10709bc40d5081910e0c1a5b5c1d716d61e0a83fc6050fb541f60388ecca0f7143c2a0411b877e046c1dc5079895a12bc6335077a0ea0eec08e811918bd41d6091811f18bd41ce2c98582a0e30cc411c506f852a37743a14ced8c2233b2836c3510f4941ae1ab8df0a0d301ac16d5067834e0d7416c5065873e37743e15063846a1b02830c391060518fe5a9863f0f45417e38b8d848c7f2c7c46b863f0a7d41760d28c5ca0b705940af8342a0b32cac5ea4b8197020eea82bcedf109206a266ac63103ae399c43f888311ee2d8c45789070c8e07ec22d866d0d920a4427b8cd4a0ab038c06f80ab02e5414e31986350fdd414610f822304fa0aaa592c3f515aa0b743b98b24a09f1654826c3110f2d412e14e81f6a093075c0fb5047983600d4222504586c21eb2821c7730a854106319863514c1384e70982daa07f25343d2503d853a24aa81dc677207319f439681e8a06f108c41f886d188940d644585cf01ca3622632c50d00e2319463950338c122f52804c34b201140c607180df02aa05ca817c6e10d7d40b63488442a0570fdc1f78a60a053208c4a350278e563912812c4eb0ba5408e0ae83a6a04305640b9501f8dae0d8c3d6501d8dd61ba4015501b83ae18dc18380a30fe94066187901781160bda41ac1d70142108c0088c4511aa23645b18835110e07ec06283b5061140561ee84e30895404e2128427148d40461ba837700552b5e3db87b506ea0ddc56b500f8f6e1ed432c813717dd40364438778a01703f42e950098a1a01c44658542a00f0f542254a81950221fa802c34104a60d1a801c2b306c2353a800c3511d113ffe3a08b050f053ff60df86589ff70d840d28ff29ff30e441598d31149d3d5e27e8f5711753fde1b2816d07813fd63d287a306ca0d8c2578fae9fe723e443a8ff18c923fbe3ba82d89f6b0fd42878e019f6a191a650c6eb0dd20bd417c81330055297e0cf8a5e923b0d9c36b87a4920318d415b88d6889f1b2c3188703123a1f0c227866b1206322c5a989210f4a0ec43a1444f8e0624743e189010f8218c4365844f1242247c47c8b5315a6191c3d187a50966048c1238fee889f1c0c48e87c109b6113c3e18901029e18c43658741103622e46508647152a253c3d184af09f9328626d84ad09f9247638186310d96256c4ac895d11f2322c5a9892315a6191c5d08ca10f461e94123817b0966048c40b884f149e06a2227c7030c621b2c22787c112b6257447c89231c02191a227c44f0e0618c43658921123e247447c8b5316222b4c32387a30f4a1f0c12383f3024624047f7c8111fcd113e38186310d961d043a184fb089e191c47a8a951622253c3e187a30f4a24047f3812304862042480c7030d9609d41358ba112021d0a7f6ca5b10460c141818637013202745244feb8c461ccc3ed4fe982b602ba7f3c4db029e29127f2c30504ea0c1a20dc517083615c2032c06505720b6a5b4c55d0abe04dc5b44fe3802a121257bc40715ed3f863068bb49fbf16142778bba9fbb13c45dd4cdd881a33727edc60913e13f6628785b29faf013c0474fd59e860c827e9c0711e8d33b6384841f19d93f460c081aa96632cc44a34cc38332330a7e7c06b0fe93f3636587409a430c8469087c29f9712dc7bcc8171ef13f262ef85e11d313f1e4a3889d0b613f1644789529f872ca441f4fc1852a0ee27dfc46107aa1042412c8250c293ef673c87c29f770f6c27484429f73322c5e88fa0964b2c942a14fb78846271a7daca9510413ece0d281f887370e6c38587c296b71bec5ad4fb187e21152405c80b00253ebe27e8fad804622fa533ca67101d3eae1fb86cd1d9518ee002863a9f53201c7534fa7925a27fa7d2c0710a853e8e3c18a2c9f43108c7cfc66b0ee615b27cec68b0f313e6e36887a29f330d647cbc6d30f4932865d086cb19422b4a7cac3e318cd3e4e136827703f53e4612487a49e6b3cd44d14f8f8d9a1d227c6c1d71ccd074631c81d10cd93dfe2ac8f6587ae12ec2084f57914220440d18d8a9e97173c78a85609e6b07d45094f31884611526f0cde10cba19643a98699147a103a797c50f0a7d3bfe0318f469d3f106c7bf4af78a42162c2ac48418c62289240ec58f0ab9206613581fa8fe7148c2f7855c863b162c2ae41f5856a206418e898b0fe628441ab8f8d071607d44ef881d0f8a2dec3e18f351e6221044a6894712a621d444488071dfe0c8c1dd814911333d940b7484186ae309c3d285db0d9221044968add1412066474f481d86ae0ad44ad895912c221d45a9888b100e3bfc61383230776176c2f1813d1e5d07d61c58357056a14d444c86051f0620742d48e690b1a33dc7a58419184e25344a98875115a201c49682db15ba0ee4504806303ea157c1f1840b08ae273244cc53507160d5c15a87c51132256c4ac8a0910ea2d4c16d8add06a62bdc0318199033616a47ab4f8d90320c743f987e69e630d5c15a8c2510e221ec44489530646309c0a485db1e6106260c482269e970ad42eb85ab1aae0c8c0318f4a9f1721d416d4d798b3a245a3f9c98b056a0c6c3f1838b069635e444b8895112621d44458b1106a6352419183210f8a2dec3e1819b029209cc3f94f8996a621fa7c3c6590cba1a742074bab9756309a7c2cbab05b53e0e29085231cd134be38684211a5e2ed27c0c40b0abd)) (q (ReplayFast.packedGroup 6 0x24dc5a98a4ea47b022c91dc30b05f148e64048946a46f0d5c3d252358b3648ce1888798a4630b343be522f87224512916c1930ef915a62b48c72a1034204485522b86a241b4875903ca45306947658b191a91489e0c681c4a44b16642ae522380c60bf2910c2370d81487e04582fa960714a45814ffb86c23fec81f50038d96400a135c3bb078209ac14f521d87ba112a90dc007031635aa90cc2b3060d485e31a817b0c91246e48d8714a42b018c8454bfd8e3e2ff2909c70f0f8609d490152118ac615742928410a41f0acc549520d8012023a3e4cc8d0f91482e65987c2a4131a4433b52078b363e72902c243053d480e318866ca4030d240cc82f4a3ff062c0e251fd8d9e203a8fdc3910c62075c6bd866c920b075c48251f987b611128fbc52d0ef947d63f18bc8a3e714348c5856ca3e31b2455051ef823a0eea8f6c5150c1230aa8f5c105183d47a62f085df1021387e2028e1ea3cf1f140a5856ea3cb0d948f1c5e50f4d47862f183f10a7d477e85a8bd4a3bb03945bc5133852a44ca8edc6d305361d0a462c8c518cd476632b865d04221aca8ebc6c90d7d47563428794a3a718fc1fd51d18a5e1df28e7c70b073e1f0a8e6d14d0775472e3fe88ed0c2d47261b186d31be1471e04f86130add3c9e26f8f2696e32f345888b70952f14c454b51c583720bea8e1c3930e1e1f0a8c0c95b12b234e45a991810a7d2fd61f18bf497532ea486451c1956a1df28dfc77b0a5a024417d51bd853a394a8ddc363077146e626984df0e8146de1c88a92a36b128c2e651b3853a0f028d8c5330ef946be1ec877ca35b0fd458451ab8576313a8d4c2450771469e364873d0f760d241dc51a5820a0d128d1c82b00e946861ab82da98f331e43c0519f80fe16928cbc6cb232d46762ed87a2a337322c3354d118a1a34428ccc1050ba5465e3239195952a253c3d1519391ae21fc54951918a2a39e487f518f9b7607a202dc05b153d4636286908ea31710645ff5189857a073c83051878a4a3cda8c2c4430ced460e07180e1009e02d28c0c3e317ea1e8a8bfc08b0ab945f6325877505b945ee2439007091145e622583db0d7d45de37484030d7e13c41f0517586de0b1419f45698eee15a26c3c13518220024048492b870a0aec4958d87064145ce11b86c4a2d70be417a813322d545c616282f522df0dac1b6802aa2db0b1c17c82f50cb2196c09984c922d70984015491b8ffa246a8b4c3a30e621f6a8b3c693163945963d187a70da20d6c4074f9f95b22f347cf5163861a0c3c00b495f8c821b6244fc89f12bd4586290858d0ab13b6e26581370055146e28d8edaa2bf0b1480b515d86e21eda737c5b90b62051c08b8e6ea2b71ee43da83731715456652b83770f71455e347915583ca19e28a9c6d518a945466688af1229f058c057514d8f862dec87b826d1489452e6b289c2a29319047f75147810a023408450258a46409460f50878566421a8a2c2b30605405624490150909450e02a8092a28304cc047513fa2760c0c18281d7014225d289ec97f134e26a47448998a27727cc7c689b4a27311d46084a6587ea299289bc2f900aa35aa89ac791043144ce14d8a68a26304dc0958342a25f1324208512d8c121f02895c4bb094941c61299070a253096415551278252041a892c2530d89448e1288238a24304ac084511d85662cea675c2f705f60c340e24a5f8a1a33aa248c3f707de297a1e9cae9084a12441e951198c6244640ce911b2239447e2b884db0add067656988e1033944767678a4503ee0914408511b83aa3c5c3365119834606760ce8a60a22f067c15b82dca22b01c45934bab97562b72889c72d20c543763ef87d69deb004486e8ef4964f0fd45938b24a2231c045f5510f86ba069c16f510d888a16220a8c0ed07120542885c34b056a353a884c60f0f89441628a9104964b0694592877515a9441e1f486330c954416304856ea2072e4427f5101872a29a287fc6090f8943f62e690fb89e61afa87cc72f0c3e1f6a87bc14102861f1287ac7290d0143ce13f82aaa1e31f6c3a987d8a1df0a741b08d92a1db0ee43d290eb96a62252874c2390d8d439e15c88d6a1c709d487150e5830a05ec16c50e384d20ee2870c2bf0a26235a86fc45b21bb115c26884fea1b70d246f850d9807a298286bc3e714c1410e1fa9043185943560508f02a1a718145ee467f91022f4433f50d186de0bea867c0a1061143362ed87a6a1971f8c5cb50c98a1e176c2a04ec386ba3b0a863c35d05b2431612083b89ea7163c7a950c38d1e19e2860c84d035542fe26d866aa17b340c44a50bb846a1b1a85cc28d075d42de11a83a3068d42d61b083910566256c4b088751102201c16c8303216707cc85650b18bb618247a78c26a15f182464950ad86c20ee2855c2b3071e02941824f3b83423cea77ec35f1df942a6308841f0ad931e663c8c2a987b0e1461e50a78e0218143ea50a582aa02d2851c6930f3142861f787f4a13f1f145bd882498631a9418948cb80e2232c618509d97560b6a637c6cb0f5920be2878c310c1231ba061c0c3105e0c1a6e8c1d708463742592c1a51649426e0f48680a1332e4427e509787420c140a687c4a12b12cc3d15093807e03c27cbc3671f2d42461d0809d0609423e3c28c790ae142362f7908b8a461582844c88510da31ca843c6311905) (ReplayFast.packedGroup 6 0x1a2433e53b78d961e8a9dac43f0d014ece13f876ca763122c2d853af82c64eaa9d6c4f302ca2afa789c16d1e254eae396872b00714ea63b7876704b60aa29d3c84d10254e9625192eca7470a746c953a1888200e29cfc62327314e763f587d89e332d9419185d71e314e6e110821f04ae0aaa9ccc72f0fb54e5e34a867aa72b138c221539383720be29c8ce630a5616229c7c71d054a1daa428c17b04de08f4428538d8326063c10e538b85924e26163800c9f6341e47d85387810e0bda9c2c5db0b6d4e0e3b2875b04c54e066ab916102661324015537da6fa173a9bfc523183e4df62e680fd26f7126c015485183be21440d550d98722199431b90d89ec30d8444b894d12b642b41dd8a4f184e09148a6811d1ec14de644088270c6e33829bbc6c711e63c7a9bac52f26e714c4006537197ce2fa42ce86aea6df0ee45ca82d8a6db163467b4de586e2379237bcc1d0dee43929b5c5970d46350a872c7b70f6a17dc80850d986c20acc3e1895b12b2258443a888116a6201c1818305184e293c86382db21ca048425b90d8a6d306cc32d53678dd21a1474e867901ce0644363536597860c829b1c6850cad47a60d882f49f931ee43da86f78dee4042750c6791d4219f21cec1b90cb90e6e49b893516a62c441cd91e9073a1c2430687c0873b0e747cc8fc9103645928f4c93516220e6c49b8b531f321f145bd860f103629148f49164a6c31cc401c535f870a0c829aec23300714d6e31487daa6b32ab461c53578ef606d41ba82faa6ab1cd43eb4e51a6aa0dd41bb8e50a6ab1dec17d934f0a9a2d6c3dd5353868a05740845351806e0eba9a7c77b011a0bea9a6c68718014d2e32e840d0a964d263dd934786e64d161b8802a9ca300ac5ad8e50a6871c045f65341958a1b045398261097e1bfa99dc7df267630741b88d72a67f14844f7533d846e003299dc7df22b54ce617a8ca905f54cde11b8196a66b1f0c5bd8c20a353092c8d450c5848e4312999c109005605741b8822b067d4cc652b87baa65f2c4c529532d8fae1f64143932b89e600e2994c71b264f1c7401c532580fe4892890c345067e057489045138a1a28fa288c5110a262922991c1a715a6092c16c5321940a43fc518531f8dc21b0a98ec5f10bda00aa98dc77b0a4a149c17c81b100194c66045812f0262405c3bd855ca62f0ad451f531584ba0722989c25f05f54c4630f930f8c4200e2986c1bf1ffa196c264916aa6170e44515530995b2296c6258775060d4c1e0eb8a0aa60b14b40575303965643fa980c25d026e0dfa97fc26104be0bf297ed0eb20d92bf63c2838515f94bee52b86c0a5f30dcc1b8832f005629d424d85d0a5ef13b497ac5290baa2c0c2e692f3825649f2978cded0b06148429680909bdb013c05748ff87460cfc14387da90c305946f643b183ae18c40d2864b11ea23fc52d886110f60c0c0fb83b105b1323664692028f931c0c3e48ba0a5df17b42e952ed8d8a1afc1438238a5d70e1467052e9850a08e2973c5f30bea40446f35159a2b21ed2972c40b1e7e195c32d8e2709964b8e12f802a81cf13a41ed84a480d31a4c33c404d90221fc403480e700992b9634a8ae4a5c306cc72752df859a4b76165800ca5b71cd43ed527d82b649f296cc5d525af0cec36252d58c6230b2969c28d050a1b02968c16525854b3e3418678a59b0fd422a52cb8d0e19e2964c0fd06894b1e11786c0a58b10d42c052c382ba173a428c85110914b061b1829b07714afe27d83f308a94af640788131036213446e906e95fb2504403893514b624dc4458b5306a20aec5b2906d1f32399c1918321096e045c40790e303062bf2849c5b70b62052484952bb8e4a1f5295cc41921e94ade1128262a56b073490152b389d61afa958c0ad00194abe4a692ad9a72319a955c16100c1085610a8016a553138479952a78a1a34da952c0a700194a8e79a8998a54348e43d1529f889e26a294ec24f0551012602480f096430044590529b94a62f8c836529984ba0cfa94bd06d252b2f8c71d529396a641b226ccb11113a1f143e085b104f213646105291a05a19e2947c4a308852f2e2118bcaa51b0aec4cc528ba0521e8a801c9bf1376260480189bca51326ec0d28980a50f26641a8913ca50b05841d352838baa17340958106a5030094301527f937e1b2c4dd527d80ae041a930c7d924c21f5293dc9a9133a269c691899aa4f318c4323527793be176c4fe52758522086a939c4f10d7d49c627084b90a0d49be1be85d50b9a04ac2638602a4db02ac2c1526b82e605d4096801501bd49a60998380a4cf14346418779084e10944438ce0a4cb24b45ca8ea6a4c70e941a589c296db188c5b64a8195022a4a930c161159146fe11286c6a2ef0a2c01c515783e2455a0fac2d103e9319629091be8bff0acc63245fb8bf6009c2ff51578f7a3cd26f0c6df1bc107d63de81f48927124c8bb4cdd8de63372723c4f31c8d08fe3919156831308fc0c44f1f85063c7a8fcc4e923f141c60ca9070a24706348914fe980ae3fa292fc4eb0d8d30066008038a4bb102c2b0525b8732399a92cc007037235aa92bc361195949561ec8521081d494e165877ca4a314843be524f963e319a926cbe70b41492e1ef84a4a4931dd48304b4980222d2464b524791e21b02922c3571c25490e1a8903ca4831a7c91a523f8f0a)))) (q (q (ReplayFast.packedGroup 6 0xbeaa59c28d0fa93cc64e68f31141552c6a358f35295726cca0b8cf2a94b3a9c4d5549b8646525e44594029c8f0eb472385bd285a05941d34e479c8e0ea2704c22d1c1200e2a1bcf351371391e1d68e4729360ff42ab847908ea525ca1b8523294a1aa434894ab051a1f3c1d392850f2e055c06d94a3062552ae98e85ef0a46175c1c18f050faa1e34a53816102ba0034030894305621b0411294ab295f270c4d694ad86965252a55d287200652a61ab8c271f8a0c82a53d2d3074d52962f785230bae0e0c3f587d5051a0e9c942815701b6527ca51ce25294338cc006549f942226e41a887a7291a2d4ca0189aaa93b18c48cb549b86fa301c004852f25ad50de1d68e4708f211d4a4b84c70bae1c6451e84150a46155c2f7931d1e0a1c6455e868d0d4e0e0c96983a7250a055c0ae80db001a018415888691f1a2534505949b0f0650dc49a8a5b152644ea434c9c3144628b44348994a9372d944e0549996ca26ea7c6c88110021e0c4e089931f1a2882723c4c7082e3d9420885230be217540048e46a92f0eb4a4b81650b7a1864a1754978a520eb42638fbf292e11d42c054978a52131c20b85510b014ece14693b2a92b270c5118a291d122652a46c781126e2d4c3d38a10a5af4b5c2ea548993c2231450c48fd91fa2a54594893d29071e044f38c6713ed4b5e0958e4782ba041a1d6c3ad1c8e4b5c9699483080a50fca44947300192a0e39b8a830d81520e96b92d31c8e0eb4a41816528e65234a49c3ff00195236a41816525a651a4a46548fa36a2a5c0065487a2de0bea96bd487287e391ca4792d328e60eb496b83fd00194b5e2918f6525ae174aa48c61f0071523ea438e472913307c19c8bc0a90f391c1d6837d28524664a439489291b4cac35f548b8d461a4439b5489851a28f40065487a5ae1742723d2d3075a520c723948582ca00e2a41d2d3075a46d4a40d47f001a382e2988e0b007151fe0ae947d801a14c42e75475a8d251d4207547b94aa00e2a3cc5230b9a173c7b2944b28ef11d42ae5447943228bc5169447144151d601492eca8e700e427591998a624662655c2c919554f1615a93c4a8e316242c085951fd151be3c1946aa8db142427a546b938228bc8ab8992a8d312ec1eb840ea27744ec4c35467938226ac15a8322a8cb098c0155463a82e26d463989669ebf0ad47af5461806e0e9aa2fc7e50eda1aaaa2ed3bb0b094a269448998a8b70214006545988c2515e1ea8442a8ab51443b6878b0fc9514e18582f6a8a311c42608504a1371a4c84d544f91023102a26c61f26ea1732a25c05128415126520906ca88f113c513437f804e00a41bf544588c20f54209544391f2191a7d2c36113490eb61d68fa5287e4b4c01c4dd1943e26444e989771ba227d2a20c57b088550fe0b2815d183d50c63f387969f4b0eb40058fa52862194c559943d0072040c0b285d1093608dc20786c10d0e1a6439b543d85960a24a15c231032d509e1d280389f4b0eb4a15846108f211d41f194310ca61a1c35084090d3a1a64a1392d300720594969803902ba05842c385cf1f4a0e0c3f487b5142650ec4ad89611002201c3c48a2713262704516829d1cb550ee77487c2a8731c0c5054fa58ef6142c969803902ae05841c181ed032e08b435e802b0faa1fac3dd9011069204cc89e80db28062c7c5c7943913ce3e944bc543985660b6c505943700e22cfc4c25437967e258aa19c9c113663f4c4b35427a84e50cc9d686bea86b265c5128b3f145d50ce2e880f700722e6414281970ef61732a18c3ad06fa50a4a17c039285b0a3435f542b8016104c2078653004e12eca13d427285305940ae85d0a84f001c01c8b99020e0a142e9877b032d0eb61d6852309421afc9d685cca847508ca12cf351385508e79a89c5137626f422789bea843049c08350fb89d643eaa0fc1b1032d2ef615a8bbca83b48b434043ad89420eb2a0dc98f137a3a9c4d3541981be03840968094a827279428689f4a8134c1c4c543ada81200d401b94130759505e4da850d1365505623a84610b01504ea0480350016001c30f9413020e009c207846108e21cbc27a54138c3e1742a08c2a90fca1db28f4c30d23d1503e50d8a23132a26b41d8c2b30761503650f842313a5502e0f68196a81312848b954078fd21ed2a02c2f505f60c2c048540390fe24dc3c08979241e27daa00c37300554ffe260840e9e7f4cfc79f53fd81fa04cc1a24fed9fda208c1cf8ef0a7f700ac24d8e48a7f30b1436086e31bd24b268b792c8a7ef05840ad8346a7eb0a241d753f382b6015c05a53f18be2355a9f7ca230bb62802458c4230a1a1154458883e95eb2bd490151b58a5e46d29f6c3750df21eda868c2c521a115a6468887f0ad14fae9c582fa9dff3bfc2b053e98bde3c2a9f3c76d0ece09ec127869b05514f96633853f0a1e27b29f1cb2f14a14f869c5877ca7bf19dc340868903d14f763948b9aa7b71a249ecc1b315952fd649188af0e822fd422a53d7a67e163c8bf53d58b1e4f44045855d098e35cc80893d383760bf29e8c08b1ea54f3e34486789d2303a4748539788724e5a9e6c28903d14f2e3ef86f6a793008c48886dca78f1a1c97253c586ae48dc9e1cfc50645437639390dca58b162c96253c18abe389c04753bf807210ec9c850c38e3e430a9dec0711c254eee21f800ca773) (q (ReplayFast.packedGroup 6 0x4e72420c701089a1ca45098a0f0f0224dc49e893511ee2d4c4918b1110821f0c50694eb0d9630cc3a0864d0f4a426409182471f59511e083935d09e61742665c6bf050e1b12420ca53137511c665483e328de547c355847508c2548c238952d199600d401987372a7e0034a238a110c0a391c2ae8085108154fe203860507c63c14723802b288e28442ae808d10831e0449b893511ee2d4c58888411c76266493f8a4e999732a4a37951f2a4611c46658e371c0a18ba665cca928de547c355952308e2332ca235539aa721c0c71d89beaa7338ec4de4ccbaa3e186401c847508c254b420383e31996157498e85bd04521b12665c619007254e430282290d821c043c1893711ee2e34420ca1d1082332aa9cc02b011237b42c2552d980e10541be80270052174c742927d1c7a001c2c28e370c5e4cb63618037047111c6a37951f19521aac23095230c4211c46fe82ad265a54b4a9c931caa5b32a4a37951f0d5611d4a91846108e237f4156932d080e1884a96553d8e623992a96c55d2a5a54e4015553b83c2065aa9cd527007154de16d89a4aa5b020c01c87312a5753d4006532d8c420df401c87310d861fac9965523995251bca8f9523288e1aac937840708ea54c42eb8557263a54ac9c5952caa57511ca958a10aa6b06bc0cb55339386294c51855318b9a12842ae947929fa54be0198736aa571e0449b8b532a5554b60dd82fb06925232a95ce1d2a53309c4d455278e6208a4360552582020032a91cca9055a4e72a8fc6951bfe54747b2841129da1afc977872d02be00e2a37cca9055a0f8c35a86ad08c25474a3794a3aa3e36c2a37d4a328dd5486712800caa3f37fc63d86210f9a43d43608283007151bea3794251e6a24dc93f89bb251223dc32653ab9bfe160430e803927561b0434082291e3d54766ff8c07082a0df401486c51d0a4d74976551b8c8e54665209236aa2b1cd40f28680aa2306ec17a54d985ee084417d4ca99952539ca8a951129b2009c25d95178ba63a14695877caa2b148c5e4837d1c695446a808ca929ce31645e487bb0ea6544420394cba02250da654c3e31952142c3bd8523082a104c1be80290d1a1a9c35f86c525da1c640c687012996284c7c6c37f05f6018c7c689c1166626ca7c6ca5307163e344ad550f86ae0c9aa86c5852a0b013c00654f5a6ba1b02654d4f507c632a4263841129b21a349f094caa8ab08b43624ca9a9ea32a4a6c86a7004e00a425d841329da174ca788e851c7a001c99486c30472157401b82a528a9504607b81012a0532a6a7a950108f211d4a8694110e023a141be855d1952541430293e12a1d54162e7812700a249f40a980e127c2023aa08d50d2a021a34238847529ea504420395050ab95046019841500525042a86d3292a19544e0eb8af4aa1b540423a9511080e1574a7884a12a1954461be86beaa1f3cd44e08b8d138954161f1950529973cd44e089bb2512532c4de550d8d824d74a84950b845200e2a84c02b2a0f020c0065505811a0214a81d4fb005553c62e694f10ba554067b286b10e2e1afaa7ad4f50e32301c4a294ff855a43c2a7ec5cf14660144a7dcf05001953d6a7a8475055a1c643eb877d1c6a1b041be81950aba53e6029800ca9ef0e1459f54f58e323d9435f54f393f2288c61589d6a51b0acc94654f182be512a852c0e31286429406f54ef871626eaa76cf650822131c2e654eb8716270aa74c1a51359539e2f78c06a9cb270c1c28868a9c7220440087831cce2702a6bd4d726d9382634b86a308210ab6704932b05595386142827f04c5537e2ea812b0c054cae1eb852f0d8a4b4c51e833b0baa059499554dd845e1b12665ca1d1456332c51854db926a2c44a1d54d98d361a9c20854d78c3200e2156ce09055a535629194d3a5be1df2a1ac9af056650d2a68cfe90b0d533e1a294cd820a0032a65c631161153264fc89ad241e25ea6fec61f0e5e37f2a63c22f290f1c643604a838c3637ea1d6c2c5290d0ab61d68e09180e30443438699055a2a0aa54d2d3045e1b0436284a10e6d2a0e54185310b824b668b9800c95074b4c7238a8309424b62541d2d31505498e3f48ad69bb729d41b88ea8855b0eb46038c110d321a843298e09098e0e8c15694c11bb6498c2e0917326e9376e53a92f91bb5498e1d283a30c0603f45af51398c3644e2723c5bd0d7e13cc39b4e098752391c9698653075a131c2eb94c125ae382434b86850d3e3e1c29185ef263a1df415893e107060e9c1bd82ad04c60894a6289b92952498ca4a54c5a50e26b2a61d0eb0f4d53062de87d30d7d529661389aaa93f0bd417e82c9012138261d692d71c12391c96985d7294a102c2ab85510bde5304a4f94c296bf2d7c01c549f87060e9c942949f02ae036c10b80dca9874b4c1d685d70706006ca4f8315250a037aa60c3ad25ae5294a5ec52327c14b5e29792d6a94b38247238653075a131c60886870d421a64a6085d707060f8c7c68897294a26cc4c289e51d4e2672a52cf8d112e2834a5e8783138252944c954c1a7c21dec2e094b50d7e1b14301802b0f9e094c5764e09a5a60eb4294877d25ae44e42a8931d0b06058402c8e0900194b5e00484a325ad44e6608913908c237eaa5fcf35138952f649b8935163e296c633913aa977180ca5cd38b296952de4d989eb03ea2672a5ac135026e) (ReplayFast.packedGroup 6 0x44ec46289e329ee26122a3c37527d6018c49b8935163e296c2a389e32977538c4c252af941e52ec23892af0eae1a1c60882ad1b621ca44a254cb8fd631ea957c75708e2194c95786990d3630442ab94cb141d4a5694a8b64a997175ca65556996a65592a65c781126e2d4ca658a10a55f4abc3ab9569144228bc5138703145a27042eb956caadf2704ab6cb6517c6294aab4d2af29771d5c2eb84710ca652ec60885572ad155ae5118ee3145155a63c0893716a6284464093eb2ac952ee329840b0d42175ca5d8783126e2d4cab29424a977131ca5d556799fe52aa957d2af141d538e0eb8d66a55f1d5c23892af0aae175c32994e30d3653943c0893716a6532e64094cb2acb1e9c1a88c271331532e17d82fd27130b249c454b9950636842788444a55f131c2eb865307c6180c89c92af145a279c4fb8c671a722534a5c94a4a55f175c3c08d77126e2d4c61394b913453abe9578b649aef27a446289f899533abc5294757a99611c43418ca9280e1d5a5ebd4510f0625044038d7717ae26026bbc1f51aee25faa65c47119521d5c3da94cb0d361fa2ab1c70114a5532e3da87bb2ac61acc71a84bb2995558e34c87e8aab713bc2225465945e27145158afd146151464df81f513514c9e02b800c9f430e144e24b418a522d027c6c38b13793c6e78d89ea9b8754e43e047578eae11c47c6852321fa32a49938dc28eaf11c47c6852321fa10346548dc30ca6514434d8683006607b42918e850d321f94a3a87010eae1af4a328c1f0c0a18747d0546582025194006837b058e065a993d451264e1f94a3ad3e70d813e86a3a944512b62f4464588010f0227545108fa113ed51d651787812ab624d2a22ca5313713e362388dc30d361a0c34c8ca90ca60f8ca34840f28ea1afc36287010e364d740ca8e850a16284c7c694369b8732a42388653288a370c34386892ac650dc9c59338a8cb504407b86bd28c9558ea3486bf0e02284cab0c939141d557e044855ca1fb128487e555da6ba065aaadcb8d144a27ec4ec84231f3d528e1aa85e6a93751a420794750d7e1b146658027000e511c01a8736a88b11c41bf837b1b861a1ca225459938a2bf45155445a97a103a6e1cca91b85502e4e0899314423a245134dc3941e284c3c48935162250ec1c589b89953502c2388ca90f760d243da8c590ca60ab42d48a551b86188430d87cd28b21df4a7a86bf0d82528c15884bb044a2244129901100563c7c006810f026604bc01d8059288a103c3598535286602dc5078789293601dc7a389a2a93724dc4458829106e26e419394978642051c079544588ea11e420586a101b644f4a228385292e0c826e1d40b14aa11c465487bb0692316431e82ad0b9e36c42e680e5025212ec93e802b202208eca93803902a60404006877d02f20ac46e186b303e2283c3c489b9126e2e3c44589a305b206ac42488631e8950ce00c83170431370e072847508f2102c35094151b8644f406d9433070a526aaa3c9931d122882a05d40b2a8d555e4f98c7312e9551e2388653055a43e4aa386bf0b8a1f6aaa3d5470071502e2388ca90a4614c43dd8349055a188400687db1b62502ca3486c50ba208940729541141d4eae9d589b8a81700cc3bd86530d421024aab940aa367262c8d98a0caab31e2449b8b1f13be27bc4d18b6712e13d161938f450645555e35e822d0ba253fe07b802a995332a431082ad29fe4e72aaac9a306ae26e2a7fc62129fd554e01c80fb2aa3549c0154ca99952538e15687eb26bf1f643eb8731262132a623887190d820894654852314aa53d4205869b00361a0c156877d1b420ac40068053059201642ae83150b4a539406c816926be27044c98a211356075c1c28c3d29c6225a9afc783126e222c4dc835126bd553e18a80d8a7134e2418a554d8846312a89dc9b5070a44ea654c2ad195243e401c873129ea4dd2aa5c0a112e155264f189db1856271aaa3c77b1c9e4dd2aa2c0fb001932a62388a5519521fac52a82ad2a874d843eb551d9382264c5109001144d4266665803899531a6438c94f528e911c6654847129ce1ed484c87e8a88b50cc4cc5099aa3a00cc23890990a460df436291230a6200340c8822529ce105420984790f760d24a22852919520ab431094a30ba21ab46b6912901ca08641859541138227dc4bc82bb070a0c7c5498881111955064dc82bb0f0224dc4458326aa7f2c2432386cf2a5b4e9c0d4552396660484679551f853a2632a8ed0990a461054014802706fa14c423894e70d7e1b14a2392eca9fb00e4726800ca13311c4a738ca90f6a1fa423894e721323a141be8f6508ea1fcc031849b0f760d248088fbf02760ab431094a31506173ca7e81010e0200344d1877d02f20ac47a389c1143228844fb863105b621dc438890714b619b43358c4f03ba518e0519012a13311c4a738ca921321aac23a847908c2518c3dd84070fe61ed4a3c901102661fa41bc87cd28df094c97d5463a9ce10541be80270b9a174ca78927d0c0a54b4072861f0c3600e439886c30f7608941a4817301b6283c3c08935179a24dc445946327570aec1c2831ea13311c4a738ca9055a37fca8e951f0d6a51e423a84612756528c3174841863224ea238cca9055a0f8c23885230a62301c20a841306fa009c01484a70d7e1b1466592ed288e00d442087370c42))) (q (q (ReplayFast.packedGroup 6 0x187c2de9098aa7b4c74310861f0b7a54f401c55b7923e520c20984c72b6e17bc31595b92b7556de48f94830826131cadc862b2b6e56ee20b86911c8d56de209931d2b6e18142eb8a63045e56bc50955b7882616fc15695b6ab73247ca4184130b7a1a1471b86beab6f08e4adad5ad2b0e401248fd483082616f426382ad0d2e1a8c7df8417123e56d4a6bc61d1996535a48fc7e1123d56d620994830d2e131c35184170bde4c742ab85510d4a006c704868b0b7a18142eb83e314c643ec71a822f0c5e058c0ac80db2b5e28744ec8a25132e27147d0897d00223352ad9c9b11306538c4e855af9422566e94a89b8850f0a1c1418680a907566c20985bd07c628f487d8ccb0e0256a401c95af290552c62eb83e324c7498ca5855b19c6a1edaa41c6210c0a175c50987c112b634e440094829aef35dc51655afab36104c2de8ccb21f600e43108a3d0e02298c302931d0bde08bcad79465171a283aad7d59b082616f466590fb007218842f78a63263a08bcad483fd147a1c0430285d70e2e56bcad88a2f19fe2712ad8cbd5171a256c4ea8a211f7227daad7ca2d171a28c2ad6c2cb04560d1aacdc413055a08e4acd95872b5716ec3be55a98c32187401c441388260f5c87e55a7870a26eaad2c99d034a26129a2c7bb08024d12ad1d5150d6956868b7833eab3f143461550fd8a5e3a1487e9098ab3b1f846ae55998e6e522c3428f64aaef0cf43624a8995121b128e0ce850071104eabb8239055a47042099598ab3745cc2e48cccab3308e415695991b570b2c6d55599a38208e415695988827104c25d9593882617246669587068e08bc11a802b02660034ac99472ab2f565c9965599ab16565e2e495870681565609980608827104c2e94ccd85963332ac9c16300c1564631082cd020a42dca3951c1847255dc9be822f055a470496f833eab1f00e40818346aa031a34a80558d86e21eeaac5d199001956263be9587859a0032ac2c4ef09e61a02a15c2cb2856079c01c5583943a265c1d889aeab0328944cb89d913f620d44be420384060a3aa74d4e9132955fe014957d804e52daabbc531001a08e415691730ef6172c66655018d1e5402a73d3750ef950aea158038a96f1c649fd532d8d7e332c39b4d2ba3324b62238c5d108270cd4362423987c611c42a38b1b0472539c3da87bb0fc60d242098d6d08221aa4348913d1e6a301e4dd8981076226f2209c47104722c6ca7387b50f161eec80884bb0826148ca7887f2882708e458d94e708e21eec1bb901109760dd42a38d2b082508e658d8471180e4cb411c54239e3e1b02996c6911eca52dc208423988e2301c2918b1b0a8e4cb43518e091eca009c01484c7293616342e685d31d0a38f43178007006e1c6c11c462b806e18aa996c471180e2c6c2a394231eca10440138029098e148ca4d858d0b9a174c7428e371c7a18bc003932c847308e4361549b8a4653c42ae542388e21aa42a38b1b2846151c2388b1b2936175c35494472afa0f8cabb557d9446286c51489952af71c0c8fd5577a88e282c506957b2a63113c4dd549b980e101c23a85230aba0234015808508c22c6c2a39531293638cca86549b801a38dc7825447a93628c2603cb1b0a8e11c420986a30d521a4460394229a571a443518ccb196e1afc97686c50a62522c01a9446980f11c458d84130d52301c1be8d2b082955c64408c4eaa374a344e18a2314522654a7581d70e0632445295517992a25fa58dcb1b08e21a7c2a39436a9ef269ca71897e996f332c87e8cb6963752f458d549b938a28945159001132d2c6e238869d0d0a1a5c2a38c112935151e2388b1b0a8e1a143488f650822104ca5bc027098e148ca8b4b1b88e21f746a887b50f6e131c6038a7504ba3e1a2a3c2ad08e253dca5b8547163552768018998a45706945d54b1b8a463d9420894ed098e188430f94f100721574398878b0fad151ea5b82ad08e253dc915854707c61aa458d89c3143655c45114b1b88e21aa415694f7296e48ac2a383e31636175ca4e89bb251226f44df927f13322ddc5209044a93b55944a6887517b6527450b8991125a26a25edca15131e24b44d34b1b8d5211d491585470a460f8c2ae8063163626ec94489bd137e26645bb836117b52c6e58d8a1f142a263c70c89a69637546c50b8991163626a2a8dd4c52af218c4365951aa4571f84878891f8fae188430f8b348a8f148c48f8f6508221abc01384c706fe0c342a394f105ed247e50886a90a460f8c48f95770bae55ec50f8a15131e1b2c915557ba93a2644a718f8916c95276a4e9579a002263248fc9bb130226f44df927f0c62191c47b891f18d61c043eb878d1c66250c006557788ea148c2ae95759c66516aa35d46b137155ce4388a5b29c553de23894b7180e1054209837d0d461aa44dc8d2b29ee2832ab8c995135a2c6e31881a5163624b2a7bca111412262c70c89a29a57009c2a380290efa14c469581c5031a1b12a5bc9b908e21a5c34f946b94162834957ca11227340044c54d2b804e0dfc3abc2fb05ea0c3c04845478ef6174c7428d2a88e311c43ab92af0bde304434386a10d32151c89c926328d544e62f785d707c6498ca5f9451296e3cd44c089bd0e0633cc3b98b6a8a8f11c43ab92af0bde304435086870ca60f8c89c8a0f14ea17bc2eb94ab0f0224d452d8547251a) (ReplayFast.packedGroup 6 0x52a4969849b094200ac58a80389f8b03740068eaf89460f8435f84f1265938268b98237032e1284360828b0e6d2f965f287c29bc34c742b0475588620f8224bc52f0b9e173407e84970055194e0828a97200a0d042ea931d026e12f430142ad81ba1a6c1568de1123e31bc01c81030ca633343aa4653870650d2156cc6f123e1a6c06e82ad0072040c0b28ccd1c120b145bc90050ca538260b287558cba08e647882390385194e1b6916f27f6126c3aa95ab09990ab634c869b01ba194c6f082ac962b058458a42ad923e31bc01c865d020606644788a630d8a382424d81c300563abc1658ccd27fa4dfc9fb81572a9e0ab2757c8f11c12070c01582cb026e0d12704c25d036e561c1a2465381ba194c6f0c65d037235de16294e699cf14a45f84b15826a0182329cc6f123e1a6c06e87810cba23c436086c50e022c541c180390ca6040c3bd83468ca7126c47880390206173c32991310c0531be38e906296934b4c6e44b1b8b1202ac2d34a6da532070a4ead1f90b11247e250871b0d7d23f62ac856101161692329cc1f0686097498e45bb893a003223cc0292501104e3fa8866855b28844f3899313aa26ac4bc82b303ae2d2211cc25d0685037604a85bb055a36c404a80dd0d22104c26390990a461a147b285bb0baa08e4208877d056203942f7868b0bae28f45318701044a283450895c12b7625645a987a30d96526211cc09501ba104c26390990a461a143488f650b76570a06ec0950b760ab46d880dc82a714bc01c81030ba9037604a841301ba17bc2638479082e1a54346815304720f542fa852f0b760f5c2ea927d0012041c5a094b088f3104c06e85ef012a054c11c83d50bea14bc2dd83d70baa49f400481071682175c1f186830d12498a0a9c41301ba17bc53a8b1b0826037453a85ef012a1a1c70440dd812a03740a98239147a5404380956128c9054e20982ad02a64c7423c83d72b5911e60a9841329ba4c720a9cde101bb104c15695b7012a1a1c2dd8413098e175c1f19469081e002429783d50baa04ac637927d020e2d046bb40958b760ab4757809514da3f1204ac0dd0ca60df420984c7082a14bc2dd8eaf0baa039453a85f50016002420b847908ea3efc2eb83e31f8a2a0ca6e927d020e00cc0a994890d5a28f45318225049e09443be82b103e2025416881ef04320c2c47e89e713ee25e44e0838518ce028467348fd923e55a447e870129561e0ca6f89370c6249e457a888b0c961b340bd953f069e0c9a04ac09501b655644f389ab13ee25e480489c0a9bf278c46289f2a91354cc20a4fc581ba194c1be8413098e105429785bb1d5e17542fa80091f8a041c01a932d01ba194c1be8413098e10547578a7514c6094cad84fc581ba194c1be84131d5e537453a4de18826131c6f04eaf8826131c06e86531bc3105429785bb24dd2c6e1be94dc923f52244f846538b760ab43298b1b14da247a58dcfc516360f5c29780dd0b76104c26394de923f104c26385bb01ba3f1458d852f07ae194c48f80090baa04acad046539f8a2c6c1ea83d70a5e03742dd84130bae0f8c2ea80e50ca64bd43be82b114c6089450794ab0f0224dc44583850651194e7e28b1b0012104c75785f507ae14bc2dd85d5020e00d499680dd08263abc7e28b1b0ca629d46f08a632adf094c3db556787163e82aa7c01b2a9d3abe7e28b1b07aa0f5c06e85bb0826175cab792f507c635de6bb956713ce270475789f6aadf3f1458d83d70a5e16ec2ea841301ba0f542eb83e3147a1c04ac08d772ace55bc5175581825649f42c45569944e2794a098cf2a9073c6cac04fc58b76104c26382ad1f8a00ac07e813706821dec16582cd0baa4e76251800c9f8b104c1568fc507fe535a7e2c0dd1c1351a4a6e4c6fa9ba00aa2a3c1d7130903762dd84130bae0ab429185510be2155c98e85ef273a38243ec90f10fb61e3438095b92906151c00483d707fa17543be86af01ca49f408382b102a603745318019044a094c127825105fa08640e68a112b8a55a450f89a7137a0d847e28c6eaad3480cab48902ab8b26944dd94991f8b3f14a8755c395121752adfc1bb05f138262dd84131c1217c42919483047200241eb85d52b43041c01a932ca907104c156931d290608bc531513f875a0b1412895a09c134e7434b86a31eca148c2dd85d501ca104c2638fbf26da1a9400d8e090bde4c742ab85f10aa2175c51e8a6319965374380871b044a094c128803924fa054c06d95bf05f6284415895c12b76256c4ac8881191644ecad9913f16a633c4a4c513f931e28941c8913eab775114add55c18f4e251c5888889288a0c9c4e255bfa84a52fcab28be3288956f61c289c2aa671c6451e539daa66104c2dd82ad2b7a17bc9ce55bd855a54cc2dd90f0ab6b0784a9a54d7a9ae5372a99c4130bde4c742eb95b507ae28f4a6e8701141e1e0c49b893516a62c44a9994450f4e56ee1a889c4ab6b104c15695b4ab5b08bcad655b988260ab4adbc4052b6b08e4a41d4832b5b4c7436294d78b8656d2a41c22f263942663428691082d247e34b86a3082d16eea4184130b7a247c84c861b0c3216ec348932c8b7716ec84c86190c36520c48f84130b7a131c20b8685265916ee2099483213216f426385bb1f7e535a2ddc413263a16fc2dd82ad0efa101411c95ad2b0d426620995b70c42)) (q (ReplayFast.packedGroup 6 0x261439c85a90f0624d4588893d120e484c4a08807126e42545a991e508f643ec40b881116f621bc522829f02860efa23dc6d706c61e92233c78121ce0ab435887e5142224dc47b8f59212a24f448391ef126a2c445a98b1f0c0a16a44ef90fb2ac22dec233847b0db637ec4f75561926e23dc7ac9095127a241c8f78941100e24d45888b53163e18142d491e5102243ec3e18b7b0e02291436d814313de0efc1dd852905220d443b689b90d921b943d185d726f947be0ea870f2405478e25b8646a37708bc015511b8d921922880c941100e24dc5a9836523de1e9a84acb5311ee1b5484a9278a1f718c449b88f709fe24d4588893d120e484c5a98b1f0f7e053c33584db0db62092873c2ad141141d653a937c9fcf126c2664fa9852e46ea767c4b50f4528be1b491e2812b0f8c64f8094921b094491348a1a3ca440236dc613148a20442b5c5e50ad510a60eb84288ad741d43d344ff87ee1b5432344298cde0c242b5814d10490fe626d8567079a10a200ec1a50f0624dc47b864b07de417425a893d120e2d8c88d8941100e24d45888b8f07f21c3400e839509fd007640d890d0db6007499182b9223113fe8d486db121a243c40d881721ee0d7c1dd43f9834a1e0c49b88f70c960fbc49e890716c6446c3c1893d120e0744335866d126a2c4449b8b8d0f86136c0a78fe71d9e3c8487343c5a116166478a43a18f0624d4588893d120e2e3433587c31fce0f1445083f8855b13fc51783a127ee1b9c156865d138a06645989359135d2f5e042908a96635584ab444ff87424fdc27f8b310dce19745eb8a21144e1c0cab589931382289c87d8a53071655844b08fa913552f5e9fb83a10dce197427f8bd72ad706f453a940697af4fdc1d086e70cba13fc5988bd6aad3070453a8dd897af43ec1a48bd72ac3097437381b92022126c976551d94ea1eeaa32c2bb1ebe313c0a28043149143ee3f48ea896630e8437382ac89ff0e849fb86f1055a13fc32e81c1037229d49768dd90936404227fc3a127ee1bc432e90fb0f6a3aa412e8a74874313fc1d08b3128c94e8e2f285e3101d3abe2518eaf236a4cbe2ea812b20392b8e1a893a287430e8451084ff144e1c0c59889c1145a4fdc1cc8a5312b625646458b53111636b4997951d037e2b8c32e551d938228b451389ab294a3e6491b8bbd286a12dc3648117044a1b043628817094221ac39b8265044d4cbe1d084ff166254745164b3b8b3228d2571c6c920d90e8659d8b3109fe4fdc1d0844d0d422b8c9978780994319446505539810e0bf2997c935162255ac49a8b11265e54e426f87bf0e0224d452d8b11126e222c5a982bb1eba5584364901d0dd61e8c0878de12ad21c0c38589e30bc6425c534556993222cfc50f5561857624d452d893711162c5432e86c10d7e07040dc822509360ca49ba800d00560394164808100c2025c75155598c6e19aa571c9bd137e26043818b6b0f061dd449e8935120e2c4452d8ae2946b148c51a43a196762cc427f93f70b521acc0df865d0d920e84aac8a23145253ac58b5559837e19743c086c9252624da1d0c9b1137a26fc3818783127a24d4491890716222f343a087c30f82473c27c83a10602209228fc0050a3d553e2c484690b052b8e4de89810e062dac0eb91cf212e1f0431b83070ce215ac26d8ae2a3e304ac2ea4da7971e2d4c91b91f115b92cee27f8b3116764a343c0838b126a2c443e18f231b4e54fe49b8b5310020d5c91b95018d923482180c4230602378a59dcb31137a13fc68d89be89ff2cc49fb86df09fe540451889c50dbe4fdc4d782b506ae197451789af03322ceaa80c65d0382540227fd3f709fe1b7c32e81c1166254060dc92ed094652c2a6dccfb00193786291808d1bc1535e07d85cea9630034550c53119f513fe59886df27ee13fc5508a2c88b31ff445f8458954326ac4e082b506ae0e2c5508d20a95704847e54aa190ea2a8456e4d21911a256c69044ff96621b7c34d93f709fd50d61ab82b50641406e40f8b838c72406a40cc1d5103113fe3c1893516222e0c27f89bc97072e0c52944ffa51a1e0c49b8b8f126a296c49e8907130226640eb8b3f060e0e7c27f8b838e022e0a27fcb8d0cda07443388fe70c6e1fc401e8aa105b9116622b8459095a13fa9fec16d14d14fde327809496630ab432886e9203a2cc407e82c522de52d41a286bb29552cc6156901d0dd64ff436494351442289c5178a2d13561c0c51793f71662293aa55d1990ba61dec297933d068952269be85d10ef651ce35d8344a86b1b243c1893716a650d45188a4f135d50d636494350f0624d458880fd28e61adc35d8bd50c0a1e0c9be877b1b1e0e0ca6d54738ba218145ea54358bae1e0c49b8b530f4628429fec6df05594fde1c88a2ea5334c7460f5281a8e62a5a2ddc5bb2899498e30f92ba9a570ce424e85d4855b0374156865d1f8a376c87d8b15234a29d46ec83730056126c69551a584ba52a4a6b8dd8a1f71a6c3a992469bb7376c3da5009859a46927e2cbb9038229d258ac52f1d5d0ab61568b1521f63f1496994849f8b43ec99684a30b9217142de849b199a564cacb4b15855a2c54297853125b212842e59375046e333436092d30e6d2c5606e82ad0cba3abc58a92d91f8a126c2508237036e1b049be802b0e6e4b4c8984b15859a04143298a970baa) (ReplayFast.packedGroup 6 0x173c072878125aa24dc44587bf137254fe7af89a2a35b1e044e6860525aa24d45888bed14ea0a9c2eb86310dc216a43df84df0e1e1e0449b888b1372277c41283f5235a052467981990eee0c8c1948349256d548e0728f5ea5ab1b84ad6907506e20a9c96a426b823a09aa329ca0f0ca64162a6cc4231ca9517e4ac8e3a8ca7194c507537b8dca55aa96ac22f2b01439e291855886b31b5c1ac87a48ca70ab450486531bd21b943648605055a007435390e70a464c7494c85cd024e3d9484550e78f0224dc47b89cd14164b544ef46538ca6439a586d4010019194e58680dd0c0a4dec3298a10a6f7148c87dd31d2532173424d8a332115194e3c08653161a4e94302801d0d4e07c449b8b5328be4ecc2eb89b926f624dc5a985a91416277ca6c82b5123a43eca9f545f961a194c302801d28be548c9bdc5310b9e173407d937aaa471a9c1688937274a07c4a6c5401923e500401c54d991ee282c4e689df001a18c484a83f502f230b456a86d70352415c4279523102d517e00e8653161a24dc5a993a50c0a175ca2f87a705920d24a6c849b0056564e09a95932969536616485310baa0144a6c559384220bda911c19924454e9600593a4a8bf194c49b8b530bae1e9c00e86a70f4626e41ad86d5049627344ef800d07ea203c0bc8edf19e5500638e94f4961b0ab45048a110c0a194ca2f80dd003a1a9c5868c1f2802564c028908aab2746d4153800d06f6565aa00c5230b9a0a9c0149401037623f438086bd21164f443c0826305de006449e89350432241c5889592961b194ca2f801d0bae2c34ad8c781126e558e5a993b3984e268a586c5d703761e0449b8b53190232ac2eb8523054e009406e95b109460f8472484190e022c349d9545f8ca618143c08935162211e48da801d054e00a415686a72ac614c42e785cd02021284994945eaac726e400695631e0956c6640800d2b2f06bc1168262ab2707343e192031f1952262eb9564a867128c47953b396ca26f29b9cb65136510a616484288ca71814156801d0d4e194c36486e51bd21d5407e8781126e23dc5a99373256b4ad450d53738d921e8c3d285d70692522295aca2313ae4b544f44653855a194c5044af5893645ca329c605003a1a9c95a85230eaa55ac3298a23134e1e0449b8b53184e175c60f85cd02061284ac946538c0a1d541178af50c0a1d54ab582a7045e00a429195ad001a041416686532012175412e84a10fca14149d992ab00fe07bca1952b5803a18143c0893d120e4ad449a8b112b5a4dcc54b937d267a1dec36086c50e02172c3e18383068d4dce30295ad2b2e08dc11a93732b62180c24d94cd0ba956c609a80fd0baa128400692ab859a194c9558038ab2f1814ad695b12b2e180aad8c0fd026e0d1496ed00925b956b6251891f18de054aad5c0fd0ba9517e282945eab434b24acbc49b0d894b2616292c900554ad623c91b5152e282c117800d05963c14a9a870125692bd60d782cb1e0a065c38081cd15e9564e6378038ab03098c80481af001955ae1b582a7045e06ec13155698a520414166865316c20d1c30e9561846a00e272cc2cb1cb14dfe166865291430e4c450401d803a283a8f5c87f29c529067ac8a4108f50076156801d14111d5698e937e8743128c3aa401d855a1ac400e92c7074217bc37080dd0f76119c845813300560dc4a1b43a1855a1ac400e92c7074247ac36486e51bd24854ab0898f14463fec4d35477933241744c05215a63a148c6f0808d28ed47ae1d082ad0d62007496380dd2ad2263c511956b1e6a269c4de81a50f062e3449b8701171e47ac1b0921505bd55ae3c1893516221f141c194211f1955a600e83a1055a1ac49639561931655843c48b8d126e24d4386870f16221f141ca8a4514222e3c5a988f7212a3d64408836513461e9c0d2812105bd55863c0893516221f141c1942129bf39ac4dc5421858a45bc05e43a1855a1ac400e92c70742282a963c6e30936140c20385ed09990e8600e860507421b9498e929914662c1c318809521150e864c58b2b0f02037400e83a1258e1efca2252c790021f0c38092c71e6a50947b08998a58f1814a0085d7258d500660f91b517ae422ca089420a58f24dc5088e7d96a60fe65b289b8874324f448391ef0c6224dc47b8935055a1ac400e8535089a39f41c187bf029e19ac26d881f11520fe441182b1017a45bc508909507422bfc0d289a29cfb007430287c30e0239f48f5d2c7263939f68da91eb29f64dfa388d31d045e1c443614dfb9e6a26ea453c4d10cd51c462e183448db7126c28184cc8c2b02f46f2940088cf40443dd401d803a4162214c05105f5050e13d86c2817b0d0419f80fd2375007687380bd1416262c3c189df0dc21ce4318879f003a268c214893516222dec0a1442987060e2c4dc82c51772379453a4143927a241c8f78631126a296c2d48428817b439c15686b10286263c5118781126a296c588893716a623dc4f1844d0e7216a48f2847b017a15941c887c316f61b6c0168ddd0c2a1dd423388e88db724d452d8b11126e23dc4128711212e24543ba846789fe204205ec93716a611ec4f191e51282201c49a8b11127a2d8c58f89f30c22184c286846710221b6c42188a705260e4c1df87c302de09dc0fd80bf017a2ccc73e918c88cf278c1fb85e329bd050e8738467132a))))) (q (q (q (ReplayFast.packedGroup 6 0x1054353859f0902249c4e692b50f4a0d24109800b058e06c42238dfd0fae1f543108b992ab9084e7db91cd13de1f5c3ea92e90c0a1884afa8097042605d409c85c90d8d084e185821301bd57d66c08f0313c53ede0408fb7244f14bc0064fb781022a0e9ce94f0924f1b943ad87190fae1f5493186210b7a1b1c9ae92e88427084c17e4481858a03f4a1090b7074a498c01c4415803a501c38c84290eb647343c0893716a61b8c3728de90eba1b24358892715063edc005841529ca1e941a49227002e168c2408e3f0fa9489e163808705f60b1c91386c70faa17143be54bba0da26e27dbd1cd0f023edc00b85a32976105400684810a6229542254fb79f6e52ee25186c725034ba43eb51cd8c361f527dbc087126e24d45a98bcd001a14c416480fb00c2173c04b80a90c0a27bca72856f20da505a541d4070bae1e0c49b8b530f465392493c6e30dca37a4162836d2592489c8b582fb010e0c6229ec52f124d10a68e6801d280e1c642d492810852009c01293a5123e52ec35384450f0224d45e68fb70b4e2a0c2b982c70362500431094110b9e142c878838313be1e0449b8941100e2c7c47b95f700c60bec1a4948d141614f45049279235257d2afbc5432be727341fa8a088ae7003404085729f6f00949d280870ae60b1c0d8923a8ae7551400693750592173c03086050c36025c4f78f030ae63edc4f154bb803a1c643609281085200949d280dd244e52ecaf98007058e0c646b555f3802e1ac401292e92be552ee2148025003a1c6494093a5004e4734a0385a92bee500431094110b9e14a48788783070624d452d94bb29ca1e0c49b8b5313de24d45e6893d120e222c49f95f913720f4c15d8f5cabf3539473ec7831cfa24daafbc0872a8a4dd400685cf0592181430d8061012e1e0449a8a5b179a27bc78194bb93c652ec4d955f58f0224fc49a8bcd127a241c49b948d13de0f4c50855f3803a43c43eb8da11c7e1d8c9c455938c4251fa214d1cd003a564ca5b87191e0a06ec48f86c10d7e549c1298428ab27007438c80dd239a1ac436d802b1e0a247c36086bf2a4e094c1288429894600342988429007218842e743d38a1a282450583d313714a068e6801d0e320b14ac98027004a03f4a1092c9216e0e9435f823725024e72ac9c01d2be24decac955f18e3200acaf7c49b0d7d564e8e680dd0d621b6c015801d0e323c14117836b2bce298c00651cd803a4734a03c7df25cd473623c801d239a1ac4af793a5280e04dcaf882c72b2557c609b800d0592564aaf7c2c5280e04dcac955d3815200329c4c5a309014736353801d239a11e49d28719280e04d409b8e310d82489c9c482faa80f11e4a5b51cd8d4e11e4ae382c5003a52d4a5b437781124892134c90712461c1c90182690e85007600e8a12855b04fc0b7426fa9e2422a00ec26f055a0074ae98a15142e1c0c50c87e90f0224d45888a53137657b4af1940684df4734510801d06ee09bcae955ed94ae17d4af5ca730f7147368e68a0aabd33c542ae51cd855a0074355844d2ba60ddc8e686c914ae043c4d195e9003a2832af4c7810e0624dc49e88f71246241c56992790e822e9c0d384ad09a23ebaaf3c22f2011578e2f993470f6d519e141819103dd0f362cc855884df289caf183490fd209bc53995e684df1c0c31889ab13820e2c15a8a5312b6256443a8c8b104e222c5d08ba7079a519c190804b030609bc3fc886b1e8632b2af3d3472bcb17cc3da55e3803a574c3f495e314ae17d43dc55e38f6e574a912c5232449473600e87e9239a1ed4ae955e187223102aefc63118b947361bb95d3003a17bc53a95df06920dc43c1893516225114a1c8a1f135227944df86310f020e2c15a8937126a250429d88d71622201c0cf8f21239a46b2aefc01d2ba61fa42fa8de6abb71bbc44882a125f61b1427687369bf303f46fc92c8a93f06eca4f4377aba60074aed420ba36a009c233837705ea0bec1058081024e00342e886bb032d57760438a56abb71fa4973d2e722b157664798754aba7574c50955d7a5fe4c72aeacb530f4a479446b8363102605fc42681a891cb0b5c32545e9804623942f455d3855a282400e8a0b142257462278a0c9dc728a477189c29b47368c9c555cf92ce2d944bd55cd93ea113c4fc55cb8eda3ccc36155c58b3245fa1e9c63111ae0b0416188f709fe179440788b32b8a0f4c3f755c98dc62bd2ae3c1c5031a5682ae2c3ef0a6e235c16182c10fdd007600e8a12ab8737a4a0055c185960d12addc27b0ed956e61428340ab6f221c18455818bde2f22ab7cde90e3a399229dc8f7171e14ec46b401d803a283aab5ca750b7a537200ec01d20b14b5616b8b328ca7396400642759c7626e200eca0f055a194c00e8275141146b61a583b884eb181413a86e101ba148c2f78c1f0b9a1eec8da87b52116126c3a98a3328220dc4a2542758d4e1b8406e8275141618c43c089370dc21a9c8d692d50a161ed43dd88d70ea638d4360849b04a6119c015837325194b563c0893d120e4b544e68cf113dd46b637086a714ea46b42e08e352ade1b128d6c5d7235a27344ef83f5118909d630286e10a5209d42f78c1f0b9a1564845849b0b1e119c78a4275941614a43188781127a241c49a8b110aca16a48d692d50f8619ac901814f04ea136c41252d58c0a173424d86e108ce) (q (ReplayFast.packedGroup 6 0x84c9978445163652e2997c4a3236a4cbc9d250fb8a4654f487d557f81ca0ca2aa9d4f52aa60032abec5f1263a407477b82510d81557680e915caa7b06f477b45378a6e284297bd2f70fb153ce213842525d552de0e38d4d003945a62508d288a6f45a40e386ad03e200742d487d90faa4bdca5b87810a6e282aa5bc01d038e45a43ec87d5051a1cbc01c815d296e307a97bc28d0a52084c56492f700714bae15d92ea8a6f53cc49b8b530a6d53ce50b8afd137514de31894f316a651dc4df8a510a6d53ce918927f8d9641b229bc63116a623dc4df927f16ee1e9429b9278a96f175c3c1893716a651de3d187a706a249faa3ac5290b9e056caa7541f858e507a918d413246145a60e387ea954f41b44df41c7838e283a4abc4230ae7538c5538c4a838f071c00e857312ae51dc8b449578de2255a8b4c1c70ae6007438c86df22d256b4360891f046e00e49bfc3a5001a43c6298937e9bb72a7401c49578fbe376a2b9c01d038e1a642b984818e321b7cabf848128e915ce00e90f1038e1a6434d93f70eb61d4c30d86210c3e1b0435f94f5094617142de94f30f0224d401c8bcd045252dc2b98956a9e723f44ab54c783824c7447e50f1803a43c40e393f7290200728e5c14d2395520638c86df22b951e660f908b02ba512a8aed2d30d82448c32e46f994ea1be48ae5477a62231bc3ad8d5ca337466c4a651f189424c8c8f88a54a85f1284aec53838fa64df6142931f0b7a2f22991cde9123d071e0e38a0e978b0d445a9888b20da2f1419052318576235a29bc4b3048e048c2f385372ba943f687e89cea42b292433742ff8cde0bfc41150fd942a2784acf89f09f6f278c4ed8cf1138d2ce6294861b239a498c87887270072084e30d816102ba1754aa789d4838f00740e3875b0426357438c93110fa90fce1d186528427071c6f4810f003a1c643ad91cd0dc21b241098781126e2d4c3ea860507e61a9c586cb0d20da5392586c9bb137a18c4a3b43f38f0224dc49a88f7171e2f3436d8a231436270c4eb89ad29e627e43188c5d24f20ad499185170a32067c1f98a608db724dc5a9906d126e2d4c5278998882b51e41e9c5230407173ca258560838f0f4c1019581082a007410983d304061b6c3b286210c3e55fc38c80dd161a1a9c01c9401038e0dec5418523001a2ce47db94b696730dec38c94e10fad2c3635885050eda249e15280388ecb1c644a246db803a2ce4101c3d301ba084c00e87190fbe1d8c20a837b0db61ac4493861f0c421f44a00953d15063f9c01c800d040600ac041908a84071d9458682290405249e20a876307a6148c06e801d0e3243f48da85cf1fce249a87ec01d0fbe284410985d72b611b6e00e87df042610541bd83d301ba1c6435386db0c3e1884a0081c7128a2a0c01c92c70a460034586802b1f6f03ec041855b027216640ba4b0d84524e0a36dc3d3258e105429180dd003a1c6436d91b50b9e249ea08944b21151b6e00e87df0426105435385d70f1224dc5a9956529c910561e98523003a105498e937d2b222a0c3108b0c89032ce430f850487a7007438c83d30db61a9c59c861f0c4200e4152876d2b961414114957c87a7249c36d86a7042600742d487df0f0224dc49e8935127e2d4c4838bcd139a120487886050c3627bc7db9565137228241a887a50dae0f4c4ef4fb79446567c4f44a83894643f2240c2130db61a9c00e8781126e2e3c58f89270fbe0dec3b180dd0e321f445418fe7236a1204a008f052822055ca5b85cf02724a3428580632bee27a44ce91a11365120600e87d1124e1f7c54192d30901378656e89a295071c6423c8d3d1f6d249e00e87191bc21c6449386c1046a4c448784927874a1f44a0095ad001a1c4629892308db7084c00e87110db629d462c46db803a084c358892715061e2449b871101ba1b6c01593a511161c6490a800d2802188436090f1044a0e0ca72928d13720d4419052158f1224d452d893d120e24dc5c7853101f6173c30d89ef0efa0ac490a54078f124ad649b8b53250355945085215937228245ed86310a2638444c24a838426249c388801d0e3234f454192150fad34f636086bf032a34f2541c01d0426249c3889215150643c290ac7191f6f4ba4360492784261c4400e95f101fa00744939401074a3332493c01d0e32249c30f86212ac21b026f0d26315661f5a541c5bd1c69249e00e90f1156612849ba85d48e23007438c87110fbe498c3ea87d70c4250bc2de8c588e23007420a87191e0a071c1bd871124c61f543eb862129c200e2388c01d08f210541bd87191e0a071c9c18229262212068da948121e11056a63801c8427007438c82130a4610543ad8de90dca1b8c2f885bb242a37e47b284110d8e002c94044158426037420a84810b7700946f044818d4e007424080292be1120601582a726f61c64240825314e112060dd8f0504c608a40f7848105f60b249ce8e448903022c0428019001a0864214c2e5197d105610986b1258e105490a802a882b007410986b101ba4b1c38c8f05082a120421487d729821f52240c5230ac22f5c5414429803a1c6478280dd0852251487844298d622cec00e87d125ae003418c8942882b3c14162942122de579c38883a3074a16ec01c4213803a501c38c84290eb647343c08935179a24dc5a988f70dc61b946f4875d0d92) (ReplayFast.packedGroup 6 0x1f643ea821316da2afab03ce312c0b28342278a12ac070fd44ec56019c621abc294820b0b2257fe6d1877caaff095c12c82faa10714341fa8cf11796240c36786cd2afd35f62118cef19da184c38189bb29de0d4494d8a532ada35f436986d112b625642f28c8b1116203c3389083064157f650b9579aaf226eaa24c6cb089e27aca2489d8aa6354c44e251eb942238c410591eb0d5226e450489df141a1b2c4e69449a892348a8f5c9b9141238c431895fd23d61b2c836894d110244ec318850d28c147ae4c8923123d557f64f29001130954c6a9889beaba3574450455019c02209ca804e319c62282aaecd5d913f138c610586a30d2e38c4afd8a090d4a1a8c4dc89ef139a262c21186310ae54296045830f0b364292afdc58d2bc957e66538902ab6f311405095b711b132264c3899f056a3222911c86d107d33561fa8cd497630fd45d882b1104623d44618ad52446150a5d8c3f505ee0bd40318199176157de0c5800c9c63082c35195f71c6226e431886a5139a53de4c589ef13be108c28694f69c63082c34b8bdd0d4a1a8caf28791286e14a47198e3123f217542e6812b08f237a497655e58a5257942c14e318a5238cc937858928e214f497985cf2a0a126c23c8603026e38c2afbc20b0d2e282266ac01107323352abfcb1f2afe319aafac009015d57c61cc89b2aaff55fc2a155e58b0247e497955d99386275c4ab8994abab1becaf2557f824217a2a7bc2bb29c33cac62552f38b9a4bcc2ea54b78d72065aa3eca750b821bbca2a5475a36a54942e7420b8416283aa31c94d28c30aec41353c385760d4483683852785507e14a87071971501637e81b70cb94eae0e0865ca24f26fc6358980a093287c434d4e313211fde5ad87bb0cba09741bc45378bde0f4a24ec03528c108f601a8009093a041c2ea423b9bb2173c10bc25d025200aa105c537038e082c35686e727ee19740cc8b310f1224f45b18217126a296c49b8b8f187253da10bc9bd137e260414e9048841714dc10593f70dce54f432e8a75274a06fc0d98dd906f204a4a3e420b8a6e08ec3bd852f0a4614c43c0893711160f1410b800d0362082c52b940508ce0d2424d85d10d8a039411293aa842f007429b82170e5e1cc411d85230a520f1428589b9007208f43dd886914ad08f694687811282201c49b888b171e16a41a488d729c20c848df8fef064608f43fb43c58a6214bc53a85c10dde0c7ea2a800c8477085c0e386ab0a6e08ec2e785cd01ca126c35b877d01ba1eec23382b100ba0d2489394750f0624dc445831f13725384191431f878a439a11dc01d042e1cc439781c70d5614dc2f78a750dde037411d8e3313720c7c3c0893711160aeca7093e10946298c2ea82252afd0c7eaa7831f271302b401c423b8a6e29d411d85f50bde007410b85a9283e4bdc6f38781069224dc4a08b8f1116201c94689b929c20c8c19093890fef0b647a3817d007e044c133c3b90776099c09e87f6a83f14dc53a86ef0bde071c35587b3251a1e0c49b8941171e222c40389b9283e53848bc541f8f0624d452d954f012e313a18fc3a10019085e00e853728c6085c3bd852f0a621f543ed92b7063e34b452b800d0362082a696d5ef08cd0c7e95b85290f0224dc4458383251a507c6968a570f620c7a696c7bb0d820d2469651e38966478a18fc7811282201c49b928d1116142c46b831f237f269431889a6863f0d2c1dd8f4702d2018c09c80e50b9646fc18f52b794ea17044794217803a14dca3181c70d56085c00e8537038e1aac3c38941100e24d452d893711162e3ca31928d256e507ca7094b70b9e03947af9389934a269c4ce9389133d52de53a86ef296d53861c2941ea96f1f543ed87b3070645e2a0fc9bb137a26cc4da93898c62144a95bd28d296d45e64d182b518720d2c8d6819906420a4495b4217abaa085c2e791b514aa173424d846714ae1aec07b80fb001a00e40f0941e842f4b9c00e8a750be61ebc3d981bb01ba3c14a7080350a0e45e429e800d05920bec17a807d042e4e22a70c1bb0fb653841d355d5a82a0e84a5cce33001a0b2469354b7aa9e368404b83830609518e29185ef0b9e10548da85cd01ee126c52b94109c0b25348364b1b8e5e3812434c6b701ee174229bd4b70e0221a4511853716361a844ca8781127a241c0e8893514b600743978731007204ec4e193f7297227e415d81d7167e0c1c338839728c521a6434853716361a84a5b801d0e621cbc9fb8781126e2d4c01c95910cba448c53195d50a6200340dc89b91b4e268aaeac77d27c2063c00681c3020211e42e755b1a36a11e499754b98a520e84aa7877d0072056c056800d0baa063c35b865c90d314dc58d86a1296e0074398872f0e024fdc29190fb297227e401c813b132a270c511877d05621e0c434893d126a075c5b58397120e296c33883070c72518aa5cc01d0a6e4fdca5b81c70e5e1cc401c95b10a464f843c0893716a652e2824d049130156c6291932f0dd63bdcad6c25114c543ee29183a10b16553c928855f1c4e4e2c01c80ab00b2023a58dc537296e28449fb801d0e5e1cc40e386b321f654f458d84490a7a1e0449b8b530072564432e81bf0366003429881012912173aac8c6c9203a1adc3d180f70bae1742a5cc7eb258755943ec85d72585374e0df8dd30f452c6e00e85290072))) (q (q (ReplayFast.packedGroup 6 0x4ef21e4d4ad0aca3bdc2d489b313c226744f283510d9618c452882b51f8625344b588f910ea209c0328b770c8e0f2428f54ad9dee28244ef8a0b293f283494689ef134618c4286902914a1499e15d900d29c527562948591007205740b089d50ba93bde5ee8ef69e033c044ad503594222824b028a0a9f87082c5f04ef79dee3f0c9338529141628444ef89b914260e2c1a8903513464a3479a9465062225c281aca13061a262ca71903510fd499e7e18a0b142228244ef89b9142627bc318838b0a1a499c4d1928d24f7209c7b05267861e49ea7e1cef71f86499aa32c0711f173e2c7b052679426282c5048631041651949338798a8cb277c4f7850d137249ee4b882bb11ae21fc8db52679412284c50586311422277c4f7850d0b3a27341fa89b907160d4415d9500842f3c2c17b82f906fe085a7e1c20b0f3216445c34f0b80a2049c0484ef78bae16a45058a111412277c4dc8a132b5e0fe43188351071655b426f894d128e1c3c44482bb1a3f0c8c41381490a1a209264ec59524652a961588777154a0bda60fd1230d892afe31883f51f8522c615d9266842726e44e6863129ed082e10588b10426148c6a885ef0f16157460f8559024e295c06e42139162082c68f8213157e1f747854abf8416084c68f88b10fba3aa49fb8ef6842722c41058d1f1a8a1f743ec828d0e021e7c2d48abf0d521a9410983a702ba51242eb8a0b193a49ec5044c9d93ea274c4f28a1707ea33c464e8c66919727bc4658970957f22c41058d1f0fba1f646a2828d074e057455f94498fba35143da86b70ba12afe10588b11a3e1f74a24946510d21f6494683830bea379c1a4913d293e26049448abea93f21a4a0dd49d172b506c5ca8bdaa93b3a244c54ee1834a4dba434c991137e287c50b89a91dc221a2a32c8b119ae347aa24cd1f1162082ca0ac7dd25cd347e458820b27da347a77bca7504ba3bda9f6c69f286e1a5c881d3f70dce2c5287dcea92baa404268fd0fb04164fb488186a90d4a2e1caf285d70b2a347c50653ed9162082c88186a90d4a282c50693ed1411347e5048a1314161c0c4ef89b9139a268c4b8807114a629e468f53ed8f3e16a450992878e0649ee4ef9083939a420c4f74fc39f8614fa739c6311ce5440ea1b90fb9162082c87d86a924f6282c7dbc1f11f6d43ee87d8a0a9f6f440c1688a09142626e4381863114a6256c6458fb70cda273447c83f515aa191c124817b0576415c413527b84160c3435488b1170e57942f985f514ea1654808949ea20738c450650fb841622c47188fad941a3cae5048a132af6262a718c7e327da29d47e44abf853a4dba458ca0b157e38c410588b10d3e52bc718820b2c1622c2475c8eb22893a4e7958bc691632afc718820b1162148c749858d1f5a084c94686a9282a4b142ac855f298a4c740318d7d21f65274a9386c924893a4e5088a091c622afc1058e930d5222c42cb85230c62440c365928d293a4a1c8368351129a23e404a855f00c6384a881c9bf132226a40d285232216440c5d54e9394223a4c50451038bae1b2406e85589d27440c4588fad0a6a2afc2d486310d964a3474989b5133e0d5c3d2894d11f2209c9e18b770c8e0f24025851f833e147a749c9b9251a1b2c318906d129a253c4a388811916209c13488890a2e14647498cf10cd619b44cd842723d70e14a324e93929a23e45bb894711121c043ed8383134650d40cf81a71d25440e7188a0c9f5b580450848b1957e38c410588b123d614a410986a92a9e025ca628d7d1a7b34f4afe4d7da95a270a69ed28d293a28343658cbba0da55c44a642138a52084c10548b1841632ec3548d3d157e38c410585a911622e1e29485cf0b9a47e4a3848b1a4f654c4458944913c2273c50e89f10a1a35f2458d53113ea28ac4f29413142e274c4d4863107ea0e2c15a8e811c022e1c45889590dae12c42f28fad220534f669e8cbaaba328a43818a30aa5f1754479805d020e546e01a952e9a7b082c35485d71c6211e4a8d95e50f2257942ca80192b7e4e94294877d1a7a0034976805913a934f60ca818f1a7a064c36284ed04320a0439b527b9452286c4f489d7146227e43819082970f54c4ab2894d128e23e4588927b056a209ca098b871e3549ee93d89a4ab7f132c37f551b9422574451589eb143a276495389fa99772afc718944728a2546c2279578957f082c55f852319764fdcb0695bf19764fdc55f931d2c1f070477b560d957e32ec9fb85bb1c624fdc80e8b14ab7f1564a3c878b0fb132ee65d8abf04160c3435485231c6256fc7b294ed01ba173420086ff0aae4bfaadfc20b0d5257ec18685230b765834a508bd705920214adf931cac1b14f411e844899772afc1058e310d5e58342918e331976037420383fd0dfe098412f8d479956003265dc5231c66165c2ac855f0bae02140068cbf25ae14f415887db08321c04b078cbb1386286c6a38994997755e45d28cbb28ed583e4df8991142e351e1c286311a8d583655f8e310d5e148cb0680dd080e0ff437f826104be32aca50560d9c62082c35785970a46157c0428e33001a32fc1729430957f28447188abf0416582e34f9609941a44e44dc4eaf8a523abc9f05607858e4962a58c70325352c5632e8b15037252c255fca1123d62afcb00d60714112afe294820b2c021aa4109d5e50f16) (ReplayFast.packedGroup 6 0xdde2f88376a7030094ab743f38e620fca1d0c52f07414c9615a950ea5af4b5c8da51e9858e47a2979c26127014bbe2939324a50f1484962512b8aca4f5a873c52325dd40a618d95669e0f17bc8734edb89de5102757c2c72725361e2ab8d869ad70f5c8954b4f84c23b6a4eac811101e29143f781d98e0e0764336491f8e0a29121bec6df123d085e01f8f44842b40a4ab240cd8416085c4ea8eaf1ad614a406692e724b238cc1be95e50f1e2e1c53a87b30f5e08545a78a0b1e5600340dd82c905e92d3e7578a0c86fb14a42c885830f324bcc8b1927106fa1222066c9b914163abc10b820b1ad60334af285952836283438189df13464a344b8834b14a62d3c61242158a5246d425193a51a4e17d4a9740cd8a5216442c185810f321e4c979843124e2126c943837d1e0e03341898fe9042a173c53a87b30f5e565c00680591a4d4a1e3738f871a4e01640c782ce9ad73abc10b941b1ad616a4105879f183e283450592871411307e3738657183e19626b5c20b289235aca0d8eaf141a26e4879ca0b13de1c0c8795449a836085c757820b289250e650689b928721b9c32c819914a6256c43a8c3913455126a0d8eaf1416283450489b90e0618c44ef89a31e030ad4780541b93aa284a92cc6e716621962916c52f159544364ed8c5112d543ce529895b11023f0a780ca531e0227ba757c217041611f63f18bc91bc211f42ce879288fb1f8c5e486e10f6e29d47188de104b21da438e877104ba1e543c9831308fa08740f7947d245934ee3f18d3a9bc317cc2fa8a7517161edc12c8db78ee2380c28249d5842e1f74973821704161f743c98db713aa1e546a287d9051a0e0c1d3815d289217cc2fa8de714ae0d248078de1062221a4a0d89b89bc34a344f789df13462a044b84db799ae085a69dd5d50de2403a133cdb713b5085e6f082670a5243cc10b878f2bfe579210bd0f304ce082c3c985911a76275413385291d5e085a4eac7d50fb22db439889d49a77099c10b820b0f26164469d90f384ce085c10590f30a5256c43be8acb221a4962a57c7d50fb2498c39389d4a1e7099c2948217041616443c985830b02025c21894af0fce4bcc3be82b100b200340c781930cb6196423186c90dd61adc3ed838321e60874a628d7d298a282c65dccbb137e2604a5bc36103ae23ae14e88eaa95f099c29485910b0210c410b820b295b14a42c186df0efa196402c9259831e0032757d5b1170e30447574de1a4b2099c10b85291bc14436294805d00b22d84886525984ce085c10587951c2a496413382171c2a14a410595b10efa2b2c0c782cf00ba01645b08445160549665d587e698a71464629516d837245b2926c4c70cad381625985e8950301c45404bab975634f2671c1d719c632525b3c0711a7221d45b38ebd05bd34f636f86570cb2231ea348a5c8f3b0c443ce473f871634f2133ca11141626e410588c70e7e49644638267042e082c69dc6df0cae1964a3481c103724bb2463c73f1a761f9c4dc8f350416277c69088c69a77099c39f8217041626e479a8bab8dbe195c32c9469037a06cc976473f8e7e26e243bcd430fc2493239fc73f04ce085c1058bdd10ee0c3c28f81bf1a7521de39f8bdd04ce082c2d08b1d0a3d1cfe4dc89df04ce085c1058bdd06a24a344f789a3139a2834286838508462eac2eb91b5159621dc0cc84f926de4de439f8e04a77b06e45654d3ba61a3ff4565877b0dd64cba60fd46917eb332c60f4877856a0d44565819915ba4dbc43b887517ea253439e8a4e9a430c443ca42679372082c69d8d6b0416085c1338d3b1a4249663f38795061a147a690c97113de284c1a8838518a20aec44086df1a4135ae2ce8d6a9a7726e4133820b1e6a245c2ce9232922f277c463c971251a0f261a889a30792284a2e0c30f1af1099e4dc8bdd042e082c46389df0b82245c9de925922c6099c188851e97572eac75e8d3b2ac94ef660c850709ce450a92cc4870912401c2789143893a1f6a2e0c21717ba277c463859d0f1e099c6f0877b0a6214bc92c800c84cf0e141a88267228614bc29893bd251a0dec1908323044a03942e087db21f21cc401c928d277a0d4419180e5141a02c41058167001a05dc09885d10d6e19640d991388b831f3c36386c10b824074a4fc13902ae05d2133c385277a4a341a88a0d0646039413353bd911a22044f78fc398a225c2133d28d06a216a42e785d50bae12f43019565021e25344a389531a72222440383210646268c4f78a7b0a1a209c31c92c104cd3bde1888d78918f085c10587950fb21f54786828d13be0e9c0ab815d118e0c340f68de10ef614c4297800d037252dc32c4de1ab624f82463c37b0626378428585310a5e450c00681b30cb2196c80e959107c604e44a685d7118d37862e785d50bae1adcab28659129a066443a8de09ad70c3c3cc4d3d86a20ad4a324c51857631421e4c38b28c9085e5088a0b0792085c1868ef72c11147e89c8a0c842f28241e4820b0f323bdc4ef89b91416283431886cb20da253447c8d2316ee273460481990b3a143441382b1042e0bd417c8d6b06fe020429886030b9d0f2677b8a0b1f860f24504851f13bd0f262948ef70792282c2ca83110b06025c69e4fc393be527c50443c9941652b41058ef7193257942ca83c91412147e4dc8a0d251a268c4b883510d96)) (q (ReplayFast.packedGroup 6 0x3d3c5274dfb894256ac9914dc58066040c2e785d5097a383c3018345026a4aac6d9c4a32679320eae689f099031a7c7fe4c77857639ea0a6c14d141d2f7e0df916d042517963738b3124b24fdc32e447d94ea173a109c223043e09f40f7414d941626e41098631029a11f42f289a317be31dc5044bdf819a38dc30287752052284c5088e3b178a25622f2c47d1346505406686210c3e18144f7851f13be1dd401c8a11070a1cc45e285e510fe3f0a28fc631141111f6066860508fa268c3188a090d2e1b7c7fe8a131d5a262a23ec0cd0c3e18848d3851f0fc2358c23e86310eea286c4c695a70e32538c552cbc510fd147e8df847d9e0200e2109ca0b137205344ef8213154a0334302851f08fa267c4fd89f517aa256c44094e3130e32048798bdf1f6d11f60a689df154a0334302847d1426502415d8c9298ef4fb492c447d829a03344ef8213154a181463b8a1321e60aec5ef847c99030c34066862b27da06fc8b681ef04360aac12d8ffc98ef28ac5ea923112b12a9628f87dd25ce268a543c30d1b89255e63b8c728a3f033430282130a3d22c658f8b5311ae32045524877905201d228fca110a3e27bc28682bb150e320a28fc51f13de268c5bf859d0a1a21dc4b84213819a084c4d186051162255c1878d798d4636ca4abc9ef057611f2458c97113de143443bc2bb244631ca109c0cd0c3e18843f0821300724e0c46542138fc2033431086051346358c10988b10fc2358c43b869713e226344ab89ce916303343f08d630c0a41a435188b113f226544bd850d2112538a458c61f0c421f846b188b1119600e2458d3ad074e09fc6bc86c90ed1084e10987e10d461c643eb8383074e09fc3b486c91af222c44fc4d79a0da2534a3188810a1a44ea0a6c14d141d35a639387df21b92eaea34932c907f03ec09c4805a1b241823cec6a50f3915ce354879288fb143441f88d710da2564acf8e3b13b10536a3f8573141626e40a689ee87931b9c78e91230d8105360a6847d0c6220141e449178d3e307a402c2d11e6a284c504869f28710f261688f350ee6277c30283c917be28347558a1287931dd41688a11079225c223ec14d0c620b444028d3b08fa37ea402c2d11e6a1a944028bdf17562822402c2d1122e28420a6c6210c3e053431887dd00722824373873125a61f5a0a6cd6913be188430f8605137227bc2d4814d00722844318877514121cc42f2c51f06220e146bc8bc5139a2344acf414d942227bc5068971029a17944024d698c42187c31890828edf1dbc6b48768a34f1f8438c8bc90dc253043eb508380722824780cb35119515ce2b98a0a9b3f31cc4be48cb8fc21c9c3eb45738ae626e22ffd573125915ce46589df0ae617fa5efc59d002a1aa472f862f02c605646dc45ff942628343818f008ae751fc46589df17be181431085ff0ae627ba687c53905b515ce2d48d9f0696143450887dd1e1a327c2b990830846343c38087d70dce529a841ce89130515ce4c8940d0ae5367e1a58a110fba2834a4e879b14122734841838507ea567c54588d111b2175c47b8807234e191a2ffd47f13be18144f78971069617fa64fc3111b3d232e46589b8966b1b7c96948cba8fe2f7c46582d1142211f479a48cba8fe2f7c4658d3b1421232ea3f8bdf13be232c8348b34991327241a58c88966b18145ef89df0c3e18843f08c9f0fc22f242f985f514ea14145c58c5b04b22cd43b64c9f93f200e450d89d70e4e0fd4acf87d711a209fc14288f7193e572a465c8cb142143769be90dc91971f8446555318bae2f22465c34b056a2f242eb88caa96309643b64d3b8d2e34ea23ec6a508f934863f186a51a4141a6351859d1a852f7e4dc8bdf0c0a277c83494b113de0ad428688d7141a2344acf89cd1af20c4489c54b1a9620ad44118a0d1412251c528552f8012002c167550f898a141a5efc9b90c0a0ad45ef89df13de1434413895b2a0338ec5094bdf8c3e18844ef87e10e321f5c8348bdf29620ad4411894710e200e45048a4f125a09fc364898b0d4a1da2834d069296314344f7506986a20ad4411887114f52f7e786848094f730944b8414d8c7218dc2868a7b0da60a6c7cc894d129e251c5e8892311122f7c2b8856d0e8a52c40a6474589be134c3a2414d829a185c47488ed10721ff47a683871ebd2f7e33191da94f70d2c15a8a7b0bc641a4a80887107162f7a53dc34b056a1434613894d128e34e45e8888914f61fd441d88671e8a3d3407981490add54061a582b50a1a41a43fd880f10e221d441e88630fde22245e6894d1e8a3d3479c911f2a0141a640790690fdd54061a587a516ca12dc15a950102920e261c48f5eaa03185c47488ed10221ff41c38f5ca9ef01cc2a054c78d9e069c569547f819a283aa32c36128c945967cc9164a667001c9994a8185662a029eac6ef29b94e1618593d4a5e7143c9c251cd969e4bca609d3e918253c8639491cd18f62e7c3ea862517321a0401c82850d8e4b4c25f80e6809b3c840264df99bf200aaa24c523298d4aae08292aaa6674ccc0855441ab8a268a792c4271e49506e2769598a68308dc9a0530983ae4c228abc2d122ad076631c81d8a3e3187c8f8513f805244fa9edc16528fd4f5e00593daa7ab14849ea5393801640ea97ac61b25e9491615a9244989f0acc6274eb998263ae26d1c77b1b45) (ReplayFast.packedGroup 6 0x1446288877f0a222b3458a94470bca52fa58ac511001e2b3406686051b86256c440943720922c542c8869d20ad121e24384850982141a58acacd019a18146e1851112ba248ca1b8a0b0e062eac82b93f7220641f43648b1497572b3428880cd0c0a370c5058be90e06003c4ae8923286e1864294857b0f1e43ec83e86c91c662eaca0a507da55e449a82bd0570f252fa65f4800f159a144406694372c0e14a483e93f722061f9c3cb857b282b14f4a6d507d8f2a415e92c87e6a09341244df4d2fa9c626325f4c51117d21dfa5f0c30f17c12fa600785951a5e2fa418787e722061e62697cacd286e144656680cd0c0a003c288859116fe4a343e48a131b86256c43a891699870e4418249179372277c4b8907d13451f263548c9c8a23144456680cd0c0a1f2400c90350d3e4fe45098a1117aa256c4ac887516a6268c4dc8add1986293a3e4c7e7193e40d2288cacd019a181482b89171372282c4ef8a09141a284c4b889cd1c760e2c31882bb1a5e256c3e4851118ed4fe634f830d17bd144628888812121415e56680cd0c0a003c2ca8311119e07c49fc82d1142626e450589df141228344e68e3b071618c43e483f512b631dc0ed88f90c96191c3679056a7f3284c4dc8a0b141228344e689a31c760e2c31887c91a16256c4ac8d2f083a220444591ea8cbf06f432f53ad8cae1eec2019346a67b17d453a8b5b1be92b36007852917e22b32995c25d03954c3e12f81ca9a770a04110438184c20e0255dc2611575105e2648416959b2b3469d9034a33316442b94d3ba6fa34ec0074db38f664d1c24d91989a77349c57ac52905960b3400684a315ea295c3d7900a95eb2a0cab58cce959b003c294877d05622bd43f38d3b13c626744f289e913d61c0c1b0839119221f0c2a38acd193e25aa69dcaf50fce003c294877d056234ec50589a3142636cc1c89465192225c464f9408a3d30e446484d3b94222bd657a86e7268e34ec3dd50a196365372648cc910f8532de25093750ba52bd657a9375196d2bd63748af49f5b14fc15f82bd214138263f08d629aef0afc3fa477f9f5a282a007c77f029a003c7048d770e370b1411b91e927f21c6c01c8103068a57248b74bcf8a1a2f3a053c07d014e01828f4c71d046a4fe2704ce090efe053400791e92112505499e4df986de37e4af3800c9bf329d45dc86ed1bf147a63bf814d001e38246bb9035046e001c162836f22ea47a41a280fd14ae1d5ca5495c69aef1dfc0a68d77001d2aee37f95bf157536463798d909c1338243bf814d001e0b14844877d23a2469429881ed001a4b6616281b9266d4b2601281c10de938263bf814d001e3f141628e090d2e0df493486df18de19640dc81c1259250848b7802b26560ebc430800d0a62020495552c98936100c263958a9c13003c3bf814d058a3824a734e47861e3f3a65bc6e90936332c9968cb71c8e124c2ea810525b1469634f830d26193f3e162916f22e20bdc0e080870055382616281b9046e382437586e925913f163738fc51d57197406e8658801f003c4f74d3b94ea08bca6e94a91637170c1a1400f9416277c755877f029a003c3808d3b134636cc5098b1b141a56743f08abd24c64c3a58dca1106c22c6c3838705149e25344a388751102143415990ab10460b6c40f86370c723f3a6d9c7010e063bac50686df06fa196463786bf0d8200e412881031b664fec29882cd1b8a21840b195949a771c0469d86e7234a1afc3609469045e08dc53b51a58dce3aa434e8f1d0cae0ffc20491a5268e5472007c00f12b6253475589a30efe05345f68a131d52284458d8a4e9d5b0e3414a83be9bc31b248224d3d9bc2456a007c9a313be003c4408a131a7a50249174d3d9426322c4028bd11102143469e90a9275934f65098881139a0acc8db90f312e120162129558801f268c3bf814d1d563aa450888050efe053475589df1d522c6c0078b67a1de262a58dc6c921122c6c93d400f86c21ce464588ad0d3e529c1888ef7139a108c33881cd21124e6c0078b6707c6115a5b3c8751d7632b2402c9a3100a1dfc0a6947f1d563ab45b38a0d0d2e41a469e4b678efe05347558ea913be28344b88a110d2e2d9a934c69718993ab64d19269100b3aac44089df0a1a284c5068d3b14220acc4028eaca94f25c45b3c36116cd49a64ef8eab0efe0534754926928ff39ec4d454398c424fb61d287d8a4d349a464f87e1141949a643a8a1106c225c4612c2b318493aa63ee8ea92baa4d1a755c9a3141227bc50589df1d5649a450993ed12b650361c8943aa7db18c428682b3104d4eb6159839119c149a6934877f029a4e0e3ee937dabda4df29bfc2950e854df6af187b4a67b3f0c93d52699d5649a481a527b8072488e1d29222a4d33aac3bf814d1f8648ce5599223246300e4844d089059a041485b5223820633348d3c0330c42054c9bf50f38b3a4376354923282a7128c0a950898e6208d41f9908389461b1a7e1c61f21f212843978ac526ea51342ea84792b7e0cec3614fb788f256fa28bcc8b11020acc85588270a2e146480987f50cd61c1440f4eab8efe053475586f98fc61be48ad4f4f859a2184802926900c13aae4d18a1113de277c7558a131412282c28686311d593c063e287c107061c0472c4ead85660e4493d4eab8efe053473dd59d0fc2498c9878bdc9c6f)))) (q (q (ReplayFast.packedGroup 6 0x34754861d295e4eb2754c62f27762a1a6fdcd2b065e003c6fd862f150e2a5cab493ba9bf72fc419781031c1a00342518e851f6e1afc3808dfa9c1b058c0b28f4e9bf718142518e850bae28345088e1d1b8b251c58887c114252ede39682350d8e2edc9ce427d850209f433c4d2b801e194c007832f09de13cc33b803721352b264f8920f12e52ad64fd89af241e25f2544c22f0dca1b0230ac00d094634a2238c0271c190cbe30a82cb065e1be4007868b08e20e0c38d8717046e392c33c86c101fa07343648345069228443d288eb9d52253230ac32f08e21be4007868b15124dd46fd432f865e003c30a865389421cac562422b84560d1230ac471065e4dd4388877d1a560032197c00f0c2a1a443428693156a0b2c00580070ca611c411b88eb0a52463c0818345268219d40cb825d03960cbcad048eb8596003c5f88ac9007250ac98791128c2b11c455a82cb0ca6003c54b8ac9001e2a5c081803305960e0c11b834522521854a148b4f0d8918561a487e7001e1e4c294800b093645bc6e293410e0223ac221859d0c2a277a475c67d1586073447587c312b63aa64408e0f860637fe15989a29b8b1e543c9800b000e4cf478683131586078c0d9846b04392b265f88dc4956b2ad49ba800f0d0a194c2388ac9020a0cec00691b51f6e298a564c00f0d0a194c23885d50b9e12f42518fb70c064b4c09a92ab00192ad632984711513003c54b810316c200342988a88952f2a1c5cc8ac90cf12a265f885cf0baa383c25e84a30c06003409a82cd14972b34955465388e2194c1658a4b0ef923ae51589af11d6265a525c2cb25f251f411b87bb068a03f452b46538e22489c388877d0672173c2fa8a89001911c623886f921e2003c3458a4b0e4219dc21e86529497003c3458a4b05961c5c55a4a4b8df2003c8788ea91bd2003407e9375166d125e21e8a4a88e311c424b800f152e37fc5408fb6952f11c454b800ea1430acc4d24a97952e1cac8da865288e3125c23890a11f6e003c754cea925c3444c01c50a188e243c40078ea9236a00348508e58a31f110ca7e90a18e5a00e27f3c43327252ad633c81e70322563a238c471150317cc9a38a750bea295c11790a08c2b284c4f789a312e20e445404471956a1dec30a86ed093611c43dd4ab58efa41d455a8d0f8dde1eea544ca57199d2a1e33e91770ced125e00784970a52494c3be82cd001a4eec2518d0e892f003c34284970fce2a1c01a8037118e48b45448b1b8e563002544c00f0d0a1e5457785a116360c3c64f8e0f231d2a1e0078685092e1f9c3ca90f1275a3c34543831328423f9c2048a889fcf508420486e918323f9a543c4970fce003c87893ad150e4b8470790f11b560034a57c43307fe14f2970d0f11d5246d401c92e100194eb600786850f2a2bbc2d0830f193e4cf40058ec9080652ba99ec443275a2b2a916c4ed09d219da58dca970b9a14bcafb922c918f19e4278867c892f003c3428497267a3f149be86e71e3a231c3d988f116361b1299ed33d118f1b9c6ec865708124d1a24bc00f0d0a125c7e288c6a95f103ca2b9392a75b57dc33e48c78dce3c744638656892f003c34293d7267a2a5c00684970dfa4eb2843c423210d52a65128a2b135e52dc4cb54a7944628c44d689952ba20acc0eb8c90a5bb4b745664e79856639e2970c2cb25c239625dbc2cd176d51fe1c882b303ae1c0c6485465844a0a3aa23c9f1139e2854aa6898c865f45bc1978b4f097e1742a0ac7c517c61e92a07c2a9049e096419f538384be0722957c00b1d914a8e117901d0d894a7e4388cac94df449c5378656a3bf00a425f8a769907320c4f951a7a1ee0eea893c65b04be195a881c2b321393f0e4fc8a2313ae25ec41a89949d532d8408190f1199a00325b0c033006a054a066c311119d003e00785110c3603343f08b39295e1e4a066c00f0a22186c0668b6127063f0c00785110c3603349c1923296c3003c288861b019a14a4754925321122d848d3803896c314a43be90f906722d8287dc035234d415e51586cb143936a64d389af135a4a7c4d24ce7804e009437f4a898996195a288ca89019a18142888a1314162f544ad8be991022c564dc94e313151dfe4e194e313291446288877f001e2a2406686050a521a9458e8b87061a164450989df00322f7c71982130332282c504863117d11dfe0078a89019a18142888b150efe2e1ca1294bf1e6a4a8c8ef8980970f1a9464e477f8efe284a58ac00f1512033430e86190a221f8c5e48a750b7a4e0401c4a89801e14a45f88a88959b56e41a24a89801e2a242c885110d461e6458a83130df214a45669253170e562425195a90e3a42ea5c3c52924de160c1d095d2970b1dc43b3828105512a260078ce71426144454486f90efd2a2628886f9001e2a2458a8b85170e18144c591df13452e1e00785950a522e1c2c0858308f247e405593290baa03f49fd4b8593d2286c4eb83f5281d2c56509800f0a221a9458a8591163a32745c287e30efd34f600680af1b512c56509800f19ce2c52687c52928e217525f4cbd512b623e45048ad513992c5658a851097570acc1b0839116862d4c5c788d71a1e1e9a58ac6a5162a003c64e877e962b1f8c69e4acda4d21df41ff92de951314a493486df28d231bc54495a90ba91dfe4ef8a1112e2268c1c882b328c9) (q (ReplayFast.packedGroup 6 0x4e2c02c800d07060eac5cc8a9729ea05cc05780690d0a1e3420a86c90036038c2eb8063215a395451450f9812a148c394815321f6187c31090f90072515c1438e9d27f543ee3948db120064b5c22190f50cee5074144909aa1f3054c04a85230efa1ca430f8621128a2d7c2b094f100a64e720a9c5230efa494c84482cd167200349888152a1bb187c310918ea15b098c4d15045858a0eb41b582510689401e1ed8676a0071ccc8a14e958fc23a527c2c71f157939564ca8a1b138649944d64d95a00e121a69dc3612205098e1b0904505663e1204ac523012a494c13187dd211243ec698c0391673187c397942e82e705cc09681310ab9083631882b318960694afc409596720834105859b0f320c4413187e10fba28d4a6280951af92ce6106820b04c61f843ee85231672163456795fb1fd2173c2eb92e514222b3c04b89b905760e1469894769673098c3ee8a111a76365413187e1167136562cb820d0416148c9724d518a464a6498e95e89a77098c3f08a0d141627bc4dc8971139a108c62880a110fe220c442888116a6241c436889720da365439e8e5c97d3148c24e844917d12a96004800b059e32fa150c03922ee34ea106c2630fc21f7430d861f0c421f443e68aa5012a28d42cd89ad007235f418880cd21ba1e64499949b0be24c7481082a1041a460a150c22905420a3a04aca350b36148c5058a0d1372268c89c8311019a1e6450486310d962944922894d00c623e404a855e997701fc2af4a358b36148c8bf808b061e575c2cd830f146a03743cc4aa584c61f74508852304c6186c3e6877d056227bc4dc897118a20e145524b9594222ce67528a6e8ad325345a98bd10ad23952537c9ef137225c4628894986a2252443f47d38b2e4b923c8c59716fd098e1319089287252443ea84818e5e00e2131c4810a46354459c87910fb21f5410583830e621e4c1d3815d0baa173c94c8a110d6e1af42eb85f10aa229bc1bd87d30522098c0cc8b9529324edca944b95a51a253443a92f913451f4e3e9956311291f4e85689a28f23187c3109543172a4eb431081751aa22ce41bd85730032148c3e983a70f220a1413f877d128a1b04363926f203a172402981388f2335445ca857314221f4c31083a7172a12745cc828504fe006465d8b390902400c4a287911d4b28243658a0c8f23006459c8b950f2208640e4825f2a4d1e4600c8b39172a148c3c8821d0392097c0148a63082215840318ea52975400e6a8852312661b0c36493fb0ab2157c2eb806314221e8c752d28d129a21d4692cd25134532ee291877d128a4fec9c6818f226a15625cacb952872422465d90f9007132ee5ca8cbb0faa384e3978ab29977187c5594b95a6be2ce4931820b09023544a628d7d251a14d42d483830fa6384c2cb8aeb0f2e400c4348313172a02dcabc86cb278a491465d8113007e051475252638f261e5473dc59b0625384e2918e130b361e4c35793f72afa1562709cd51298a35f4946852306261e5435793f72afa15848ae80630d920d847094b399cf62ce49af4e7b9daa186c97b87d49673148c7198d5109022ce42cb879304161f4c4a285590aba387ca2d4b39893a148c2248b3917d324a49f04b398a462ce496b93e09673148c71986210fa60e9c142894527f6249e29e8bd700191206931936b0e322f7431084810d4a249c3b744819cf64dac24087190fae2ce493195810a464d04142827f2b961b24372931d27f615642cd8a0b14122fa4318933c97d3282c504863117d241b44da898113624df44b353fb9eca1b1a9d6c59b20992ce659c8ed4a6fb42043bb8834a6832af43eb8621074d2fa65f4894ca67b5764511530f97b626f297cc36105b149be34f93f9271a0b3a2b9c5970ae52bae34e8aeaa44f420421187731889420621181d701424204625520f8e5a45528c7c443150d103e5658ec9038600a42075129a45a0f6c5434dfb801e37ec06e4f4f8a5e128c9414ea98e5a1b1a706ce67137d08f62ea85cd025608f224bc00f0462125c31083a51b612d7e005803908861cd472646f9861e24ba24bc231092e187c91846538e6a00342198676892f08c40078cb316be194c37c800f0d0a2d7c0078231196600e4118800f0e664dd400684971a8a49ba5afc00f046232cc298810516bd32ce1d192da8ca732cc01c8653001d34aea8f83b8996708c4007800d15762ede54b92db00712aee399843d0ced2a0665987c08e2324341a246f98ca600e2118c32f001e08c434585c70df2305c75480388df3003c19782310d16171c37c860526ea2fc438b8bff151219e420c93fb039a03f4540861d1c1a00342518e850d7e175c364871113f63c6c4d78a310ada373c822471197aa256c4ac888116a61e8c3884a81952e2edc01c4711a45e26b22e3c4ef09e619da118c32f001e34ac388800b05961df469385c704611c46388922715761c44695832f1e9e040c0b2800d15022dd2878c9f5282615b27a7c77d065e4df457a862e9bf7132484c4abb9a560cbc0078abb0ef614bc29485c71e9e08c66fd803904620d1c54b828d0d22110c7264f4fa6ea2aee9298aba9d53040c6fdc16519992aee0078bf11a560cbc6fd8685157600e40818e0d001a128c7428fb70d7e0374339853c9577444c39682350d8e17242518abb25b937ee695832f001e1f9c6fd877d059a) (ReplayFast.packedGroup 6 0xe409d87bd21ba011c82e89d2808f16a477f804707c6512432d4047941a26e415d8781126e2d4c7cc893d115e222c4f78f31008e134c27d861711d223b447388110ffa45941ad8117072e0c8a77fca0d0f0224f4457893716a614d44dc8f9913de282421186cb18664afc3d2835b0bcd38f604a8143036e34c406c820b1422148c2f79259236a53b447e4d31836e13dc0a1875506d600a416280bd074a34c26fed1b50b9e11140ad8b029b03148c7a54c5393de33c4504493398a6235a240d237184e1b242eb86bf236a173c24d9410847b050c06c852314aa128411e85ed088e14246fe41b7812a050c49981b70fd61e0449b8b530902148c9618933036e2842240c4f7090224cc0db80950fd6050c3ea41b781b2050c10585230bde173c2e684d5093603dca3a81010056295c3dd81b70692096412e8f650efa422c2ac82b10326023c0698eff043a44f2499c1430eaa24a427b89330e5e49ea499c1430eaa24a404a8d4c925317bc377958c8a6f1e8c51144f7812a03640a1908904161cc40198d4d09ab148c2f78537236a53b4206823b1e3912be3bb832282870254507861f0c421e0401c8143126a296c49b8b530a46181430d861f0c42025406c84d5220624cc1f184af21ba43e44948719038e38f46f189b120da1b24a00800d059202142ae85a51f3e56ca0a1c0950c36181449a8a5b127a22bc49b8b530a46187c31080d909aa440c49983e3095e437487c89290e32071c71e8de321f61b24a00800d059202142ae85a51f3e44ec30284231b02115404b84f700c21dac2e48142a1f741b402389b4a1f3275c02389f8a1bb0364505492981b2025430d84d52206187c38c81c71c7a24cc1f18de30892148c2518a831252174c36480e50db61e0449b88f724f2286c9e189ba8db7288c9e189bc895f24cc1f184d501b2440c30d85351bc628442d487810db61e0449e88af126e2e3c5a989ef1372268c9d98f31187212bc1aa82490bcd24ce30f84d50e32036404a81c71c7a440c30d86210a4623f491889329c7b17c498e85ed0b7a37a42828be98d86093c3b549338f02112429e85231c7a1b6c3649401001a148c87c908a89ab025450789331bc613542eb8e7d1421135630d809509aa148c47e89331bc62fa27cfc08b28a648ec1bf81bf08212fa630f8621012a186c3f5803901b21cc470f87d717d20a147b2912f0d8513564998de30f0224dc5a984d51f3e175c1fc8a1089ab24cc30d80d91bc62b1c86e860507c613527cfc0950c36148c7cf85a50ab143764e989d720bb2bf44d84f9f81b2186c30f86211266378c7cf849b26c21e04224853d0a46422c71e807f01121b6c01586c929f53e7e291826e958f287c56389bc9267148c2f7893327d21ed43dc8a57025204cc2e98f65211924ce2f780950c36036430285230f9a378c49988fd07c63e7c7b28a0b0f0224dc47b84d5139e475c93c4f9f8ab64962499cde30bde186c30280d9012a3e7c24d905d0b4a3c1c3f989331bb2156c0998e2ea0bb0364302861b0f9a378c7cf849b094617bc505905d07c63d946ec86e70ab619641a4819909aa44744cd505da11a01fc0448a572a053e7e4e685ef0a4653c484683e3141613564f780478f0224d45e6893d120e22bc2118d811d3e30ac22a8f9f008e02943b984d52429378e84493109527108c0508c450836378c3b987770a321c143378a93071e2922153c2a70376088a71ec9ad0c2a270a0dbc1b70cb138be5ad802b0f76097432c4aaf8f022abc93c4ddb86164c32563cafd1445185615a834b1dfd036606c861b1b622b1c96b86151c5e376c34194810aa252b2717c0d90c2a148c8f8861b19ae36c456392d70e520254a768e2f0bae17c498e85ed1bd214143608f05049e00343b58e250d1e501c50c8a2d1326270491589aa9c5f51e46d8461581b22b1c30d8615047e376e6d8852314aa173ca3c815d0ab62a5a30ac0d90c3636c456392d70a4653b430a4ac78e52186c659942f1bb5054e50d89ad20ba265206cc72901b22b1c0a985f12afa08fc99194571c5d054e0a98ac71b624b5c394852314aa51e42218e2f8ab619da563c5230efa1ca430f8621128a2b1c717844329fa156c029908a81b31ca40a9852301b236c43ea92d729da18548f8844321ea19dc5cc82890d1e1d6c0ae86c1253208b40f446159b6251e411fc7290faa02542f787ea81b31ca40a980950c3e188498889450c2a08fc5af80d921b92d7e3948b5f0946110c87a8b99050631ec3ad86c096bf3aa471a828518f5185630f862116be1ca44a2931102a602542919177088643ec00484a30c2a174c0138e3ca2ef568c54350fb88860f5487d8f06a27331444fc455b8c9e037218ac7351a99036600d8523001244a433b94f10ba60f542ad810727e623f418a85a5024a036289ad06d137626047fd8998a2071f7cac04ac78c3e18845af8ac7080a437270cca19145a264c4e08e19135543ee2918edb07aa0f6ca78908ca1f3467c2ac4b958a0a1daa563c6210c3e0254893865b150e51240e19311158e10560f293ce812b025420a8b950c3633425cac4150b2e025434887930fba148c9e3936b02a61ca43be86770cf210cc21b8193001a014c02c855f0aba118c4a28db11732055c06d8b94882b025429190f90c361634567936d088210fc93087dd0fc2054c394877d1b62))) (q (q (ReplayFast.packedGroup 6 0x2546988038820f025402380c9081608cc1d0840707fa0f8c29185ef0b9e041c08180f7001a056c105802b14ae1eec946834904b209743be81930b763c5418b855d0436162c434913d180e551c59dc781126e24d45c78a5b1a92135489d81a518a2258a2ddc20b0a4617bc2cc92252882160c0318d951e8e0054a0541078a4608cc2f785cd0b9e03241d08047080e102c1f18095020e009407e8377025235443dd86c90d6e162c29b89ab143228846a585ba8a6f1e0449b893511ee296c26a927913e625d44d389bd0142313a26ac4d51349041e0158929020d0e86023840707fa102c291823f1b621ca452a943f152e3efca7e4233812a03241f1804708160ff411e82330742188430f93110e620034a7a86c9079a1e0449b88f716a6036493c89a5137641ac50d43cd9356270450c8a2d1442546493c43a18c3e48ca119c0950c36011c06483fd047a188430f8de3074214dc9b085ef0a460f8c20583cd0aba0ff41198a572a550f368a08a0914161eec36483cc84670ff420583e30aaa11dc18b82331356270450c8a21001a53d41c286c90b77500c47b9278846700e43c0893514b624dc5c788f7251a05d4006823329ea1b1c36485c902720d242dd819917f644f460384d5155e2f6a2ddc64d05b2269229bc0950192011c20583fd047a0f8c06e86c91412282c1e6caaf141d0e862f7804707fa188430f837714ae1ed43e6952a847b188430f872929fa4c4400684611829032602380950a4616ec1e685d7263a17b42f7823f01922cec1d08009059202142af858b0a6e082c893853d187608f439788ec847b141c225823c987706ec65583491c2e24dc49a8b5314b61e9cae79139138514f65a793128a6f148c8448b3925550e8606480470a4614dc1d094a08a6f011c0648b3b0b760f3411f85ef0bda4c742eb80950a463cc4105905d224e141c61d87010a6e11fc2a9853c8a6f106429b8a27143228b45108f9f8d9618c48cd87a28a6f1e0449b893d16a6241c29b453da24e14f4241823d001a06ec163822d05f208240cb45379f3e14dc28f866a8a6f285450f86cb0a6d3e7e50d8ba5144530ee98e85f12866003422582c7036a08b423f8a7118753cc62f78effa1123cc24bcc199075903262dd83cd1dfe08fc2f7931d008e148c0648f310416449c4bc92c50b164e242c14979a11a02542dd83cd047e148c02380c91f3e17bc77f803b0bae1c0439790f9007204ec89a89ab145a28844fb8979294a1094213894d014229248454f9f8b3232ea064c5bb079a08fc98e8f9f0416449c1e685230b7603249e080470b16025411f85ef0bae423438090f9083214f40068179226a289c4d58a19145a28844fb94a50c621b2c4a6894f04d2145a89ac781126e2d4c87dd3b3142143e687c8781143228b451094a50c62466a87cc937127a2d4c48380d90cd618c486eca171c3a286a846c095079a17bc2dd8d4ca117220490c4f9f8b760f3477f85ef1e6103262dd83cd1dfe08fc2f785ed263a011c04a85230b32157c798820b25ca41742838f9f24da032282ec03509424a0a7cfc20b00c6141c8bd847f002a106422584a311e61c047cf8e199c32289a7cfd28d0f0224dc49e8b53171e241c06c866b174a46fc7a5c9bb14360d5ca9b4f31967249ea77fc5ef1c7b0254698c7311a99032610580470a4616642af847f091201fc0648f4f0b06112a1e6c5bb0a4646d477f85bb079a011a2ddc5bb26221cc44a245bb9bc6186c02385231a621854ae285bb17ae422ca7884a3093649c4564802b2c1e011c04a823d2622003411482c72b69185630a93109b031a849b446158e62378c291908b29e2128c03180950c2a188430f877d00a60034a7a86c91c7a1e0449b8b8f1c3534c602385231b0234c477fcbd7294134c69888de30c4234c271ec9ab138249145164e1ba51a268c4dc91a11421360625184f69a631ca402380950a461564845877d1a6253c402984a3001a1ab40c98e1a8c2b025429185ef211a378ca78849b0c2a16ec52b84668c2b283c4dc86151345351e3439126879b148c1e68d809a631a1c32d92cb03161a1c965934d03ca3b225cac46720224c4a564c3db1c7d1ab634a915481b3036451144f788660f8226ad5a715910e5e5a9913486fb35b43dd423d8d5a005c24141438cb21dac13d9122808f02540238a0e81b3287c4d38a511429011e0a180d9012a011c38c81c7072e135411e86df06fa31349648df32a66554c94c44d58a4600d43fe85f1263a17b46f48f050a0a1dac127825904ae298c6a3423d808e08f438c814309ee17c498e8de909aa23b67828037094239121cbc0470e32050c1cb87da8ffb46d42e685cf093603dc6f49410872f011c38c80d9012a071c11e87fd072e050c66b852302ba173c474c5d7280d1ff636f837d1d8a1964360876b22460a944784397872e011c11e85230f0224dc5a984d52912295226ac047047a036404a81c700721c640a184d50fb513de29191b529da0f4a26ac52325ae09fca7694790be217b46f48b94872f050c0238cd7142108f60a181b78e322a243aa40478286036429184f7036e34c402384d5047a00d46fe85d71cf908f60a180d90416148c719823d012a0e5c01c44d58286036410585231c6608f450843978fd62db211ec5230bde51d426a4047836e02540a18d3101b2082c27b823d1c7a) (ReplayFast.packedGroup 6 0x99401980370f7a0c7422186ad13161b0414e86c90e8a246c3a1431d8a5e0f6c94141c78c42187c0e38038854b0c7450641c786ee42240e382a5119626e45068047001e0c5c398831d93160aec1c2831d24850dde0e38047001e0a9463d87dd14210c765e28894862f1a4c90742a5808e003c39886210c3e186c1448285152e43d43638691251d0a8e112832884072e4c7b841c7843e080c0e3428f8dce3c742ad865c844342244dc41c7838e186c4f780470c0a186c1329089029a1e0449a8bcd0442296c11fd4f31415071e02386050c3642240e3814c8443505c4de89b50ada15bc05180a5202618e415e851284070884507823f0832186c3028203038f071c3c2423f8e62188430f861b17fe390c5af42039ad21cc4844861f0c36011c4f489b306a21e146f889350d92296ca9386c104064e941418bfd08850886023861b2112181411087eb18f60a2496990f50d92106411f878113ee279c4e08a2d0a1a15b41a88dcf0f4908fe49b81c716a627a411ed06d136508865078785043e011c30d90890c0a24d452d8bcd044226fc878841921ea07341c28e0c8443186c4f78935179a1cc484486210c3e18147b884191c9a43d4a8a9375039a0a0c36086c70dce128c3be94fd05620b2449a8a5b127a2d8c6b289812512412a10fc04713bd080e87a81cd1acd071e49a8bcd1ee227ba0dbcc89133d04065378a108193359c4dc40b38522519204aca0b13be2734acf89ee80bb277c62f89ee808f071c98e805d0e3217c46f48f05286602cc02392c70a460254064800d28220b24042806102c21f6a04ac1c700ba175c0598095220606dca038a0e81930254023805d020203240e38719263a17c46f480390a0212845f441b7836e01720e3c5230166017438c87fd28f60326023805d258e03242f8828e819302cc02e8719211200cc02392c70a4646d42e7944b01920f4c2ae81c701f65282064d0890066148c05985cf2896011c101831d0191080e04a8a0e8193011c064809500ba440c29180b30b9e46d438c810101b2422420583e30066512c07292c70a4608fc2ae8785038e24dc49a80fb11ee296c00684d528021b2493c86da81b300cc01b8bb6819342240198523040602ce310861f0072017406485230166011c04a805d020238cc06c83fd2a41071e6f4802b0546395a06cc5231c66422430d80470ac22f5c49394f10ca62b22059c05d262202cc064d31d0b7a4e02059c05d008e025408092c70e3202cc1cb837700ba1c6402392c7012a040405983972206378c1bd821f07fa102c3108175062e071c11e800d28021b245048a0b0c6203246ac82a503c211cc11040c9819203621cbcde900560a8c3b442338ec209ec36040b3812a283c310804700ba087c1fe823f02ea440c6f1837b04661f44205809502021c641cb81c7047a02ca1cbc04700ba4b1c147cde92aa108fe97783772b860032119d2c70ec20a8ca00802b001a0ddc0ba81c6843f01743b2861481670c5c1bd8785126e2d4c5c78e1b00c604e42e486c719960a0c36480b31619071e07d8f54820f16647f141018d1a071a06cc9ab13822864510910b132503263c28153072e24da059c21b1b820a3a053cd2f1375017602380950a460324205840700ba02cc11980d9059202140838eff0416087c11f83a1006a04045ed85cf014e01842eb8551015a365461d8016874300e4705872f11da4c7211fc0470192101c02e80d90166041c71e421f847e1bfa083c0070a4617bca3a81068167017402380c9080e148c30d861f0c420364164808500721cc410f92ef016601842e480fb0056399411fc26104be32aa10fd31d0b7a14f47324107810a011c2f7846720224bbc0ba883f14ad036602380c907fa017429194a080bb08fc04a80c9020e08cc1f180470816017406c8eff043e148c1d0872f007204042e785d722690e8602e8095020e353211fc09500ba041c6984233808e101c2058523047e36c43948a55287e08ca02ec10701b2148c2f785cf00ba1df2119cb99152e3efc340410781920f8c023840b0c3e03643108039211208cc04a861b0742041c10f8781126a296c506853709aa1b2c50841078c3e188401c8731008e148c3be894500a6041c2ae43a1808e187c06c862100721cc44a292ee8467187c06c862100721cc4844861b000e032402380950bde4bbc1198a0f251a102c2f783e30f0614dc49b86c9171e1eec06e83490742268c23b82db00c61fca1d0c317141e14dc36487bb06924c54109913d1676301a119c0470a461df402987f3020f117c23a867681b308cc06c85231672417206cc095008e032420582330742101c1fe83e3020e16ec911800d17b6009410f83cd011e03621e6c523008e03241fe85bb001a041c9118233074202542cc926d10d1087e5138a19145a1b2c1e640d9880e2f6c105840b07c6148c3c08937127a23dc5a9890701b212043808bfb039a43eca0485d7043e11dc2ae421f835e087a5fdd2031411087e18b821e97b753fc94c48698416102c20383e30a4616641bb8d950056005470c8783126e24f447b8b53120e0364240870110d2018c91285d721ba18c4a8b864b034a53a470e899090d31e0c49b8b8f251a21a47a589a490d31e0c49e8907126e23dc94686312a2e192c7a3928906ae53a2240cf050d9249e44d289bb0902286a2ddc1070466)) (q (ReplayFast.packedGroup 6 0x11c36381951c8a4ba401b803326b51ff62c085850c46189402c800d00721cc471547658e5e1ca42224761a03a19740e081b925da12f40154757ab5a4e9209fc141027e0c1239ac9eb2c062872356c6e51c421da223cc1c10cb104f63448ffc822304f4088889887931b4484242a59fea350210dc1b91d55071e5f5830280af1cd43ea40478436011c0078729092e071c02b8f850792284415289b880af011c10d800f0e521ab424b81c71b624b5c02b83a70d0a19e40e683830792078c00693db26ea33ec2eb84791e3e1b043648a11251a0c0c3ff887e8d5b086c0e38047001e1ca43ea8db11f0a0f2424b805720464a1435685290b9e160c3b0878b0cf11ab6023821b092e015c0e3800f1b621ca41e48f85074e408c96b83830d5a1a4433c81cd0ec250a42e7959309361dec29881e30322062c36086ff004a09843ab8497251a283472a89b9178a21fc733476188f23edca1146ad8792011c10d81c7001e1ca43ea84971b624b5c02b86ad250a0e9c221815721ea19dc349878b0f1a426c00d80e103221b0436481008deb27a44d989e5130a0d4492186dba1d61ea2356c047092e400c00746218d26318230dd4b50ead18561ed84428793011c10d800f038e34ca10dc21b141d087e341867684370f240e38057043e14a401c821b2446186c96b815d0b9e4f84474421b843e071c29480570072086c0b0861525ae188458184450d5a011c9f086f48437071c10f80570c2a00e410d92f51682128c04b86db0f064a3449a8a5b0c3d086e0e38047043e015c30a85290072086c21886ad0db61bd63c18937171e169a36dc52927c11ab605590728b4f4a3448b421b8c421e04023821f038e24d452d87d900ae18541058529007257948fc84451bfa169c004800b14ea1ebc0f786c51a4e448c12782cf0436194e58a8a0a84370c2c10d4621838e015c10f86150a5200e46d88f2107064b5c9688a750f661ebc9f08785126e25045c7888b100e45e44dc461f84ca0c1230ac52920ea1bbc11783712012298ca138dab0019087e10f8a0e8ab71e1449b8b532976284226acf992746459210fc21f0ab6284430a84d50e32283229bc7070a6d179652d8e0e88e706440f444278e5e450a10fc21f07931cbc0e3855b228508fe0cc8c38843f27bc0e38cd70ab6011c10f8729041608fc37385e51e3a307c32b928d03320f8c1ff84090f0a24dc58f8b8f13be319c2eb8dd904760d2429882d9001a06cc89e423f843e1ca42ad83c90f7a16a411f43c9808e1e0449e89070e521c044d989e313c23634335842708e5087e2ad8057038e087c30f820b079216a43de855b047f1e0449a8a5b047e282a30fc21f038e187c02b855b074e408c310849b02ae4a1496b83830f0a24d452d86530cf221f40e691451cce0c0c4cc89670562404435646538f0a25044038937163e41dc0e38cd70f3e16a432946ada7c214c495b95f70f76577417d46538f0a24dc58f8941100e24d452d850d137228340648c51039a25c4340844308d211b434a80db1316018c81e8c5f0a860d347024621a8524adc2ea461f838e1f6a11fc9b904ca08fc15d81dd0605156e2ad81c70c3e1cbc2508d4d158a4dd48f8461f8c3e0e9402b80388c3f156c0e3861b8fb633243ec455b8ab61cbc02b9427038e015c3ec803916c2040c666800d0a6241d46d995e68ab7071c2ad80570faa00e42508ac526ea513483a87af045e1b0a23ec813101e1fd423e80a31fc918562408a108b931d0c3a09079226516ee15985128ab70e943ed453783ba480a23ec81b0fde028c88f431d9d4e2144190431587ea2cca110d5f313bd015e0e3804700ae003c24b92db0e6a0a1455e8d450faa088429480d925a61b1c342878b1f6e12fc37f85830b9e009493e4221838e00cc0238057001e1cd424b92db05120c7401b80d9205a43d202bc057141d05364838ba280af11f4398814d13de368459a8785126e2d4c0e3908904421cc423e814d13de14a46d087d50a6e282c105827f006600dc4dc855b20da1b24a00942d0ed60c547998c0300ae34fc2e7455b926a296c49b88f70e6236843ea853704164b5c13f8289070614a401b8a1b29ca0aec3188305012e2c0c2c1844508d6119410e938f0332446a29ecb5311160e5a29bc0d90eb64b4a23ec1c70e6208846a6439786a23c62110c221038e422423e85290a6e0e5c18a4537838e1cc46d083830faa14a4019803729ea1ebc2e78e3301ca1e0c49b888b2a7d11f60a689ee872f1cc43ed87d5050a0e5c969431580663d3c0064265870a26e20a6c0470aca0c54132908902990996132908908fa1c9c50884d593720aec3c28385178a24da240cafd137111f613281c71a610dde37a81bd00550c561328565038e0c5496d8289006600dc06c8bfd16bd09961bb81c72112082c1328033006e1cc43738df329ea549c9d2955326ea11f2132c21f06ee15940239089029a09943de85a9047f14343c08935179a296c49e8907141626e4504823f0c6215b48c68ae9239511ce3c4893d126a241c52d880525d50f368998811069a0ee21d0c34d10210c76004831d0d010dde10f850d0aca071c96d828505120e0c39a87d51a2632cc50789b9141a0aec3c2893d126a248c52d8bcd060a029487a84190ada0ddc29886c1072f4bec3d794d686ef071c65992db051243d414287350cc2) (ReplayFast.packedGroup 6 0x2e2ca5a812b0e21342e088849713da39a44f78a1313fa0e442b9cc7317a2256c87f411199ae044437c85731c6239a467dc97113de255c4dc45738d16335c08886f91316284438b857299af27bc28689de82230df466b80b7061e312450989ef1976262c4e68a1113be282411089b906a20aec67d888d112e256c1908323077651145bd8273022133ee4dc82bb1a7222045e888270a8603248c48ea3215218cc01e81d30fea029440f4cd78d1616840614cc99e36011c4f64cc3868a0cfc0ae90b8924f110c9ca8037124d27b666189ed13b532ee1c88fa09817275c1fa8a1a84cf099c18449278e424ea21bec37d03723be21bec92719761a2c10f837d1815330e4f68d9699770f549344b45a052399a493c68b001a0b248d28927168a1e4c6058cbb0b2e330a65dd395088632ec0f488c699871a2c00682c9234a2d14605879317ce249c2d0845f24d132ee13e8c049817302c10f4b458fc61a2c0068e2505921df42988beb124e1f84734850b13be284c508918117a9249e006852d19f50df66b1874d1ff9030e38b8799061e25c44f780a11a86284c1c890cb14222c744c5837d0cee15cc33c841907aa10cc1ee81cd139a157c00895b700c61ddc061437d8e2e432c5088799163a262c6a1830f06fa15ce4b889ef0142284c1c889df0cfe225c4a6895b1f522f545bd8d7f1cd2125c4dc83f906a2178c5db437d8e2e25c44f780a114260e4433c81cd061222044ad8bd51f064f8205ec6790ed609f40f440ad8d4a2c72047cbd50722513c4ad4053811e18145678097015a55942eb8d5700c634fc5a28052815b0df44a6408f8b1a148404780630aba175c49340a982c61602047cbd512b621d470d4053a51a3492027c58d0ae61f740548799193a2c7402780ad017a023c2fb85ef0b1a14843be8cbb0b8e18b40b18585087e10442af8053278132ee2c6852126da2b3c21f805908224f0257ac8931622225c4408bd51dba330a047c0bd015232742b987dd0b1a1e6402780ad163a14848b08d57153e0f542088027011e014c3be4a9f8a4216142c08163199102f60548573017a10342028a9f1aae3c740de81b32a112a7e6b987af1be9118e0d98f1c809f02a464e804f017a102c68984631aae197e5dd8dec88c735cc0de8f1c817b02a42b991611ae61ebc32f404f8b1a02a458e8c9d0ae61f7465d8521017a45842af8f07278217dc6b98063000e0024027950d159e1064073860527aa2a7a05ec0a9193a163458e85731976118c18f8ae1086a1f745678419017a18b4019873702be0eac20380e707fa16342908af500c6335c9a392df0681335e5678605063e2b8420c8a9e95eb15743d786be817b181418f84070fba16343f9861d00c63c5405e8a9f9426370c4ad8c8b15ea40a45058a9f134a342c4d44af5937e26ec5d389bc953f370c4ad8875251a3b3205ecaf5268e02f456683ae88c716340548b1d193a118c3f985ef1e5a058c6f64463815232742c68b1d063e0ff42b98cbb0a42335c9b68463153e00942fc8d572a0a37b401982ab271a1df254fc31f080e335c9b680e707fa00ac54f858d0a420034047855d0f5e515254fc521153d335e04b87dd0b1a148430281631bda02bc316855d006e1ecc1d78d151426370c4ad837d910234fa18fc58d19ae0822054c5730d3e1aa43498d31270a14840548d7322c2355c044807f00561324200800d24a60df2054c7dd0b1a148469985850b0202a4055831e9a7f57844d1431f804a295c18f80dd1e0d0c7e0128a570c5a13ac9ea831e9a6700a48fc8fbf191245843d794dd1a6508ae165822a9a6700a47df91610f5e47e418fcaa5063d34c634985730d521f7465d858d0a4234c48b08f070f5e34cc56785851c7247e435f4d339a6245846b986930b1a1aa410485730f1a1ecca8881bb0a4200647198e270fba32ec60d803303de576c10c4d318d261aa434f8cd799ae344e2c685211a2515ce2c685210ae63b543cb93ad0d3e1a4c186820919ae344e7ef8ace99af16342908cc9177700d40b18bbb26d933266f680af0aba002465ec5f7082132ee35287e31da90826290855f2782013c0048acf2ab61612056d15115e2334402780ad0fe618b472f84f304124e5a644c59b0a4e32ea641c7b71db21ee261dc6cd23f930563f38ed49527322c5e888811525301e0c58ea0980706943658ff2884310742108a4683e72b4c3a19217048207cca964bfb941a282c65e8a1297d749dc5084be9a0a61b625f1c3611f152f6e5a790e497af1a4c3ca4bc5a032022c3d99011080e158a5dbc3b907760a4c9fe4b5f82c618a25a0c43307fe120a1f0c77b07c118a631480470c5d2cee26585fc803b011c00e49ed8a1e14344f64b39990627ea593c00901692c563438656961b06e4581c5250a4e003257ed24100362b26046830f0b364c640714a6f94ea195c01b828114de1d9a53ac6571c061dc4537c46f1d8929562878a0693ef069447d8b2700d601cc82049e78622428a4ccc2c505ee45c404692e2928b1b9c60f894509e219cc39b91f91995251635f86c107b647e4a3486890cba063447893bb0a5a4f82493cbd517c65592476c77b1e6d23a61b0829d217a0ee2465c3610722309c7b0895310ea220440382d92166418243ec391236e21a64408f608327064c3bd88c70cf21cb435b91c090a31f343e78166907f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7445e68b630602028405190130fde202c40c4d519726337a6a6c8dd11ad352e0cf851b11ad34ce12d82aa9a6316dc25587a29a4b1bb4af74d1f849e0872533c8650a2a30ac2118cdf0c16299a482c1d70f8632444ad87751209343668686709a2b44143048eb299df14543048cee9a17181471d4d07a6fa1dcc41a487d856621f2639c1d7056602849138c8524312f8e1c882b317c531663788c589893009411792fa981f303c3cb4c17861a09f2607c7990d4a1f9a605c55f098e355a533c0a3155619c433787071ddd15fe8a582bb1385137e3b784df2751073e2bf8163150d044614e81a507222f541598c9312b64dbc0e788f910ea209c1ae835f1f560b743198a66817b02f408840a9858e306c9dd80a897e716341878ac9011641525f4d2fd1cb923b681c8e9c917f06fc32a8017091117f626382fb296a155c2fe4809a67e1572388cb4f026e197426383d7224a00aa36cc525080a15845a7865c85ab2d4c58f850f219a1e8c29f824b023e12d440787fb004620b445289110db21c4403a82d517d2235a388c0030082474a36ccb1f0a1e14fc25a83f50db119fe001803f25e63f6426bc4d7091d14162908e251c661df45f8800d080a1d8447642e7898e1802061c27d061e0c3405e868b0186284c4b887110fc2251c1738f2113dd137e28280290551116e0128600818709f4186879f0f7a116c26f8597017a1a2c061871119a2251c302880889bf1a2c05e827d061a1e7c3de845b09be2fcc45f867f182e002c16287bd17e214847c18ea10322302c01a84430cee1c0466183491501302e0c882c5075e36ec1a3836d021122fe2938bf08cff09f4186879f0f7a116c006852517e2137e13e830d061e02f4345867f0b520fe44dc8971129a137c450c881127519fe3de827d0d1632ec186879f08b60c3c05e88a10cfe14841fc89b916a63a2a33fc7bd19761e7c7348bd512b625645a995cf13de1c5c050867e914309f418687bd08b60c3c2c68c0e84fb02f41be8f9d1d2a312413e88a1117e302a1d0c34f0741302e5098a1113be0fe44dc894d128e0d4469c88811622222460585a918e627bc63382210df224ea639cd390716277c2c88b8b0ee61ddc5298b7b064209cc68f4c0b93be39a44fe85910a1e2e2a45fc8a104fa3a547ce8497117e39a2450c8a118923a5405e8a11142627bcacd8f9d117f1a2c5ff857917e122861be8c4904fa1a2c05e88bf0df222844f48c0b18ce230c5e691f291430df405e8e9504fa22fc37c88a0924f493c46848a18aca282450989df19ae088494a8c671372230c69c8497162222745b8894d13fa1f142d887a3203e12ac45048bf84fa3a542b28a1312e2335c6da8bd484fb1a2c7ce8c491d2a02f4903858d142625c44f78391014209f45ea895b0e2e19fa13eca1113de25c45098e6904fa22fc4938f8907f1303e7348bd512b630364408c0993de24ee4b88c5113710406803922d230902f634580bd061a2c7462481010b1a2fac2948bff087e4f82080c0bd061a31243458b1d02021be42cd8beb14b224ec5084a598a5e14c400681e31d4124ee34580bd163a04042cd830d18922fac24b8e0914264f844dc8beb0bae24ec94b8605236924ee3648a82820302f4704830d18921a2c509897113de09f44b889ef0142284c88289fd07222844493887f1102222c4ad87c317aa1c0445f810113721b243d082bb26c922fe16288be924f0284509910513fa31448db82e113720ac445fc4971f061df213ec0a1072223645e8888712b60c2488887c2817b1a2c45f80bd008e3a543f0871f061e3b544b889fd13de145413e88d9110e31444dc959d16b22af49d483a509ca18a2173c04713fa14545e6827d98e618147c240bd8bae22fc05e8f9d061e1a2c1be80c3181e355c8b08085001a454460b912f082200a426082a91a0d02f634585d7117e29642cd858d04fa02f46558a11142625c44f7839105ce0ac416282c7236e04044dc8c0d001a21fc3d083db11160c841128ac085cf249c17d42e19b8e46da05ec8bf0b1a165c345837d05c2002c60681c5087a00a412f85050e2e02f2170cea123fe062c12b825f1aea303213ec8bf0b2e16341be868b04fa1e3c17082f305ce097449d91ff05d3002c75042e18d16175c45f827d0f1e0df44a182e105d2249e2a4877c85c30be43bd82c70ac230341ea800c84fb22fc2cb837d0d161e5417782e1124e09f4897800b07aa303213ec27d005255fc6db49278d1622fc2cb858d0bae1584292892717fd09f65c284c11b6e09f41544a598fc63f2245fc5d7117e011c3f08bc917d522fe2eb91f508b522b645f90de8223044422d90cb0b220df4718868b17c215944c5897113be27f460482210a1e00445c588c9115e462c22b445b8d160df40888be10aca1ce4509898b12e2277c50883911a1616a424b89b905760d4426f85e308b6223444b895b06463ea45ea8b7b02922eda22dc9b9057625c444088ad019242440e681d315be2734110801108ae116c86f84d114b1137e15d8711252a55b44a684df110242446ee88249a171a2c1c88a1106fa277c5f589fd0a1e1c444a689471a722c443e187011b0a2e2e4ef82210a7d1c461fc87a30d921c5c889867908e61b02088c37d0222125c734871117d6342c4f78a1312e2277c37c8bd504424ab44ad4711858a1f8c8ad836f0f6e) (q (ReplayFast.packedGroup 6 0x3bac50647c99dba230a16bca13141a0c443e48595139a233c8518a090442282c38186311a3223e469c882715aa0b5c2a24eeb9dba230c2a0479b892e17ec048879b134520be1a2833f02ba0eba3cdc9df092e17ec03487dd13da1f8c2eb831b1cd227f450689ef1426023c15990af1dba0e448c88bd5014a028c0c3887112b23bf44608fd90b6203c41e88e7e80d3277c03484970bf6175c4178eeb0f36413c50589ef139a2a2c7778a089dd720bc4ef84970bf602442eb8eeb233227f44d18a0b139a143c1598abf14121a7c42f4eef8d3e3ae2775c9df00d2125c2fd80910bae27b4546482f93be125c2fd80910bae1a4c5eb879306223bac2d08eef105d3bfe16591b09ddf1a4c3948cdb062e31ec0b28c00951b268c54689ee905f125c50989fd134627bc41789709dd7125c2fd89df00d202442eb91991cc2284c1c88eef0f8a256c69c8eeb13453bbe28789fc9cc32e7c5598d21973e1f649aa8e6080d3277c30280690faa325e70987d880d3284c24b85fb1cd2466404885d713fa143c307860d13460e441598eeb1186233452d8edd10f631048a28a0d039a348435289710032325c612809903320d247f6821d0f6e282c3a880689dd7150429f80710442327c4b84edd87222c4452d87c3228a1c0438181cd00d2282a76cc99b2b3e267a64bc2b3192d3b46512899729c627120fbc1f714263bac3428a0b03e2322c4409409249232520fbc685053a282c0f8888110ba075c32981f7058a1df40cc8ecd8a563b1629683f3001a07b499b4b378a1e432429f91e100de019c86b452f8a5e2cda759c2372b813a2e31b8ed085434e6c01982a09b03149c292800d1a3f102c6c041af835e347ca9a4e6582aa04e272bc3fd08fd39562c281cf0b0102a63be8e2501512a1e01c81e92b09171e2e38a869c431a2498640a981523882726c77b226d38f63948db521e938c601b872b21d1385e25f80e71c2d38863bd82c728b9354e0b28d529c3700e4894902697a714545e94e19926e24d45a98b110f464c844fc4e178d6e19da706c5630ac214842d24b458e2e009c371876b097239224a4c9491689382e07b85d29c0b176c4f54b25965e175c3d14b1980e206941598c9716322c92391c7230e4200e2701c4371c8537f64de8c5112e937e634781e89bcf287ca8989909bc707346484dc7831607a26e1d0ff15ce44125e9c60917a643fa6dacf1f0d8d36ce44e89469b2f0c2c35081bf1bb645b432d82c9292509be98e826e99d71f0413c87c499571a845d64b0f96c622bc63e8b0f08ad217e37387b50cae131c80746fb8e7a0f022b9cfa71311029e44088270c62029a2a6c49d0fae13cc3ec44c59ae615349ab425f821a05d409c425589921562118c3f512d1024611882c523ee0242118c9ef04be08c40488255058a0dbc293808519560bdc0e0878f1ae61572118cdb304aa1f7404882311cd2284c00484c507064f8402f885e84bf09543ee8231012236cc1b785730706097c50942318122002400382550fba08c42918df88ae7024400382c506de217c028913f19d5097e734825f098b27b44fe857312e1097e0048007058a02146558ceb0052097c1289045198603fc1d78037094a1b0a048c2550fc61f746d982c506de02445dc84c50df60bd417b8f0b068a2b345bc86b9046e003424b83af10c205846da878b0efa14ac1ee86771b2d36d66e389431b2f27bc73489ed17f725c46da8bfa928714ac2c146fb84aa1bec262849701222ee43ee8db3058a0dbc18691630f1a1e3c4a182fb1e160d1456686b9046e07a43be8679001a14ac1ec9015290639a45ea895b1b2b2f4404a4943858a0dbc12f890d038a45d41a28cc31b42002c0ae8027075e1b1c01b84a48df702443738bb8898b02445dc825506de13145ad86fb011a2664868878f0caa158a262cdc301222ee4162836f1bc636546f384c50056023411b8cea898b09546d984c9098a3c1c6cb801712861e342444de79772295c376808d2421365612a836f0f1e36526f1c2551b8602445dc87e30fba0dbc8ba8d95058a0d140ae91630f1a1e3c66183af27ea00dca878a330a4a1484291867922f6451c8978562946715642ae84c91465370e04886ef1771024612a87dd1b660b141b787af1bce4484048861b845e35ca048c61b031a09440068091026a370c17b878d235e195a048c09100560bdc67584c70f1a195a12ac36f0f72378c12a80471bcf17bc1184de386de1ee467482c5000e379c6e1c025026a33aa12ac36f0f6e1ee42658ce9058a448412a8d730056186c09a818d19d536ce162836f061e457c17a82f7092e021c03e8da104a200ac6d987b709961ee26d9c2c506de0c3c17b807d05ea457c24b80871b420634006825100561f746dd8dc31cd2295c24c86bf0e021f04162836f061e0bdc043915f092e01f46d082f5031a295c5dc85d71b86018c6d94dc7a1463dd44864dc3858a0c3c17b807d001a0b14295877c9b430b141b78da09b771f745094db392b634e402e4943858a0dbc17a82f7128624340468da1a6a645d26cbc36f061a365637689989b1b1fcc0468a569ad3163421c869119a2359672f84869ab33a841ee867c987f0f2440844598022116226dcbb50e1a136c33848198eee1dcc64a87bf167d202e3738c3e860324d452d81d7127a241c3368775060e0c0c0a586370ce2) (ReplayFast.packedGroup 6 0x58c6f6855e8bff27c44e4898713e626d4a7181b70dee267a228c7770ee614544e5898912de420450043b1abe227aa053ca751412029c0a6c2590d16282a053c14d134618c412c86a50d16029c63686a314ea0ec47688c1d0e6a560a1d8c2b318da0e445478db904b21a944c48f351cf226042878c1d130905364d187e314ea0964352868b0d46029c636814d04b21a944c581b79106241c5b1887f11ee18c40eb8c4b034a3ecc2288afe829b273c4cd898313a2276415981a503ae0e448308bd910fe1b245c78c68814f36e412c86a30d161a9453a80a7183a4a340a689cf1392272c4e895b30a2a18c4806414d94ea28240538c1d04b21a2c352814d136a267c4c385ff13e505360538c1d251a09643458db90d4a29d43f1814d134e26f4500930f070a14541a5887111122274190822517921b8436285d72761053653a82590d4a36e40538c1d029a108c3188c4b131225fc28a9086829b240c5c7814d0a2a26842b989b6829b24244368c2a814f09643458db90d461a9453a89ed014e276c4f089c7130a278caa481d70846053446a40a784b21a8c4e687e3014e456c2eb82590d461a2c3528a75036e2694850898d13e2285487e842311a2235446c8bcf163e2e3c4578907110e01cc7d88ec3288e2e0c40941b78fc6029c8ad85d704b21a8c6dc89ed0d4a0fd49f288c3119223345e68a9510f606dc6158ed90762261a0dbc25907ea36e434586a50fc6269c4c782b31d963b0c36489f7094e3ada053cdb913da096434586a30d4a29d43f180a7190a06dc4d989b5136234bc4de41b793da417483989ed190a2f0c3188d2f036d2f0e1fa928d134e263c9878385069621c491488890d920c8438c8bc29a5f54c45454c85937627c44e78a151a5e321461540a784b21a2c35186a514ea421453a82590d4a1a2c6dc89ed0d4641cc4f6908920ea029c4ad8cbb1fda421c5055089935e28744e289971ce62892842c98d137643f450a8c8529c541d64f889b5133e261c73989f2a0e7273c4cd89b1130639cc4e8505d93c226cc4c289e31ce626726dcc2590d161f8cac0800e983b1f8c6dc8c1c99ab281c4ff89cb131225bc4db89dd19aa280258cc9ff139626244d0896f16322772828c9a10a1e267212cc6e104b13fb64d090ff133d0186030800c9fb71f5c0b287d48e4f00e43148727157936de0b287d694ab29544f54b8593e6182450047719fb627fa053d28d10ea029c98742598fc61ed43db81370f262e1401582590ee236dc2cb84651d6e011c5ff8510970b1f8c09b80290bee130c5c280691ac60de253ac6970fc6217a537ca7514de196272ac5910d2210e452684f31ca9364634c8d90846308c44b545fd8c1238ea147c6e71dca0a3c2fe4fc9858e3fb259dc7b916761eda388cfc90e213d463ee8f0c99370c340df813d0446096c64d4d659cb23c62043c0871ea1326e0df9050890f359424385810b0e00d498244e78b221a7464d84391ec6139c243505580164ef2820c89f0b6140e65fa922d1ad540b60df813d16b61ec4a9c50298a6638ca5a3cb472379409e34f8c609d6f1ed475b87b6a03f07fc9dc4a6f94de095c1544ce985521daa2fec5fd0f750206164808105f52b5e67486e722b22bb456b81370ec1403e040800c8dfb1bf423c445d88ba4ffa804cec90f2a0c4c78488ed081e10f4a2b50079e3214ac9de85911ec610e43998486a00713cc3144803853a0d441c5880323793fd678c8bf09fe73e1c04080f9293e2de27f6c2c505924bb41eb800c9f0f0c3c9c34bdf8d3e2f7c467865b08ee0062388c6e715da1ed409b802b04ba1c447c34fe58d8a2fd4478934700d237627f1c685183e3c743738091268e195c3dd946900d229727efc69319393f2637687b51f8f2adc263880a9f6f4b7456681952b0d3eae277816300713e9e32b865917ea23c47d0cd6b09da1b02166c2370cae3cdc6b59172818f494c3be8ec9059a101400640c58f321e5c35187e680f30314063803d00f13e76463867d1d42515c9574f998016001cafb86750cb1229e7e387a28e831c1445387409f1718c431a81de987f225c4a692c123ca30fa7c4c97713ea02846e14f55806a4d42716ce2d1ff132963f883ed10212f661598ca517b22a3a7a7c2c5068911ae188821d003211ac23b83e09e970aec8068e669e6f1b0427686c49c0f1cac7034f1b9e360b1401b8235067e0a343be8f2d8a5614a425fc6c10d8e12fc2524f1b858a3cb417a82f7121a0cfc1a2815d1e3600e2796c2c51e5a08dc798cf190ef93cb619f8345105e05747f480390c461cbc5b6878f0b0e13a43634f1b80a2049c78581090b1a18649784e799cf22f5278cc52d0a560032783c7d50fae3574a424f05816e0e4405087c31a2a256c4fe88810a46125c49d4eef811204dc2ae4db9a68e1f8c2fb915a8d53166c187808b01bd07ce2ce80150d5250646dc800924d600d42258486830b061431885d90bba07cc8158eef0c9507cea6386cf03e53bbe0c282b32a59107650486310a1e209c6458d3911f207c429a8221139a49e432586cf0d9a10745c54eeb93be26e45058ad585762afa20ec17f0bba284ca968813174e0ae420e87f493a70b348fb479b93a6275c4e7844f13a101a624b85fb012201a44d142d79b3a0062034c9df0bae125c2fd80690fc61f743cd89fd0a1e0b5c4b880711426))) (q (q (ReplayFast.packedGroup 6 0x28444858a0d172e1f844658a1292170d844188c271412253434288751b4a2b2a18fc98b13460c7c342820e863f029c506829d1412069418f890b1426245e3ee8f2092170acc1c8936e863f3c641a4834b13720c7c7598dab046e057485c89099eaa3cb2418ca5106c2300c4a645799e322b0c2bc90a28f931a7c9ec42e393461484294850b12e2277c4fe89cd00e221ec50887c9131644541718a088f9314a42908831015e277c4fe8a1312e201c443d8a11141a142c10682210f92150a43dd2771752309a418c5210a52029c5f589a312e2277c4fe8a11184e01c45d4480b82c233322bbcee3144514b62ed88e88a3f3c4c2ee8a7d1061084617186ae815f148405785290a163c6410885770a3e2db4559451f8a4202bc296850b05c6282c28f928d104621c448b47f78f2630c43cb47e38c464aea296c5290a42142c78c80af042215dc2964761929a4a02296c5210a52282c5f583830a1614b44a68b6d14222accab245778fba1f3c5f58577129a268c5089565046e3784360457794161f741c1852c8463150429f807107c608c4aae89728a5b268c44088751a722fac1598c41151e14b41b08cad05b6309c01e882712a61fb440390c48a5b25ec61789e884234e7c05785210a5214b42958f190ef6142c22282110fb21f6c3ee8beb0aee161c04b8fe9199a2844ab2894d1102268c62789b88aef1f843ee80190f1e1e2c3988577054257dc0c882231a660aac3628029094915de0f68beb1422268c2bb8199032e2b2c11b87608aef0d84613894d10ea32b2108cf190ef615dc31280390fc61f5c3c987971c9e084418947e38c4a1f3437bcf1926ba3cb22bec72f26c102be0578d211fd636c4296852b0afa18943e694fc815f3c6479087cf1a0a3c843e786f70a5214843ee8beb0fa214b428583131eea28443b08ab3074a110405785868ec355944a68d3917151bde3c585790ced0b8e10680a70dce083c34282e3001e1bdc38887dd0f161f8c3b08f190a5614b440594691dca23c479b86c1094a1cdc01384bd00660a340848ccd0fed202e2958f190dce202c8b99255182235b46ec47e38dce47e44058fdd0d7d1d862c0858502c638e4959862c8def0b8c10780a701222b5c3ee878d0f162514b038f190efa16042c282c9229d0b8e10786850dce029c2c6852118261df43ee82e322c2082471380910ec10b8e34284051a2601640068195015e1b1436080332835083e373820d1e3a083c12c858d0a421e643be82e3031e53e496f87f31f4d096637386571e3a307ca34809114b9083e37386571e3a101420183d7183e02447f2420d809e1a7c64e820d041e096400c93f90dce3c7432b840307ae3f9212cc52b001600242c884310b0216140b18d3c841f1a7c12c804f183e083402780a7001e1a7c64e8d9d0b221b9c78e8657041e2fd420480e7090d0b5e34f8c9d27f20c3416b45ff83323c72231cdbb2331096634f89d308c60032106c04f041a274c12c800d27ae0ec60f18ae484b30834048804f0d3e01a4005852b087e19dc72a8258863f1f7473042599fc61b9c2018c1923be1332106c69f009e083474e8ac31e32395460f420d8d3e10e40278c1e836f0b249dd903a829b31ec66d81650a9a18a2053c20d04b21a8c352801b0d1629d418f81b7183a0ec4852907314ea28240db82590d4a29d4351801b063e0ec485280a70c0a1a2c60e814d041a36e43f185ff0dee33c43808d452112182443d46f79216221c0db82590d4a1a2c60e8652836f06dc4ef43b1863e1484484431f8762096434587e3063e06dc37b89e287630c7c3f186f7063e02440db820d04b21a8c3528a7513c2271c4c2896b1366151c31882bb21023d2c4ed8c6d07610c7e0db820d04b21a8c34586a516320c7c60e89c7130a278c4b5899d2b4a151c318801105662ae218fc1b71b720964351868b14ea25944f1831f014e2e144ff8a2492cb4a3458c81b7041a096435186a50c6225944e3898512d656942a38bd892cb096434586a314ea0c7c58c8631251a083435289651306261c81b896292cb096434586a314ea0c7c58c8631251a08340eb8965139225a4050900d060d259612c86a30d1629d418f8b190c624a3463489652102267a634cb190c624a3410681a518d239cc4b34c6983ae2f660088ab8963306dc12c86a30d161a9453a89a5131a273c50a89e112e60c7c63989f0836f06dc29a8b1897871edc6b68eb6963336e43f18bc90dc21c6475f86be93ff434c05341b784b21a8c4e681b7012214d43f182590d1627fc10691590bae3baa54fc5d722b127fe53a8a08836f06dc0a649cb94b6194a0dbca751412268c12c86a507ea29d44c582b303ae06dc830958290f727fc4c48a01140e268415981d7163108366dc82590d461a2c3528a750fc61ddc10689ed18da29542b3887b139627dc0eb8a9f1946414458cc1b720c12a7e54f850f04b21a8c6dc820d13da31b434586a514ea1f8c58c809119a92a7e10689de93ef280428789e29397272c28789c690f727fc28789e08acf26242878984841b30742858db904b21a8c352801b0d1629d43f1887b0b3624242ff90a50a2a029c4ff8989134228042b3820c9213166c12c8a750fc6328c3cb80a70c0a2b3c67b80cb0aba157c2fb8fbe90f71f8c12c86a30d1629d43528c1d1b7211442ff86f7063d1cd62c08585153e) (ReplayFast.packedGroup 6 0x142c04186e70d9218bc6d587db1e32231c3028beb1422273450589ef18561ffc468462f8c5e1ba436f8511010214248b784270efa4694041901d0dce0a241d283a30fa24b6401c88c70bf63fcc00683dd07be13d2317c51101021b9c374916f084e193c3be850b234a020c36487d70faa0a2430292d91e32231c5f58fc31b2a34d2213c7310e5e1ae401c83a5067d020632791a50a220204650878d0dd2020c3be854d24961b9c36484270c5e1f5c3ea86c702ca4d72040c77d234a020c80e86e70dbe1b24040862f037241549a78349292a22fe297903e8c5f231c5f5862f1421109e3be80830dce1b7c36487010e621ae40f68427118e3c645f58a0d14221e8c4a6894f1102248c89d907d1bf9109e0dc81968103469432780170a221df42858083203a1ba437386df0d92292c213849d117e16442cb902913be2fac0408655243a120a45fc0170d9245ec244925107c62fac542877f97d6230c69c8a5b129a282c3d1877e884f1b7c3748511084e292c8d2864f002e1df4041901d0dce1b2445f8afd0f1e397c5504afd8f262bac3eb859113be17ec5f590032052057c0ac808105da0bc409c40818cb60f8c1ff93e5001a34e4040894d06921e94a4a4aa18f1e1f348bd86250ded22fe8d2864f002e14443be87d927321f6c3c787310d7245ec45f81ed032e3c62213d1a50c9e005c288877d0dd21b7c8b5879922da195478c88c70b42292c24183dd089638fc2134a4b8a0e139421348c79c4a32fc006464fa34a020c80e86e90dce1b7c3648e470b823e1c57e834917d65254317c7a30aef2534297c8810ca503de07b8a2a8a231444374916f0a5e3fd472380830dbe15dc2858e6917f627ba2bbcbf10a2114be1628237037236aca1e882e8a231b9c36f8a130d9232ec3f39027141650ec506895d0e06248c83e42cf8b1a148476a864f1c4d0a1e5148a3113f2288c5028cef13ad09be9f789e283271c0c5c2410594461dfc647857681ef3e2450140838dd6011c0828083032603dc297851081ef1bac0828083032614bc550868501ee011c37386df0fce30543c985a1142652bc00681b91c66196c22f8e9d0e0227bc782897083271b9c50881050d92283c07dc785126e2d4ca5d40f78a5252e4251932f087e56a41438ea88107011c37381051496020c6908a2d196e5092041ca4b16ea148c375810504de4c74023901d0d0a3d9c3be88c703260b3c07d8083253215749f880f70c5d348608286c91372268c8358a0e96eb1b24373810516ea26e44d18a1112e2277c038924496eb011c0828b75286d34163f38f08918f12843958db5118d2dd65ba8d05149503de80e80f71c16173c35b8edb1d39341637380470dbe34145074d19a41e2c6a682c7e7063d2dd64d186e716ea284265bc9c3146253ac3c289351622296c3e18e670e0207349e74b75820a26e4364906a94971b7c50686e7020a1b245058047142628444dc870314a625645a98e228a5f52f4137c523094610141374105820a14bc24b4105941e14c4082901d0d9237c407e83491d66011c3648a4b02ca2c9465b862f007214a45ba8fb694970d24364834306821aec3bd8b250ba514be80e80fd0dd614ba298c6e7142114be291931d065f174c25194d2820b407407e80470dd61b9c3649299065e04147598349142237c45074105a03a03f429792df0dd61b9ca478105001a2d3c09a853114950416a4793750942175409581050056124c0064cf78a1a2dc258dcb1b0071021609a8d730bde02141288da0996b23cc71e4c4b927a24d4180890714b62f349848c4b014a1dcc3ba8b831e4e32266ee881e8d5302242f8855c859314942fb8d730dde51541168f3709490556045830f0b36006c5648cb50d5205546448bf3016a4294164840d202e2fbc17c4c898d520c3c2cd8cb502aa32249e880b499ab3d9470f912f0d7d321615986311da521a6434914498f700cc4174c31856630c2636c5b30b62044c1e38a60986f30dc0cb4c6999060dc45398eb0986306946014c2f85660694411929e983b1ca463d8cdb029a3f6c1d18a870c5213ac5624c1595de327c3428f0d0b362f9c8048eb51f3930463ee879298073d841b08df697b310fc9c94ba9801610fc4764b9b8d2210e45cd867d0e02378a5cec165152d2c660278c1495cb022c8184ac38b2e031255cc3911c6d29f61c889ae93cf166c4f341b7858e06da53ac5832042036a51bc30d146d297621f867693ff04cc12e82f306f11076050808e863f0c445eb40578fb22e7402b942685130a240f642598d0a0962171c2e3083a0c7c5c38a0c863f107418f80a714190c7e18f841d05c61654290852913be27344d18a0d17d628444c582b312160d847948a131412259634b8d42883b0c7c17185950a4214a42958f1912ca27fc82687c90fba277c4fe8a13083a1c0c68c49ff92ca148418f82e30b2a1ce433089a328120acc4ff87dd13a6284a4ffc7930e221aba4e9c70323d1259618f873905c602dc2908f1902f214a4295850b13be27344d18beb14220acc6138361129a254c84e88f91102209c403807300d6348c31b87f11412210c3e491b3027e05ba482c66112fe26bc79183911209251615986610722529c64883610a8e075c90585db13110c7e171831f1fbe282a485c2b311950c7e17185950a4214a429589a31416262c159831f17d6)) (q (ReplayFast.packedGroup 6 0x392205ecc17017903fe66792de81f31ca435f400d81f20032049c0ff001901ee03d800c80ff01fc006407d80fa003202fc05f0019016602c800c80ab0154006405180a2003201dc03b00190026004809282170024085410980120422086c009021902c600480b0800f001c08442af931e25d44e891bd143d0a1e4c485db130909be2c385850c4a188c37b42638a1e17641f88cf284bf3c441598e8b1d0d068628785d9095a33ca0cbc60b014a3c0a092c6c90dce020c04080af01ae04944ef8beb13da1a7c50887a3129a34e443a853f07c6196c0cc9257134504963738a11015e1a7c64e86c90dce020c04082af01af02bc34f808101061ba436f81a101ae049464e858d041210146898b1924a2411c3fe4125815e490405781a101021b9c36f86c9141a268c5088a0b139a25c44f78a4f1526253206bc0af03421a7c04080830dd6407437386df0d92149c2929241001a06cc32d854f0a96049450889a300321dec06b837b2aaa097c3d28033129a0aac440821d039a032206bc0d7046e1cbc6c78197070607344758a4e824b02bc92085210a16068404080830dce1b7c36482871426098c4cf89f507220492131c2630c1238b44d0426397aa256c5e882d683431a7c6c087d2819f018c86440af815e284c37380af0d921b7c0418081019e0e44a5394a90342287c4d4899103ae21a20d0d4a9024a064e48289a6824b293c7fc8361128e025ca0a8b110c0a1f0c5678192819f283409294a70342033c4d741a1a94e068479187030566263c13788ca83432f94137894512090496092812f872228c2092c391144a26bc503899714aa27ac2ed82b31a760e3c877838d251601ac3828ef0819f281c4cb852d13d502d60ab8138815f02bc3738083016a020436f86c9024902be3738083016a020480e810f0dbe1b240578651025e0fcc15880ce8337143c4ef40cf97d6284450689a31416262c4ef80cf0f460d8413188e90e0a1c1c4a68bb300d60e3c69c819b03420faa1f9cecd0ef90abe5f589df134625c403890ac825f02d43de808101061b9c36f86c919922fac2138a0c815f02bc05a808101061b9c36f86c9141a04bc3be850b055e0fcc32d83ff081e2fac213ca111346282c4c589ef184e0acc47490ef129a4a2c1c7838d0e0a220480d440f9d8a1df21f9c0830dd6407436f865503863bfc06b872f086a2b14938847e81af001c00583f300722acc06b42af825e1df40408083016a0abc1718efe855f103c1ec8ec8825f020405786e7010602d45f586c90ef60b2c96f8ec907aa0f8c1ff84270176277c5088a4327c902ee7318580815f1b9c04180b501021b7c3648451025e1654057877d0562282c4ef82af0f16109c05d92df0906306c9df40bb81762832241c0af0efa1b9c0418beb203a1b241658a9d074a03d476487010d720f8c508834306921eb44a68d39191614fc4c587731929109e04186e9006e1cc4715840f1d9254bc1eb90ba855f1b7c0408451025e165437582af015e1df437386c916da109c16581eb08de0e8c3988dca88df398c9f68038825f1144097412597d653146be85770249114605a85910b3a1a74373808317d6020480e86df0d920c4c4f78a0d0f2a114477f8ec907c611bc22f83ff001a4b7c07c8483068e1ae43ed86051509120e36483830f9e1f4455984f50d760d141a489df18ce230c69c8a5b129a1eb4a64445197d64a3405d86f4825f02d404080830dce1b7c3648a0d17d6268c508898b019e1e8c380894d11d22f441c1907f0129035e07a8ccc819f28345b389a2816b0204041901d0dd21b7c05a869d124a165c20587d306263b2432d85210a4a02240c68563169e04ac7598a4b08fe039c22584f10d8d02d6041901d0dd202d492885210b1a389c689840500b200343fe819501ce1d9436340b58dbe1b9c80e8081019e11442cd808900361b2406b851101c64fcc3c680b506f614bc09c894d298a175c6be8125aaaa1ea205ad3f3018e149c292800d101602d206bc6df0dce407404084510b3602243648131025e04942b1855d080a149c0068eb3298a035c6be445188a227ba02dc05b016111464e689a31416262c6398970859f293c4d140cf8102020c80e86e70d922bac167801b019e1f643eb86050e021cbc35c86b7200611245af815f02b23a6c241851113de114496f834688a315a4228864e8ad327444cd89691362260c1ab81d70ad21e92327ca0b0846502468645118112166c06d4483944628144ca89f913ae108c0eb85151a190b5eaab856f185602844b440cf81021b9c3648a11019e035eaaa88be819f2acc39787d509d613bc56286c71d36003419b8a9a8103020416285110dd64074241830d27f206fc5ef88cf1dee409c34f82d701ae033c06982fd2482196c0949469107e18be398872f10a200e2241c6e701020b1436f946a81771dfc5f5898b14220a743d18be9129a26dc4de896710ba220428781d718fa0c1c05d8540884f262c506829d13722fa450840818a22020c80e86e90dce1b248d2877d0c9e005c040916f084e18bc34e87ff1e32231c24185fb17d61f547f9800d07b240543c782f700c62844521805c950b28444b894090ad21e8a3ffc1b925b23964a1e81ec89071ba48b788610d3a1df4041901d0dce3c6446386290bf613bc2728ff32926120a317c0810a221ba48b784270efa) (ReplayFast.packedGroup 6 0x28d400c82a68c5732fca2d45cba5be0d122e2c781160a1d2200ec68700390b0631a82c110450a861588aa2847757ac3da41ff968e294a0f3c07f0abd070e00584ec81ef3aac3ab80f701bb148c023877d031e53e43f9855f0fce03743c940f78b1a03dc3d48eab17ea12843ab84430b3626e424d8523008e070c0ff8a1303ea268c0e081b903cd07fe0d981bd03cf00acaa2929883873aac5fa84a10eae011c31591230d821cdc34291d50cfa4f840ff831281ef1ea42cd80191d562fd424d84a10a46011c3f3878f0f1617bc598823b0efa38bc3dd862b0562063c83880250d82070c38082a1039a284c65d8c9080bf04143f3805f1d1a40d202fc10500be1a4481a405f83ce041481a86f901ee079c7348beb020a284c50885c5142239a45f58a1317e240a402f87010f82282468b895880bf348433b86790866017c0f48acd046a0db453845c5a47251da0f3c7e7020a003c24b86910df234847468a0d07521dc438094e70cf21df402d819103ce4ddc3608b1b0936172c2e286ff02ce00940bb477194261dc424b89b919762fb44ac896116a6201c93f83511a551dc64bd812f13f21f0c050895b1a2a22045028c5116e9139e8f7870f072635ea227c6d5232a13fa178cb390ee22e14304844f14090a1e3d188a7128e22742d986cb0f46251c588894d1a721f043e28ceb0e12051c52288b5050e12a41f7848e850f465c2a2803f1135086e34e80af1a5d04160828d0517061a7450989a3062607d44dc84971a5e04943f391d481ef4c2c07b41058d3a2e0c68280171426041469087e709ce1e4c3ca821b0bf60bc44dc8bf11dfe23b4219845f050e017c32b865b203a0bb456683410272055c58d42f194220bc44ef421b8106086ca7342f197d639a44f691811c750a1e178900f203a1962082c0af0d3a196432b81c1037224ac204802b07fe3d54082916f001a2de2082cb83015e003c50989b9050e0414360870124ee55b2495c00f1ad64cb2143c9b9001e284c112810506a20a1c82489e51406305c43f428786a224ac4c782870e0655b2495c29d125534162e08d049ab7448c01b8d6a9a0b2e0c682869d015e003c697c6590cae23c420483ff09d92e0e34e8d2f170634f678e86e711e2195c7d086c49a6b2a344ef4b83970634be34e809124b2024434e8d279e3a1b9c5fa86571ad610241ff8037224613b2690cfe727153436292855d0ab2022452b9344999f0f8c7638f9c996f0f8c77242178116085a5b3c5210b1a4db42c2816316cd1eae36487aa996b2c0c659c40529a532960ae800699430b14463823714e23aca276c6c10d8a13b42524c8f9c9e1cda618c037006618a46594927924e3dc25cecd45173a152a54bc9c913f2276c69b89f08b0713bc6a244418cee11042c187db02c22a5a5cfcc110fba35142a58fdb173e357a5efc2c517be1df260bcb5321992b9e6bf8ae7238d1ff614e8897187e1ff45224ae5971231f2564c30f0b362b245724c01872230c25d4c685175118863f3862097f7349c9c581b7094610fc6fd83e096d31c5c36046d9a01e018217ec77b0ab1085e03b81c116d2157c17b8405271501de17c86d905f9000603b8001042d1d96205869d0b2e122424284e30ec92f065e0849697d31c243068b8c97bf1a1429090068db31b649c54b5b9ae60dd42fc8d7316b607045ef82fb27162f96202865c97bf35cc0e085f916b6155c32e4bdb955a0b7a5e3c7d50fae0e8c7314bb5870636c25d9c1cd21e92e0e79a8b75892e26e20c9c7bd032506be0f181ae96cf37b4afa84110abd2cde9c5925092132fc478c82371212396258cc2b307223df45274b1382660d0a587c5e11025247e383891e961b14548c94afd8bb62d92388cad70e210fd61fa842319e2115439d864695430f547644a9b8bb62cda4b7c62120aa40ea038c96f00e22772549c9cf13063fec4cd409f8a2a182c04f856e950b176c16a4a5986162b9252ac4311cad292e33782770cd5290e1ca91a694771f84ace846f8fc611ba51bc515147d281e3c28b1322591c8e3918d5a93a326dc2c285810156171a4dbca3b1e31184e30991e68a031a34280876682b726dc0ad8006936f4c9c0ad810893132ed438690be92cf1e045aa8a2e928b0acc84b490587223d82475c60f072a1f12169c63111ee2d4c46b8b7705a61e92467c361219922fe27e874890af01c443d48518f5a253a41fc7dd029b3c840a6480b839a2be23ffc6f902a91ff61c7816b077d1f4e2cd920c841f083c7ce47cf8316070a3e4c685183d1eb60088b63161e3af48de47a98d3a2eb23bfcfef178d1d96a878bac815b320c5ed915880a7163405380ad00a51d0634f86588deb1dd433383068a77067c29d89008d9f1b3c0d18f0e890f16445bf80170d2210e4243402f8a1e16cc2d8867f01e200bc24746a9961a3942328c06300c1193e3c2893716a6178c76788c48b3b42549098a68834f1b3c1ae81a71fe10b5658f82d5219115de15c806b05b914ee3b987770a75077e42b81de8ad3226c3248647033e32922a7c58b25c9152e3ee87d68a5f2c0c3be451f80de147a296c0470ff914ae3ba8b8285af159416b45278c621d02241c00b1c3502ee29580ba88a31ca465a442780161f22207c04714250fce2948a5885031ca46004233850208ca1e2c5230d510b261e282c887e30b1c51b43eb8e2e)))) (q (q (ReplayFast.packedGroup 6 0x34a21a9c67722d2185469442319b824e0c360407180e21a4c394867903c60c5c11840718d261ca41a9807114210dee32d83d5159501c634980470e520c5c33c81e300e20dec4f3835317d60c444978e95141a160c6f98fcf0cee039c07c86c90f46253443a841d1346495c3be819907ba2b2a2c1c7bd1992011c5f58a9713be1ca433c81e3039a19dc20c85830c0a36c41c183a5007248b455d86c725be534c196805528a6088463385e51185160e110892686f71a4c394835306f62842220cb0317e10dee02389fd0d261ca433c831703c601c44f785150d260c5c394867903c601c44f78971014219dc20c81cd06a6011c2b888d111b2221c49d8307243210743ba89a30a5e0c345f588b113bd0d4e33b8583173908c639486790cee011c7228e1701ce1b040148f1e80e31ca433b8047173e29747b78f191cc64e846d88441153a408c0ab83ab0b2a26e41a993e10bf62fac50882b129f20d444d1876106f604e484e89df1a7208c42878070883b0c5c34982c525be268c20e8a13008e1ca455d89fd0cee29745ce803908320f6c4f78a11074a03e428a8db10d9218146848a4e883b4b7c1588693083a27bc52e843f0e0219f40e691e8883b1fcc20e89fd07222f544ad888117a2370caa586930f7a279c6eb84190cfa07347078091028d107624b8bc113ce0b144b8841d13451fce2b287bd0c0a39a424b8bc113ce1d5416289711252268c43e8a108bc7178c73846fd81420e446e1462196b61584206840520224faa2d6c00d005515ce91e81b1160514e61fe855889071b7c5b4420f9e3a083c37e86e70cae2fd469384bb28d235cc233420f9f8a2cc206ec85f0dce3c7405387dd090634f4478820f14c60374082825889071b9c32b8f1d0122496481c420f8dce3c7447886c10e5a371c37386570cfa117c107427b8d821da4356827b05510d5e1fe855e86ab10fc3408581275e16121a9c77d1e320f7422184e911e638c2193caa127250076041801d17590b9e17385e10bbe205a173c7a70f460d9436a881684e31dec2af417d8622022c80b917f146a157c77782e6828f02f431040f389463a14241404b8002012c0798b8f06ae0ad416d899706a6252c0c48b53246e52ac3d340f383e209c45c78b5306ae0d543d3404b96a648dc1ab87a7096e21cc124818911160ad41c59435177a05f408b8817121e03cc46b85ad009503ce124895e809721cc5a9923704920d5c3d384b7102e21ac3fd883d11160ad47a2804b01e600b40a3889c84e30ad44398b5306ae1e9c91b84b70f8e235c1248b8f05b614e42f3887316a648dc12483570f4e12dc1938b0e83132e3c1ab8d490312222c5a9835700023e5c3d39237096e178440b886b04e216b442782b505a2235c3f981f11e6906260c4853516a60d5c3d39237096e3e5c5c794a2831315cc5a98001246e1b2c7cb83570f4e222c439818913d6455c4498117264a09c40be90c110cd224e5a992370d960d5c3d384b71f2e222c15a87fb102e1f1c41e884f10d6235c0d582710096224a0c4c87316a60d5c4458b8f056a135441b886304e2062416d489382fa525a0c4cb53145e0d5c3d3923711160ad429c806b11ae03cc0a39435177a224c0c4457396a60d5c00087a7246e12dc7cb8b8f219a17844f5881322ae3524193cb5306ae1e9c2f09237096e222c15a83270ae522767a1943484e30d5c15a8323264a09c47a145738f8e235a22bc9e50d9627821e7c63113e10c9e2d6851b02fa4c92000c35716a61d043d39237096e17845c78add0492204c415881710d60ad416d879f008e2fac2b98a090a6a106c50786c9111600040328da707c61034202840b09da27343c18225127a0c9c45785ad147e1f1c79e8011079e115a3a0c04713f915ce02389fd16a60d5c91b87a7123a12dc2f08813171e0d5c15a8c392292352a20dc57308362d4c91b888b0c761b241ab87a70bae1d0475247c784924e9c3f947418fc24dac5ee87190fae0e0c0b29435044a1b0c9fd84eb22c21c9a31dc63b16a61e7c3e3441b883618ee02385738ae6284a20dc9fd113a2e3c3cf8d0317d616342cb859b13de25c44e68add0332106c5058c73131604943a0441b8a2a0ad446b8b8f15ba06040cc835700ca028444e85970b1a18f433086850cb6101475081cd24322214436841b0c7522762b9888b171e2d4c1ab82b5081e48dc36482db0f4e1e7c5f585d7230e0c6c0318563081a13b411282650641224e01680f28f8f2fac613457391162d4c15a8a4f0716309c3649435177a08943e3889311da2da42b989e3001e18c444e89dc8ae70ad45a98c27149e1b24445838b286a08943e388ed177a045c25b8f5d0ae616a42f3457396a6309c52786c911160e2ca1a82250f8e224c5b48bbd125618f45c782b505a20c6c2b988a7261d24ae3e3831b00a627bc4498b53184e222c1c58bbd022e293c25b9435056a3d745c7835715ba4524407817d126523b65a983570a6a43344fe8b69001d224e3e3873916a6309c445838b177a045c52784b7056a3d747bc47c796a6309c445838b177a045c52784b7286a0ad47ae8b8f06ae0b6c01f8817101e213c4358837141a29446a4817d0356309c08b838b05a20c6c0f894511d4e3d0c449802d0e162c4407985ab0f8d229e318889d8b5a235a3f9c6411fa11dc62f08b568eaf424c2a242a78d4a) (q (ReplayFast.packedGroup 6 0x15c1058a0b11de538c148887f03be1da2105c31b15f21ab40e68f1f24b62da443f81df8d924a4a07bc7f903bd020e10a89b906a2082c02b860513de28340418a13008e1f6466d89fd0706282c28a86071d120aec4c58c611c464de44a64083842a26e410587bd1cd24a6c774835301064d8c7558aef01ee47521a9c2150f7a39a410589ef13721e7c94d87011dd2015c33c845f20da253444083531e1224ea22fc49b26ed085610580570c0a085402384971426148c3c9859b24a6523c2eb87a3129a22045f88c04842b181410a420b80ae18143648a0d0d9628243ca87930cb2195c10580f7911e011c07b8bf5001e51a4082845f203d223e3028e690faa2fd43978d6a8417082c10ac2151cd1082e24b852301fe1df202bc6050416015c351888f0fb21f541d287251801223e3028e69092e1de655185230eaa494c99486e5045e50cc07f86c3299e4aa4a5840578f3e181450680570ef239a481a84970a461df406b80fe8ef3181410ac7d90faa0e943978c0080af181434986851316282441889a3042a015c7344215858a2f02105c60513720d4410a8e691426082c1c5868b0d261a14506898b1a12282210ac9b906a227bc02389fd0a2a318c5058cf115fa4a3410a87790b56223c132832299e3282c302863114122f7434f949d1419318e302868b0d261a14506898b14120a746318cb895fb434c50689ef008e27f428a8cf113be518c57e4cf193de011c4fe851506a218143ea87011d120aec4c58e930f22273261bc653062224ea5d1c77b19e2108c3808ba30d82073461b4c53939a314c505444581ce49cc222443b88763662694ce271bd108ae2fb8d730bde4d1c999822a94b317dc6b985ef045a070a281c51511ad021e35385030911005600a830b010e2962693c81710dd23b61c188ec87f71a3438f83fb27513426365829d21d933f63848a44991b33f4a69465fa2c2197c6ab4c818a4216348b08e270c0121ce64687c281030c3c04086eb0dd2385c3948d011f9e36d2213c4271a1200644398081190132d634f807101ae196432b81b31969346696f852e9a2f163429083610f4e293c2eb86c90ab2355c8c39251081a13b40ca94f89a2742d443487c3039a1c049674a6d91e229b2684c1bf0d3e0c3464d82128edf09fc3b7471198261c42682c3e125bd18a601b80330c5128663bb8ad9179a2862603cc070cb1073e6c28cd115e21a3439081ce8ba318142e88e688cbf197c6894bbb8816405497244e59776344a26fc7e1157a137c27293a894ff075c5479061070629fc5094d03858a08dc29742178b360c3c10b4b85970a123a5e2c7910b2e029c9b883571789322682d862c990b2c0c2b044c5898a2c0a639c623250d2076290881c989700dc3928ce888b700a422d4c4586164f4a5f9d45b0ab9085e04582171d5e2c0a054cbf30a4216340544c178f5e557c52b4ae5941a27346b38971131600445724c0592e227bc0508d3e980318a401c94b30fb12f3e2b1855f1ae650145814b9f81160c2c98d95c4973b1dec2b94b85916a29125bac43f1d3501de045830b037e01da5b0c1e305d12d1e0df9167061a2c8c2aa8076967b377448d4b31811a4eac0154b1b873a2c0a587c08902712c160b18c1a95bb360492e4acb8246179a551d4d50a462d842518e85263a08bca6e826120b52a86383937e8e371c6c8b7822f299a3d3a54cc47b23ca203a54bc775126a296c180852b191128d649a8bcd127a241c50cc2ff0ae11bf637e89fc940b321443f41f3942639a45ea895b17a227b44f7856f012e209c04a8a0d142607cc0828193130618c408841f3862207ca501ca8f0fd926864cf851513411c4675c869f0e2128066e689e2879f0f3c4f949cf95b2296c67141f983ae004469c885d191607e40fd8dad04822a6a088c9ed170a278c088898e930728544c6947f134924be4978a1492c70acc4c1896912e6258c211863129c1260e15980a1139e18c43bc88d7110e234418394d903ae260a4e7c98d18e6273a4eec9f917c6267a4e8c9f3140225d40508d1485e32ce430482f1140527062f78d8d08cd264e4ad897b99162f44a6c8cf112e5257e2118bce9267267c4c3890b13f1232e4d290a1131a232c50d492f934e263c6008a22921f243c50c492ba2e612f40e1490f944218c44878a209253108c6258786921f2704933899291e71b1c27584be91db35945f848a78d2a3462452cde7142d056e0ad8584913b0c8419481151e990a1e2ed850f0d960a1a1abd38b0ef61664045835691271454847487d8d2a10e42c989d090e70c3c7ba868517ce0df46ed8c9b16463ff40df902d058a034ca3492ff06f638f43f348618fae1f549698e62901b2cf418447618b163e022f2c2bd1aed0fee3468c0504fe2d6212fc9f1188a25ca009c3a5067e08bc1a080f50056129c6d580930786160c4308db1008e295c35f87b70e021c643ee85e50ec2175c6b984c3098e282c4ef8dab0efa3c643c0893d16c624dc58f850b067e08bc29f854100c6097c86882f70026168c18c81bf1ae22e2a009c06305ee02dca2981c50c7a476422683fb114a203400987f3941a262ca048c7c84bf1e0449b8b1f0a7e24d45e6893d120e27bc50689fd1346299c6d6825f0c6216ea3b0c0f5266117961d2834101ea295c54c87b68b0708dc117809301ea1264015441d81ce) (ReplayFast.packedGroup 6 0x297a1eec5971b350f4e7aa84be877b0acc5028a8e872f2c842a14353808e1ca433c8677086e10cc25f8325850611ca163c71f1f0a18a426f42a78fc21a2c38f8b9704e62af43f186250af61c8a139c7e116b1093625e86be842b085466a84e50af908560238c8122c200a425e95bf0d7e332c3978e63007202ac56741df801610f49ef41a3858e4712041c6f32499015e3028057010639a44fe87e103be262c506829d034624844a6824d24ee27bc2ef85e10c16181c1398a0910621b2c63582a513461e94380844d06c6203c0aa87db1036074c4b88383219e2e2410a4273854e020c4fe824d13de181c30585e10bbe068c4a6889703be262c02b8e690fc2283414e89a306c23e5c13942a7810627f412689ef0c0e182c93b85e10bbe068c4a681df1316015c73487e1141a0a7410b801712e20a9c3d28363101e206c0e9838d219e220c5b1876504290a9e0ef898b010609344f789fd0c0e182c2f085df0346225c02b8e690fc2283414e86d30f4209ce40783b9071a206a126c08313de09344e689fd00ae39a43f08a0d0346253413981df13163e6c303860b0a2a225c30287a30f4e1b4c1b287fb101e0364423881b14163ab441a816e849b020c4fe80571cd21f8450681a3129a09cc0ef898b184e268c4f78f9b0c0e182c30285c1049a1e8c3d3897111861b4c1b28a5b101e036440d9307071a433a139d3b7141109360d1894d0d3a1e8c3648bad0cae3e544ef42159df627320d1c057010639a43f08a0d03be262c4fe86051102068c4f7860b01b2282c10a891f0e021f6c1c1824d11d2268c139835106c60d944dc8811260e129c8678e4712e109ce02b80831cd21f8450681df131627f430282150e021f6c1c1824d11d2268c0d180d913de181c3058a0b123e34e414e8273054e007c5a88895176e0ef44b88119042e0172153c273053a20441dc86d10db509ce14e86d30db60ee2126c0831cd2068c0ef860501b202bc10a87010d8208943ed838313fa27bc30580570fc22834505891f13160a7493b85ab0bbe17844088363077222545a9888b1f2e0c944d18d03137108564f78605010639a40ef81a301b2282c05789fd0c0e182c645898b00ae1f84506829d042a49dc2ef85e10f522734211867103aa206c40783630da6364a06cc6850e52036474e8d011be6039c35f936703d10856139808313de068c7348c8b1102077c4c580570fc2283414e8605049a08541a4835113720b1447f8bf119c6282c34287291b623a7468083a507ba4f349a69367180d09364fe86070c1639a44c58605049909ce04189fd13de181c3058c8b1102077c4c580571cd21f845068605134623a4126c3831b62282c64a838d0a56207a10ad4c30771068e4f780831cd218140ef898b00ae1f845068a090d960a9c3d1894f124631ac38087db07060a744a98807042a046c0d1421583be262c02b80831cd21f845068a090d960a9c3d1894f124631ac3808d4111f21e7c25384fb095a273493c8a0b083a48220d1c08313fa182c02b8e690fc2283450486cb03be262c15387a3129e248c6a0829d0e8a31ac10a89df254e13f445c88bb1036204413983630346093210ac0831cd218140ef898b00ae1f845068a090d960a9c3d1894f124631ac38087db070620c44d1888104290a9e0ef898b010627f402b8e690fc22834504883113462204302927713de177c2f082a70e021f6c1c182159a12020c4fe86070c160d241a883631372203c162881b203209dc10a42a7810627f44f786070c1617842ef927703be262c02b8e690fc2283441889a30d960a7465c8ae306920d8c4dc880f058a206c80c81d3071a0856867897083bf077c10a8a090d3e0a9c4d181bf04810a9e02b80831cd21f844fe89ef141a181c305821514120a9c446894d119e3e5c61389df0b56177c2f08cb5101e26e440d838717790a9e1b081df042a282434f8875195a0664120c1250cb108560ef8a0b0106015c73487e10c62085450689a314a20d844a6941f11f22ddc0cf851713dd0856120819903be282c0f8808313fa015c73487e113de14543058607141a1b2c5bb821511ea2a541b1836515b2253c29b87a31036177c4074241861a077c50581f1010627f402b8e690fc227bc28a860b0c0e283410a834906a20bd416289b8842b1b2c31887a5283e25344a7881f103623e44138923109a179445c927916ee23741f483ed048222fa105c1bf0d262c7464d865b168e11dc21341df810601c473440ff80d601cc530408380ae1e7c02387e71426020c4dc80ff0d4a077c06189a3083621fc405922e83bf015c3cf80470fce03fc35280831372284c007923503be268c20d887f1809077e07f80570f3e011c3f386a5001e48d429180830c0a0c343c882a700324c749fc8e33236a4a64a76952507a503fe04189b90576011c50980570f3e1f9c4c58f350186003c50594e310fe2d4c4458523071618141cb4083808e015c3cf87e7092e148c55186050eaa4ca492980290dca50cca4780ff0e3653342eb89a3200a309c1c1894d1102310469d80970ca1015e302805701062f7473481df1372125c3c985970ef1077e041860517ba39a4509831b0716077c15d87010e2e511400789590a4614f20efc0830c0a2f745098e6900ae077c4c58d631346106c105887f001e4eb460241df810618145ee83511426))) (q (q (ReplayFast.packedGroup 6 0x204351805d0b22350c06689a3017a326418680af095a19620a3c53501021a8c02e85911a8603344d180bd001e27f4287927719320c344c58a0b14260e44547887f16a6235c1fc919d0c621b2450482cd1fe9033604086a300ba16446a18a1307220b445f182b310d22aa48798b9b281101760a38a130a6a0334007927700ae0204834897113de14d400789fd19ae2a3405090d512ae382446888d928122c7c4608887219e017463385b10b660c1c1c7806700de0f1c15e8e7f01e1051e29a80cd001e49dc04081471af243cc187898b1216268a0a3c0cd13de14d400786fd12e1033629a80cd24ee335c02b8081028e284c3f08b971e12062423283fb1c1234d20c4c71f1c85051e066853513de1ef405e82f51345033629a8057008e125c50980bd13720dec4d140818a6a02044d180cd12e22aa40c48a1303f6125c0a342938442150a0fdc53510f627f20c4c535008e0a4a066c081019a28344d1853505421f841be818903f6327c505842713162364159888714fd062629a80811346033450682a106fa011c93b87e106c22734504818914160c7c50489a3131627341598f2914161a2c163437d8fc20a9c2ca879d147626e4329863b10fd0a86509837d0b2a020417189a307220acc5d5886918062c6486c8641141628240fdc081019a28344d181fb0542284c1be8fdf13160e44689437d8102268c29a89ef00ae0bd424b89b906f718eca2f42f593fa0e4485842a18fc20a9c60a41fb81020334506853503f60a9c2d0896483f725c44d1853503f6125c149c85713f907ee50989a312e2051e39f89b88103273429a879f028e07ec1be820b0d0a28344c5808113fa011c24b8a130fce26e45f3896f12e20dec0cc880283f7051c29a800f13fa49dc0408a0d0d2e07ec3f08e0912ca2f9c2d08a3b1372194c1a8887f16a61eac53741fb828e14d400789fd0102284c506869714160a8400c853512e2003c4fe850f24ee18f44e693f92812262c008851f05ea216c43f88ab120625640fd90612312136c4758293057e108422c42f58a1e2c7c5a991e10f461e9c1258f78854314d4007927713fa02dc5f0842705aa23420a3c2d10a6a051c0078a0b13fa49dc04082a1142628244e68631089e143c29a82211716308c47d8abf118634e436b817f162225347f088eb23ca2a64a9684e710350a864e68a0903122834287853504421f84704898b194625c45c580111846232428f86d50dae22bc01188ac831327bc02b8a8a828f14d40a3804713fa020450687e11d2a0a9c5cb830f0b41051e29a8a090f3e284c05e8147141a020436589fd092e2fec4dc8057252d033639c85350f3e268c1b080cd141208844188a510d96262c4a688f910ea0bd432387e7206a1dd418f8a7a819b268c39c85350f3e03341f389fd008e125c50987e7137247540c488951ed6262c18881f995522f8a066c9a306c214d40078a0b13fa11dc0fc88cf1426253443a888117a2109c2ca80cd015e262c15982a1151d109e02b80948543268c2ca82e30efa099496f82a128d20f5466580ba87cf11dc50980811346233c4a688f905ea21d469c81f90bb616a41f3898b11d2109c1718ba929a60992213c685199e4f921f3c685193a4f941f18ebb24ad0bd64e68a091062348c4c58071141502062ed850f139a14ac0fc830f0e7211dc50985db0a1e16a44e68535084e262c17a89ef00ae0f9c505868509be253469c853f07c602049b144df8d0a0fe472387291be50f9e2ed850f1856257c4688b5311621e9c31c836307cd0bd61878be103ee25343d383f906920b1417a84ad83723fd20fcc73908ee284c2ed850f139a25c400c84df09ca12b469b898b1412004429e8a0b0fe650240fc885d15ca1c043828707137223b43fe453d8e722f7c342885107f111de2d4853508ee268c29e857b90ae25c229ec4771346176c28789cd0a561e7c3de87390fce327c485898a88ef1e7c3de87390fce176c28789cd08ee328c28b8d371416305450444778e72176c28789cd0a6a25c469b8a09084e262c29e8a0b1dd211dc5f6453d8a1e176c69b8a090d0a1eb44648883129e46243d38363153514ae69b8a0887cf143c58f8b531182478429f87a707ce047c409880f0fea22cc33f4517939a33bc4f744e5808e27f4287853524ee273469b8a0912e212b44c589ef00ae435468388d5085a282a256c04713fa143c29a9277139a34dc504873909ca283c21384ac89cb27f4287853524ee34dc504878319e624dc1f18c2916a6374c4d141f9939a14d44b8804713fa49dc0fc8a0f0f0224dc49e8caf163e241c36981d1153507e64e6853512e2011c4fe850f24ee07e44f780571f72108c4af8d1111be24844a6892700ce18e47bd83c918d907e60f8804713fa143c29a9277139a34dc50489710cc2137c0fc894d219a1e8c1a486c907f23fd41628b4903da4b6226fc971008e27f429a84ad90ae268a23bc95b12ba34e4645892303a23dec54d4473825a05da22fd133077110b634287ac883b1f9c746409381260d021f6c3f70bb2319a1cbc9591182256c69c85dd0a82044c2d941ff93d22fac54841518a1e004428f82bb07da106c0ff83970c1e23ac0b5809d02a225820ffc60d0e1213e463b81ff0c82255220dc70b03a632421cbc50f148a206c40f8c3b11523ed4319889b085a019c1cb43ed8c12) (ReplayFast.packedGroup 6 0xe0c17e8c690e6239a450987c512b223040b9876d0bae1ebc362848b0e4e16c23b6c73114261f144ad888126622c3c602417382ae05cc2cd817485fb346465f833708fe284417e86c70d8a1c0439e86c9074a284c5f6895916a60b3a17eca111a3232fc581847f065e0e0c1eb849f1566284c3b682fd0abe175c031848b13fa34ec4cf89a10c12410487f476d942628442cd80570f8a1d964ad874f910230123a2c58d181511fe197809114220b1465f838317e22c0c2908d031d660d248b7836d19421c04146873d006a0e9450987c312b625646458b530e7e24ac8b9854f097612e450487a50d962834061844b18a6165ca45847e8e7f2ebc508473d8afa42e2197c5231546011c85c832f0a464c74a1994d28e631f74634421b8702086a393c51513dd072e144932b1a1e072a392c4f500711c7e8b789988e3710645e989ee8e0f37bc59d46fda68e29cc55b86be8de701744ef46e58ab21f4c2b046db9916314a232cd7308c915362a688088d5b0d7c16d469d9e2e246a310c5610c42103432a84668d2f39641628d8f0dbe153c35f851f16f1196e5d991448ca31b7c3608cf90d7e4aa49f34519a0260ae428c403d808200f2321c7730c862cca327c08b28a5186e63487af0c3519063dd861b8c361b0231dc6f50ae10df638c87df06fa1f5a312cf19046e3cda115c5f90455185652b87b1269d182e3738a590372119c2068ee48b8336ac666815f0252001a2d6c4f32a3618b22d5d2df1e6103060b5809d0181137e3248c2d218a3eba156c4df0559160e09390d08af7239459944b398be443c2a184b307de203c3fa82b91df9153e8b7840d0cba06e41798c848a7339642974465960614e423240b39282201c49a8a5b126e222c1c280b28a9b343403f40b385760d446b38e5d0642073405945198a32235a29ed1bb09d914b6751909101322922295c2b320c9147e11a822f0b0600e424a849f0b59141e51a878689cb1b5440844df8ff6211a227cb0316ba113a26ac81b09a912b631889890b3900562cc8015173d12261c78a44890b485c15e830288ef18e43fa446f926a2f3449e89231e4e46e46b78ffe882b041496c88c6829f0294182814f18e10d4e3c2893516e2193c534428985964cda100c3b108723c642c4401d84021a1c5d68353203a1b9c2058b2305124b942cc85970a9e1b2400e841484031a1c5d686df0512102c27b86b70401105668f950715ba11dca698cba803b1a1c5d686df05124b942cb801d06a6347c3948e17082a0804a698e4484030d4c343840b0cb610cc23782010cf511de2eb85f11cd238647d187a3129a251c4408b110f8a2ad21a9c68705120d4c690877c88df0a242058687175a2d0427b84e12a1d0d4e343840b0cb63b240c7877d0513102c6a386870cb62eb46c0846f0a461f3c47892cb0e020a241a98bcf0ac6132c300872908ed0d4e6c0840b1a8e1a1c32d846f0f9e4b2c33e85970e0210641a985210a163e0c50987c112b62f44400856d1d0511de3bd86c90bae2d3c0958f831e6a0d144e28cb113850a262a48d810816351c343865b08de1f3c9658d83175a11dc2448289002d11de60c874f0a0d11be2058b030372196a232cb030ab215742039508889f2c0c5f9444595462a0c96f94cd068e4094ab044278d5218842aa865c883b49443ed86c1066e148436086bf22ba06548fc840500b216221bdc5df06f50fee5a685210b1a08244a8855e87cf005c34e89250b2e102c5dd84850626148421893e087471a9491a437d874a0e8c01c87250dc22ac427586c3065a1eda1bdc8df129a34c217ac1dd071a0c0a09fc941100e24d452d838f027e0eea166c73d123e05061dc8141078105ee8ed866d102605ec86042c783ae2032150c7311cc50a2e0ac902102ea009c09681310b364842144c08920390a1e3648b2484eb46a486295de8483162c79f40d7881a10142058521008e035c3be84450a59086e11b8dab08e2070a105ca3929a507ee4758fe1103507e69168614807b00f418241eb8d824a743b6418984621afc6998222828f267c4f88831130d04160f581ed05120a2c72c40cd9e163aca05ec48b22e502be3f0854d1b6e1c9a040cd5d08dd017e01f811301e1017629a808100ba02bc02f89a3017a284c0828ef703f102f602f89a3015e020429a804713fa02f477b857a817b017c04080af017a011c10d40bd810202bc34e80cc80bf0204057869d00be033405e898b00ba0204057869d00be14d40239277141a5024092824108f2195c0cc81b907c63f24825877d10b63c6458f8c6713dd02f604080af0d3a01740df820b0481017e057808100ba14d43cf805f0fce409a057c535010202bc348800f13fa143c5048a0b24ee02f2057ca090a6a02bc0078a0b13fa49dc28780bd80ba283431886cb010211343d19197251625344a783ef07ee0af415f85e511f2322c49187ef117a149c42484fd1a821d2414d88dc815f02bc4fe805d141a282405e8057028e0a1c5094147810203360388352817b0174040879f27ba1072057c05d01021e7c023841d00ba011c5098535092e283450486cb010227bc02b827512b625645e88b5321aa388c37c897080bb051c15d89b901021a8c02e8c99019a268c186898b0b22350c29a80bd14162f8450980af14123c6c8fd8bf106da1c047258f18815f051c15d89b90a6a)) (q (ReplayFast.packedGroup 6 0x27345058a0d0d962f2a0e5ca1100ae1c04509862702ce4ca401c872b0f82274459c89930f35062606c815d29a632fc0288d051c4e13c42cb844900721ca41a340cb81b20574a6980cb07ae1af489885608197009406c815d29a632fc162925300a21b146658173066227f406585970b3600640e5873101f215f438c872f1422112402b8e9b07c237042a8813902b21f6450682ab0f1e1e2c1118188839701440ae94d30196166c92986c502e632fc162870102e3284c73487650f81032e92980d902ba534c36281731996009465f82c500a2389c2ae820b07fa175c6b98131019605c43138167265200e4395903482e328443808170819732fc1628a1113fa01440ae8701012e2c9c0588035019605c607c8719141a3874071c6db1299032e38080cb0f2e1e64071875300361a4c99640cb94260c4468a893280a3057429080cb00a2534c290858d1c4e009c1fe840507ae0f545b38ccb0b0a16041e280bb015613cc31640518a42534c2909253019605c4015874500a205743808cbf0802126416291611a0a10ec53b8ccb21ce48342eb8d73083210fc01c80ab159e18141508a130b5a1f045c3895b1916232c5d2892e80a3014465f84992aed05c6065852124a6163406c822f02e215646ab81cb04634b7c1eb94dc82e30364290858d0196056c1b8822f005205c480292df14c618020b8c0d90a421634065815b066632fca69415b845e0cfc1a192df29ba298c1ed815a81971484929858d02ba036411886b90d6e47342978bf129a60d0c0b1802b14ae37a480e8a110196175c0b88d050abe10c421f80631e2a085469d8da882e3163429083d50b0216fc22d40cb8b1a14842ac8d5707aa3c542c2858101960a84a184163804a44c4519415d81b23964581815d045e08d419582c525be05c42c682190d9208c40158e2707fa10141ea85850b0202ec5b381631426022440e85d71ae60f8c5088cd5170e0b3c543892f129a232c31894428463132c12a42198d7e28f424c8e27005505c60ae832b067a0cc496f82c501b239640b98235045e2c0c0b886bf147a29dc24c83db093e08c401580391c4e165c2cd805b0c82284402b82190c4e059c098812d0ac108664fe8a1100321f5c3f0878f0f160aac50682230cee06260a389a30a2a258c505417182ba0cac19e92df01b239640b982351606086401c817107aa06242a5861b14ae189c2b082f1025a016c0b3418986564b7c0b883d502ba08d410c8039067a0b1406c8e5902e608bc581828b0ac215642cb859b0892016c906847302ce009c31382730fae01c40c486fe85170cac96f817107aa057411a821900720cf416280d91cb205cc1178b0309960cbc01585970b3604c4224805b02ce189c13987d700e256fc0c4c78b064d05c60ae8235043200e435d86c906560cf419892df058a036472c8173045e2c0c74d83e107fa10040158189142233540b885d70aa204c402b828b00b61fdc0b387e10c4d0a2e1d1801b0a22058c3ed92a1142505c61458171161d0a2e02d828b0fee15743f0812d068f189c0b3428b8aaa04e414587db14260b3c3a7894c83130cac96f815d0d763a6c11783e1080200ac1fe83e3046a086401c86c9067a0b1406c8e5902e62c0c053854b18d2186c2e88a130c4e0bc402d801902ce04b42ae878f0f1606249c98a0d13062f544ad88f917a2191c93c87732aad0bc62cd8d0c84330864364832b25be057411780d91cb22c0c17883d509de15843ed85d71ae6284c508805725410bc60ae86bb06564b7c16280d91cb205cc74d83e107fa1004178879f19aa0d1c3f087d6868f284c364862709ea0b3c3af875d129a1e4c440859b18090bc650880a70a96189ca36421982ba1aec195833d25be0b1406c8e5902e627f411a822f1606018c17880a70a9631a430d86e714ae1bb415585d10c4e284c118808904320f8427a83fd0a11086620c842f07aa10f400c855928ce2f543c7895b04322f446eb834685e3057435d86c906564b7c16280d91cb205cc5818a110702387c7208d050fb610f4509812505e22ae46d443819422018c36489fd1c9202241d584ef07021f6c4ee89fa87570f842aa87f70fc21d7c31384f48703106427787db1426375c6e782ce868f267c4f989f1130e0f3c56d432f8ab238a4265824c8657036429c4173846a08bc5518755263a00e427590252b160cf48e8415d81b239640ae817321064b7a0b9ccbf299a0d1a0aec0d91cb205740b981cb997e01441a3417382e6057406c8e5916060b1496f86c707ae15642cd920d1e2a2c4a0b9c0d92262072c3608a570c0105760b9815d0397132c25e86c282bb03640b9913102b905ce06c8e59160615742b0859719664fea0aec0d91cb22c0c01594d325f62a2470f86010ac103660b983390a5e05cc19d92530a460ce465f8ca5004e13b40ae873d097e23cc7aa8bdd0e6203620b9c383065e11fc0b99253046e3acc29082fd0656070c8b9922125a63cdc25d8701156611c450980a71cd21cdc3e5936312b622049298521180a383c4f381cd03950cae0b98eb314e61b241a492530a4208dc005847f065e0e0c1c0832b15661cbc4798bdd01b3339c0928cb501b10cae5088057282a284a17ec237169e24aa0b9c32f1a3232fc19b817307561cf436383db093e4db4559862c82e7346465f833706562c0c23f832f13fa) (ReplayFast.packedGroup 6 0x16c407584a91709036602880a70122002411d85d7011229cc52b80350efa3c6437380690256032c24b8707159a142c1a286b9016a30746a286051416043c36489fd007602f65048631017a23e4413927915a60acc15e95a512fe238481540bd91be16c46ff86311046380447a83c709522b4c0ce95a5092225fa05ac497070628344fe8a131cd23d543e2812712b202d406c819313060acc0888e8b022902d6948844a806b295c004823b02561b9c53980a70ef602d435c8343051a384c09680f5006a13cc27880bc81eb1ae435b92df00a2125c39b8c8901e904b6028849713fa02d452b8009047604ac53986b90686384c50983830d6e4b7c1e182b10bae022437686e7012227b4734812d1a6a1c6c0b8412d892e045205ad2df07860ac40048051092e02d409681150fae351419b925f156504b605a92df011229cc0288009047601a452b812b0196024424b868107b61b1c11a83370a96049a05ad2df011229cc0288009047601a452b812b01962f1c9da80b481970c949e68342816b029c02886e7092e0ac40a3400981121b9c02880cb25be002405a803702b9002606592df07860ac402884970fba1b9c53980a70d6e1ae40b18c890012051c07ac77b087e293420b83e08013014424b80910fba032c96f83c302c61ae435b8701056227f450987af011229cc52b86ed0dce04545f6872d12b600e45e880f50686055c09c800902e21064096417187c2105c84c90f32075058e158877b006a13cc278872b017a0452065c7dd14e6032c35c8cc2819702245398a570efa3c643ee809100a2125c05a80371eaa049c0068340816b1ebc52b86e714e6022402880cb046a00e407a815d25be534c1a08055016905763ee8091014e125c0938f190efa0ac40a3843f01b1051e4fe8a131dd2277c5048a0b0a1e0e443188fbc824f0f0c50989fd024e37fc08a412781b210644f7839117a5045673489ed14262f544ad888117a2282c4f790610ade3c9455540cb80a2125c4fe87dd14261ebc52b8a730112024405384bf19121b1c24583df07b61df4065834301ca51c44f68e690b722304071c95917a9032e15884970672032c01981571aa604e400481f301b3426c33b40cb85622e6434080bd03e605d40048138817b16042c48595183502260288497001608dc0448a7314ae36ac759812b01ea08ec3ee873d07a50226028849724a614cc11b82cb0122029c0e1892b22e6488479b87b51ad612e438087dd1426268c17182b3072216445cd8c91191e50246b88d9c80a303640ae87010112142c29189fd160636ac666812901ca01443988a5714263e0c8b98bed09163da44ac405181b2022458185230196014450880570112148c4fe80d9160633346d580e506921704285815d0e02038c3ec8a130f8225645a988c10e7e02f42dc40e381b202245818dab22de01445088523199a0bf4094834902ba1c0408a86c91bd2407426487e70e52049c2b182f3051204145bf80e30f49049e5088b030ef6165c2cd85490f1e0fc417c87a50332253447c885d055e2b4c504411581b202245818dab06d6014450880570a4627f46668129000e00d407282fd0a4a1dec28591730a9e122c2dc88df17a204542cb859b0a921e3c3c5844307e20be48ff867d05ae27ba08ac0d901122c0c66680e50a4627f4285805100ae45cc24585b911be322c6d58129000e00d46b582fd0a9e00cc0ae87010ac60bbc1798799051219d40f68b7f18a5032e6668dab0252086a044d4d30112036465f833d01961b141eb811522623b9a08ac089197e0cf406586c507ae1264245925302e60b1407286e513fa01440ae87010bae18043988a131cd216d444f87c0819703640448cbf067a032c8988a5709961b24028815d0e0228442eb80570c0232c420740cb997e0b1404480cb0ac2156409387d281971b240448cbf058a494c20083fd080a0f549c180cb14ae37a4015825b022a15740a382c500a2057450887010fce1ca407182ce828f32fc162920d142201440ae870101b21e4c82686af0e561cb401c8aa300ae051a08accbf058a2844044925300a2057438080d90b36015c08a81471546400ca474147942204240af82cf0fb2371208ac01914221e3c3c5822313464e4c6e8814721de0b3c549898f12f62532065c15d0d6e022419e82c500a21c0406c900b02c603d42cd857d02e10226929815d01b2534c65f82c501121ae435b834304c22d3c53980cb0802101401586ff039204cc560871d0e9a1d443a5855d03de1e542358e7a819715842ac81330fa5022606c94d3197e494c04481150396157c2b08189019631a20e5c401046200aa0c4c59702e627f4508805100ae32fc0ae87010aa2180424c8d05083213c4224872914261f044ad8bd1025b375c4f74115a4a603640ae94d302e627f40448cbf058a0ac41e180510e02018c906859b025a284402b8189039608bc35e802b094e1004682855914ee10642eb81150e321ca45068d3b134a3e7c4d3411588321c04509851514221f044ad895919622a045e888271182092c7d285750b6618d4051811514c1072e1a186c515a20f5c2ac417382e6298a0c4c05113dd04b66348d0d01971ecc6b9822f0685022606c815d29a6494c02880cb026604d4044812d068611143dd805b046a1af40c483e307fa10145088701039603e438c8a0913de))))) (q (q (q (ReplayFast.packedGroup 6 0x282c04a8a1307163ba4a1d895b1916314c34f9241183d0226026808f014e25c400489b91fbe013c827820d1416003c4ef87dd141227f450986310a1e3ba4529946112b501360478971001226e44c580d7009a4a344d1834b0112011c3ee80d90d92099406f859501c6282c6a787111411037e0048089011e1f7404a814d141502260268009286d013606b89df011e029c506898b053a25c400489b9061e022437c89cd003603ac509838b009a16545f08f751412088415d841b17f627f428780f511f234e444088270d9e41848c4861f0c66073404b8e0701be03847b9806302d205642a283bf0b0e250c2ec88950ce612fc748888b054503d644b895b02360efc5bd88eb1131013600489b901d6284c04780a712e2022437c830f01ae262c50689ef19ae03d412c89cd19da0e2c16889df053a2824110811113fa049446188c9119a2c4444482c1152a248c6bf8a53239e1b3c01888150e022914435883d1a4a089c8088bb10eea18cc44e8115009904964fe829d0f3e319c2a185d70242018c0928a531c761c043028d2d236a1ec49c582f6824b256c4ae88f912461b3c2f4811589f63e3a088d0ff0c12256c1cb88f91a722f4436783ed0a86204c7a091a281eb27bc00489b90716277c8ea822122b24b9c2eb89fd27ca29e487f40eb811e0224004883e8113023c4b88a0b01121f7465180948113035c4b8808f01d6022400789fd1416262c0538a0d001226e4509870314a6145c4ad81f717c103ae04780a7141a282c4b893710fba3caa06bc08f12e2035c0aa82170df22f1206bc9710b36262c04780a7141a00244dc89a301d6282c06b8a130fba02542b2852104ca0ef405a8aeb1411035e06b8f6a81d700244b8859b04ca038e4c5808f014e283400489b901c628243428c111e69038e4d1800913720d2c946829d1dc1023e4b88a1100ba277c04780e301d6225450587ff131601744ef859b001226e49218a0d0d16350c79a408f92e2284402e89df0b3600244dc831124820e8c4f38c0f14122834505927f0d96253447c927907c603d40458271011d03d602e89df21e627349208a090d96279c5058009137249fc4a688f924f20fa4318915316ee251c444804713fa268ca63819f1d2209947af40eb9422198400480e310fe194a071c97100ba277c2cd800913722d4c02589a3061e2b2410b879900362824351927f141902564b8866100121f74071887f11a2240c32993ad193e43cc04a90a718a5038e3ee89ef11ee2c7c5c780e3275a327c87989df0442282493c8e7518cd038e3ee80a70cc2011c00489b913161c449b88a09125a268a06cc0091785032e0538a1100ba277c2b280b50195035e3818ca8819700244dc8a130196055479a40cb801226e415d85210b1a0e645a18b530cbe175c0538a1100120fe205ac9ef015f011c00485210b1a02bc05a804f0196197c22d80d700a256fc09a85570c02082425e8e3325d9035e2c6869f01ae0fea065c04f2482085205ac0090a42163405a812501ae4944713855f0cba063c2828aa529f102d62c68521015e1abc6088b4d042a014418984292ae902be0048bdd0fc21c640578b6d0ca21f5c290858d1cc60a1413f93fb1a52572a048c9a3009621fa047c57302f902267a88b8280d3015c02fccc713dd01462c685210e8a157c20883d516cd00d611a91131c2e3aa2004c0091422017402889de8013014401a80d91426023c0448f19001202d407180eb0f7601a45ea895b29a6017c88980ca80bf125c05380911102284c18d819313fa017c917850f0a8e27da075c03501123c6400494d3268e1264660877c81c702d4028803501b2284c04780090122029c11d87b700d20d2407187c10e021bf2071c497063625844038a0d13fa0e441dc829d12fe159c02f40d98fba02f65e38e1305421f6205ac605016a02f450940b5811200d478c80090122029c0288a0d134602d43dd87b700d2262ca3f8a0b2226534c065c1e9087e0d543c5903a816b014424b89fd072202444d182b30c1e18340538a0d13be0d249a384a7016a1f0c4ad896110ea201c77e845e816b0dcc04480351e3202d2047c089006a3c64004809100a2125c4fe85d70f7608ec1a48373268e1f742538a130722023c3e180b58e021df419892fa811f0e444ad896110ea220440389df134634fc61285dd0566431c15683ba806b002404880a700a2125c06580350bae1eec11d83490fba284c1c88bd5141a2584403808f07720a744c5408f94262f544b0880712b6220443a83911346301470782b3195a07cc18881cd03320ee43499274806b032c0288091006a01a411d87dd1426125c4f689fd0636017c4d140358012014424b8035011e1f745058ec101f1023e05a80cb00a2125c4f689fd0636284c02fc2b317aa023c73c8c9312b625640c38875118216cc2d88043028a0f443fa883b00be1ab407840b58122268a01ac0cb00a2125c004809113460acc05a87dd0f6e0d2401a40cb80a2125c3028e69017b35143ee8c96806b0acc05a87dd006902d633089fd1426045474580e2806b27b43888a09131618c4617400980a2002411d80690dce029c048808914e6295c2eb812b0196125c01a8707159a1df42858f19068a1ae405a8c1d1566133c6a28605141a043c36489fd141603641e18a09017a18c415f88271042380446f82690b66) (q (ReplayFast.packedGroup 6 0x282402d8a1300a227bc00489b907160134007898b016e1ce414e808914a6473c5bd87c51afe50ec3808a45103639a404a889712423dac08d83cd134630ec6a084fb139a1a4449886791a42486ca73409580a2024600489ef009a02dc4504089801201444f7804d016e0222034c05b142600244dc838b001e262c31e806901222834774943b053a25744b08923100e31ac3a383b9023646a42588351279102460348a0b00b6284c02889ef009e00244dc80a71422017402b89df011f38ec561895b11a62732034c05b001e00244dc8069141a09f479a4069a3aa1a1402d800f0e7203743f34051801e014470a80691eee277c02e8259142101a6007898b009a014470a89cd0022016c5098009137201a47748a5312b621743f94051801226e402d8a1307160134007898b1412014450584e700d22834774829d14a6256c4ae89611916248c4038ba718d61d1c1df811b187613440b5881a80d3029c06585910189014650480091372016c509838b001e262c028928d13460d2c0d2936f053a2834053868b14222d343794051801226e402d8a13001e013405b827d090e283457281cd00a61634290805106aa55d2029c98b141200244dc838b139a19844ef822117f6014a02dc00f131600244dc805b011e2d2c3f087dd141a28441a8809100d22822048c05b011e2d343428e15015d023e02d804d001e262c05b800913de023c74a8931141a27340088091039a31f442c8a5b12750246047804d13de028495c89ef009a013c05b80090ae22364443893a811f27bc02d800f13160134505808f124a341c4e6408f941600244dc804f001e262c504863124cd016e02680b713be017450887dd0f2a1e5c02d85a10d2201c202dc00f13be017450880a70fba1e5c3ca804d016e164410889df00ba245c508404f809e282c3b9804d001e262c00489b900b6283414e808f14260e2c7748a5312b625744b08c8b1246201c335866d18d61d1c1dc83bf03aa134425883a102d62912047c04f1416003c4c5805b141a00244dc804713fa145428789ef13be2d2c3ee90011421016e0538a1100ba277c02d804713fa1f8428a8b4b13dd016e0538a1100ba277c0278a0b001e262c0268ac3139a032c68389ee809f003c00489b9009e09f474a8f34809f003c4c58a0d001226e402786851412016c508835100d30994684405b8d0a1a440078a0d0a16013405b800913721df402d878b0fba3cd49c58ae5039a0d544f78cd70a2a27f42f784a32935016e50489cd001e262c330804d001226e40a68a131e6a0e2c05692e713be0884029c15113f9013e007850b009a02dc00489b9009e073433c867d0e021ca45098f3514a64f844ad843f1819013e506850b009a003c4c580b7001226e41c28d671102225c75389a30efa3484572400f809a016c05b81f1011e01a45098053009e277c02e8a111b3a003c00489b9057615e43498019014e0e2c18b939b039a4184648887f0e022e3c52e93e10b4d003e4ef805d1422029c506800913722824505800f1dd218c44fe8a530a1e256c4ae88f91a72322c413892317162e841618184809f013c2c68c0e80d3011c4fe8053011e016c0268091009e066c034409180a6016c2b28a1100ba277c2c683dd214602d2034c7bd141202dc02787dd08c6277c5eb89cd141618c40348a6518462a7c55440698f7a118c4e6804f13be1f7400489b90d921ed42eb8ad480a7023c02d804d016e002418680531422013c4ef85a7155221e459480690f7a011c4fe84630a1e0a4a034c04d016e0c34004805b00a6284402785a710e2029c50689a31dba284a029c05b001201744ef858d00d21a946a18053142501a600489b9061a268c025889510fe023c504804d141a1b2c61e80692489023e02d804d001226e4106869f142201741a889df0a42163458e8265251a268c025887f112a2d0c61e8a13008e345c4a6887505b601a605c8c4e80b7013405b80091372016c03480a70d4a284402e805713be02443ca83dd011e1f8400c93f91426268c71d804b12b1024603480a71422016c4f7800913720c340488c36811f282403480a7142201744ef8057001226e41a886a513de016c505879507ba1f844e68a1308460e2ca0a8e3b252a2f4c36a86d712b625642f38bd11116045c2578c2a80d3016c4f7804d016e0024132893b1102256c034943b142501a602680b7001227bc49d888510da016c02389fd00d22844038c0091372011c4fe804d0576099450589ef0fba1c4450486311619016e038805a811322844ad405b93de284c00489b907161a4c02680b70112229c1d4893b00b622044ad90ff14a638ec4fe87011b5e181433c843303c654949ba81670b9e04c40bb4089862e27bc5098693009a02dc00489b916c224ec440895b14a600243808daf03f23912026c009137225c4047804d21e602244f780950d260c7c3ee8a130716035c4ad90ff14a638ec4fe87011b5e18141f981f91ed9035e0478971009a43cc04a89e701ae0884504808913de0c7c3ee8a13001226e41c58cd713be1a4c69c888117a2319c2a183170bae048406c83f30efa037c9c58ea101c3073470740df801203ca06cca13001226e41c5869313fa39a45e98f41083219f40e68c77245e414c43b40d7811e25c40268095001243cc4f387c8812b02240478971009a43cc05380091372) (ReplayFast.packedGroup 6 0x13a057c71900f6030c02380af01ce00a425c8ce8815f1c6406186be810f002401a80c301121c6421a84e909c61ac4361876b049e312a03dc7191cc61f6c03d80871566030c38c86bf151202ba043c07b0e32398c3ed80c3017202241d39285093a354c9c88f2d1e32243411686bf0552021c799876a815f1384625407b80121c6473187d5006a030c05c80890ec61ac403d800b24421b0435f9123010f398c3ed8047074e4a1424e8d5304de2b84252859317d6009c1bf8c65009d01ee00486b11cc61f6c1c180471e32553c2c08d53012e164c2c5817500722fac2fd84f5093e4c9ca8283a7009a01ec51182c7132901ee24f849516ae0d24057403581861c6402380d92442444c03d8a9d274200d46fc90f480f7037400480c301b2444c38c922101f202e40238e0317fa1a34721828108662acc6b580e725be01a43ed8b4508e212e403d8fab02b2081c10288c7010e168c03e8dbe81bb030c38c80d92442444c07c81010d1e3eec0f490f481b3030c07c87190d82011c06c8f1f0506064401480e71bf22ffa000c9b90002268a06cc009018603e405c808917fa43d486183db09d2110c50780d90f0224dc5a98b8f01ba28244dc898b1296268a06ec047271649445f58b65293226cc4d88cc519e9036602389fd1386286c4eb89950f1224dc58f8b8f03fe24b459b89ac8187030c36480b90ab60132065ca0b155e2822061c6e31bd21b2405c80890e32011c02680c3153a02043ad80d7006a032a06bc0b91421030e0268de90dc61b2405c8089008e030c50880cb8f0a24dc47b8b530f460b3c5f58a09011a282c31889790c9103163d182cf118e2faa061c04d0e32011c4fe8c31018619dc20c80c515661f6c3028b931baa27ba062c719008e30c40618e17158a19dc20c804d1bd21b2405c89fd15764b7c0068a11195e2fac4f78b032a0e018404b889281871c64347875b0faa3c1c3eb816509d62b145434035806a2fdc01c40bf9cc61f446e440b98dc2316c3ef8bc901720df438c813728de0de205cc6e10fbe1c643db9159049a4042028c051225502d65258712815318cc31a847c812b218c3f78f43220d024621185068113024405480b706fa022411a87190dbe488402686bf008e27f439c8095074a00e424f94d316062fac3c2893714220b544ef40958012024405480890e321b7c91086bf0a3e025405a8c4d0cba1a6434d801b04722de4176916f06da0bcc25e90310d2e167a05ac7190dbe1afc0238d6b09d64e62054c0090e321b7c0489221151202540548cf91606169410c94d281531c6436f86bf01220df404492210a3e08d402385fb01521f6c1d2832d066e00e40ba877d093e125402a80af827214f2054c09106fa011c5f587bd012a332402687190dbe1afc24589fd0c0a16c4053cbf911bd024638c86df0d7e022402380910d3219646ad8c4c81231c6436f86bf01124aa40a1869b0e321b7c35f80950122024c0264095809a1c6436f86bf0916022402388610fbe025404780a7006e00cc1428d6b0dee1f6c30280a90b1e0cba054c04713fa2fac3c0893716a623044dc85b10a1e2d944f440a78e321b7c04486bf011e011c73187db014e35aca4040a78e321f6c36f80890d7e1274047ca9d244208d401c8f191cc6023a04ac6df0e3221843ef86bf0112011c04a87db166a029c1d2922106760cb419b803902ea3c64928849f09d212542c485fb0a7a37b409c40a78e3202543ed8b350dbe1afc04491230cb2197477c8699083a51a204ac6df0e32218402686bf0112011c7318623046a08cc1418d6b259e334c954876b0d36024e3c089cb1269024610f868303f1023e24f84e92ba61622044c6df290d01eea07876a80e3011c4fe89e917d63f62034d2df01250176360851f0d7d016e03d806080af0024a6540538a7e1504037902a80a34f44263864f247a4e148b79300809f4ad43c2804d8012283a00bd38b1b4610c45828ae0801f0bac3154009801226e402680b7001e262c0288a0d002e27bc49d8881112e490c508804f0fba0534038404f809e016c0288a0d001226e4007898b009a02dc00b89ef1276220444b92431422256c442886d014209945098e3b14a650ec734870125ce34943c7878d138236bc66b8c46802f013c007804d016e0c4c00489b904ca003c4c58051141a0a7402680531426011c4fe80171416194c744887f110622041a48351163e2d8c44b8a110fe60efc3ee80bf015a1ee44ef85d720f5005e02680b7001e005c0548053142600244ef805d107e2842029c00913720aec132800f13160144506804d00d2015c04481cd011e294c4ae8adf139a10b4029408f801226e415d8a0d0e022e6c68080528113003c0268051141a00244dc82bb00d2099405b8b9b15c901a6505940913a5015e0048051009a02dc0078017137235a457281cd0a4216341aa93e080a30134007898b016e00244dc80a7142201741a889df00a2015c509838b00d2282c06583e728120aec4778af51412324414b83bb12921c340b586d5176d01a6007804f009a02dc18980a70186284202bd36b054e032a028c0a71422013405b800913de015c048895b00a2011c4fe851519f5016e027800f009a02dc1894051801254044dc404f801e00244dc804f00b6284c02889ef00d228340538a111e6a017402b80c313be023c505406980d2))) (q (q (ReplayFast.packedGroup 6 0x4cc3dd427f87fa13da13ec687087240ea139c1590d8909c607e826f1c96064a137c15d0d7d09861cf870f03ba21ca12dc159265909660aa823084ab08d4535424f9b5a093431b87f4849b36b4336866b03ba10820d9c1b303c60a22120c70b19f905963958164847308e435f423b8d7e2a2411cc159005508ce5888cf71afe29120b2c1650d7d08c60ac819c845703f40e141378326066a041c1370d063bcc0418bee80b74f44202938b0a42163c9e8917f098e077ca5a812b0372016a110c2f705f606fc06c421f880a195a10dc6891be908660c98060842f064c0e1421582aa1df20b1c16902c600e2108c51b102508361b782c5243d082e1908329074203b4522420980ce40aa0f4c32521e9002e19281e90d821b1c00586ed09d6072a103d33f022e162c929934708ca1bbc32042059e3218945598daa83ff4a9401c41f9926a18dc5e68ad914cd02960528a9683431e0449b8b1f09a641e40d0882483ef1d0c258874683e705940ce40a98ee602a20f7c5210e6907b63ba8a18802f162c00b402980522e5202ed22100b905163548144806f1ccc01b41e7804a4a8a0efc5a90c01042e2d4810a800f16a400341098b520422086c5a9021907462d48532839716a425241c98b52189a0e1c5d313f906762e689fc8337173c4fe4193a99a27f20c8d54513f9063e2de89fc831317b44fe41878be227f20c2c5f513f905f62e189fc81fb03f44fe4103820627f20b9c5ef13f905c62f989fc82d318744fe4165894227f20b1c61913f9057625189fc82b3126c4fe4157a6ea27f20aac52913f9054e29189fc81531dd4054402f8bb600ba0a8cad905fd05363ba8a02818b229406241498bb619fa00bc357002d01ee563807a8173054c05c405b9e32016a0a3c69b06ed05165ad8620806f00dc0ef41439606079a09ac029208904c62b28240825b162c52a41278e421402092c5210ec1045e2fb8af6822b0b2c11541118dd611e2083c2c9160503ce01a8a1281d70f5422e40e78baa27f202dd5d300b500260048e0c81c7002442040df801223f206ec00929c9036e004933881b3002418c40d780121fa2062c009144d030e00487e48173002451640b580121faa059c0090b4902be00489aa81130024359407b80122882038c0090d55013e00486b4809300243584047836254ea01ac009011202e401a804f00e2283c3de8cc9008e2fac4fe8a1113be28244f78a0b0f0218c45ab88c5147e24dc49e893506a20d941b183ef07ee23044838bcd101e2ba441b88b3091e16c42db8149009101c601a804f0172022402389fd0f7a1ce4038800b0786013405789ef0a2a28442f085df1412282c3188781147e24dc49e8935056223dc5a98b63120e2f3443280b313163d641738813123201ec15c88c7134502ce38c80890172030c01a804f00e2013439c83c32a661afc24580af008e0f6c5088a0913fa282c3c08935179a24dc4608b5313de14543188a3f0562177c2f0849f001602d405980d70b723ce446380c513461b5c15b8a6081af27bc52d860512762acc3ed40b5941627bc31889cd08462862059c6a7020d02be5088a091416011c4fe87bd0c621e045ab893706ca0d8c5a987a305ce1b5448c88130bca02ca038c009141e01c402389fd011202e401a804f1416030c38c87390f0a24dc49e8935120e2f3405789ef10ca268c508804713fa14545a987bd0bc2177c5048001123a18c448092211026203c01d87f512260202057c071017244d2038c089017200d40278a0b01861c6439c938b00e20134057808b0ae6193c91e834903321e0449b88f7291a175c2b08a0907c62bfa057c04713fa02240278035141601344f78515141225c43188781147e24f449a890714b62f34574809f01420afc51a82bd084a029e8098a49071a0c22038c009141e011c4fe8a0b0f7a1e0449b893d126a23dc5a98b63120e2f3403889ef0a2a219450885e10bbe28244c586311eb228fc17388131232020403d82c3007648844dc4081884a02d4402407b8fea44640e8802d0e2501c6508800927162d5c1a480711cfa4884a2d884080e34e2c90f890d0d81013e06b804f0e32030c05792211e32020402680b900e20364a99843a80e3011c5f582c5153a2acc01c87db216e1814072807b014e01c206cc0af0e32030c91085aa81af02bc38c80c324421104027c719015e0204026804f03e200d405c80890e7228445968a0b008e27f45a982cf171e1ef406b87a70bc2177c50489a30dae452415982e71026246405940d796a623dc02389fd0f7a0d241b08fa506ca0d8c8df86d505ce204c48c80b305620af42f280bf2a5a1f6c325910715660fbc4cd8c73133902ce3c1893514b624f448388d705ea146c0ed8dad1616137438940af8e72022401a804f009a07c402389fd14121e1449b893512822d4c52d88071416035ca5d86d7137209941738351057621bc1dc82f5053d01ee02389fd1cc602fc11a90b706921b0c07287a7091636cc2da404f81861c64027906300f5021e0048a2d1386286c74b899480f71c6405c8035009e01ec00494e5141e1e0c05989b880f7013c06192d2809f002401a80b901121c640238e630fb601ec0438ab3007205840ab94e5015e1ac4234846d2a9e142c2908f2d17d6243402780db00c60364004890e81b333fc64389b2809f00245f583191c9a) (ReplayFast.packedGroup 6 0x2ce3c28935162202b6154807f80361efc5ea403382e631a406b86e10f7604a49a34009801a00240198a13009a01fc0a94033942601340048f83015a2c0a004ca13009a0034019800900ff41649468a091372268c65d834b0f0624dc49a894111162c444038323235a0eec07785af229a226c7404009809a003403f803302e6002430294de8067284c0268c6901ae1b84019807f0aca0034059858f01aa2e3438092210c36153206ac58f0c0a18343078c8d1412268c5058783056618c41308937126a329c411881f033e146a059d059001a1e1449a8a5b162224dc63480d70e7200cc306860f12e201c64d18d3f01320acc1c8852b245e01c499a403380fe00340b9800902d2058c0b98c69046a035c14686e102b24d22004c033033606742c78f151eca002203fca13009a02cc03f8785126a2c44069ccbb055102ce0b9807f021600345e486e10f7603a41bc8d5504a6097405585610ab202cc06980d514e21d4c111943680ff01fc509804d02e62cac00d87010c3501fe085800d0dc21eec9a38373009a04a40e48a130f0a24d458881290552006c1c187011cb204e496f807f0aba15840598f6509824fec1f58235066a111c03084f503fd01fe72c807f026504e624c86be826702cc2398f15241a3f5c2ac81671eca13049fd83eb046a111c392412982b2070c086c27102064ca2085ca1301ae042c0b98d730bf2320c129804d1656006c38092fa8217042c06b8c830f6a295c09981290ac23d942e8804d142632ec5b9410b81ae31a2074c133025203962b08f65038502b65958f0081573d9436240858e0224e2019c1531efe0672006c00d06de099400690110bee021489589ef001a0d2402690110bee0a4c01993cb06de1d0425385150f12250440383b9126a2f3452d8937111628244dc8a0d05360aec09f8a3f064603a405440958f1224d45e68be913b227ec20f86071ba90216006901106de0134042811702150216006836f00664f2c0268349202217dc1498265094e2834021c7891282201c49a8a5b126e222c47b83b907760a5414d89cd12e228244dc80c902da46ac15d880f01320c840c18094806702b406b8739001a0dbc1a4804d0066284c65d8785126e24d44a0888b1622296c4038bd516f603244dc860f21c63a8c15d8d89266a010c038ce8b149100ce05680d7001a40441b785f7069201340a98159033a070c0af80e5051a0894aa04017802e25f2014c2250415005e4e28c5113f50036006801706ae01c400b808b028a00341ab82fb0332166402687bb0ac61b241f180b11411005e05580ad0f5e29645ad85f71ae600340268085006600a400b810a810b02ac6b9800d009a0214084810b002e4942085caf314b63022084c2c5002615f46244085815602b43d78a5928b60f0c5ad800d009a035c0dd81cf010a0832071c1cb0d8d02ae998808d001a02ac2b083fd27c102c6583864c81571dec1508b02803744b44f7400f8a2a0aa4304838323ba16ca006c04d001a35cc5ad801b2796003c045828b009e1e2449a8a5b01560b140648653039a36f2055c00d00e313143be40198eee16da007c00f001a01345ad801b27961e2449a8a5b0bf205dc00c8d730dde02b42628173021a00a4158938b021601c4064861f039a025c31792fb276a2244128821d0ca501c605980b10abe18bc51e400f809a00345ad801b27961e2449a8a5b003235cc3778a590aa6516c09c817524a2003c0f782e5087e01c41098652803700346b980ad16b613142fb85f902e6013406b80e301160a2c00d8109031a4f442c78411035e02ac53a418d99761e2449a8b110552284a084c2c51bca08bc09a8c7b1eaa04240e5828c81c7003407185f902ee02b406b8b5b1ae605cc026810d00520ac49c581af02160ea450989b91cd61e24302893502ce296c04b861e81c700340c68d730dde2964a2d83c30aa602b406b8b5b009a0214071820d8f0a24d45888a5b1976284c4b889b90192282c5bd82bb0a59063605680d70e7205cc2eb818d009906ee0b981c91ae617e405680d7035e05dc5ad808501620ea40858166835f4ca472492fb093e542a0c6ca13139a27bc4b885150f1218245738935179a47b426c4175809a00343c4893514b6302409cc4c517e100a617d81b5005104365ad85f71ae6045401940e3803207bc21f938b28b606d406d868f035d00a601482fa80670b141d680298376038a006c2ab001a37643dd86e1015a01348958789126e24f447b89070052037c581933f0c2a2e740c6818b009e35644e68a091746282a014cdd90f761b2402682ab07c6032c6ec87bb225e0f547b2802908a100363a09331011a1eec6ec82a7001a0a8c00483d524a208349c8803302ea043409c42ab8f7602b437080d6855343fc4f742a381660a8a153c7bb266244bc0468008854700242ae83d9225d0a8617d82f703620362080c0f90e52040210ec07128ce087214bccbf2aea0bea106cfe91cca306a006c36f058a2ee400993310dde1bb438f8175011a036409c83ad03622c0c0068a330ac249441fe80b2810b1b8452c80ad0f6635cc162937b01b602140714029a256022c9e582c5041a193c01491ff009e0ba40e242938dce0514305836f202227fc213844e851b4ca498f428b86ea3112144c6310e0a2c02142c65d03322f6a141c38d09110a060158d730aba)) (q (ReplayFast.packedGroup 6 0x1ce06480e91c1d00ce58f88f7089a410c616803d0ee61dd444d8853006501a63c18941100e24d45e68a5b126e2c7c47b83910e161c244ef8cd713de184c0398233103601a2096c2b506963f5461c41178a1e1774a7b41159622296c47590652669042e34781ea820f281c4fa40ed938a083c78e823f135d028e15985bb1d1618e43fa80a30c7502ee68d89f2816310e43404089877e48141dd40219036041c01080ba80e7090442586110e16206c3df87811282201c49e8923126e2c7c47b9077187601cc40d88b9187602241fb81a10162191c31a80ec818f07dc0634107948a206c4088c3b07ee49e2080c4b5096e319a07ac159099903b62e28d41053606a2039c781126e23dc5c781a7126a2c4458f850d0e161c2429d8d7f0482207c40d84b300e601ac2b440bb917202ea074c2c506de2fc44848f19046e330a070d38b073a3cc2069c63107e9031e7d78746817730ec04440ab8a1e39da044c4fd22661d22034c50d20ee0c5461d803d113630b2021ca57047100ce18188d7038e3e2c0f8804e801b055c09b4003809a00344d18003008600cc2058ee5033201a2038c7290d8203e40808fbb0d1207a202cc4e927bd00ce0198035008600344d18741251a26e44e68a0d06961e0c7a38937127a24d44a08b8f1116241c52d880705b2002c02c8a0b1d16099406490c723d600f4382814d049901660018033006a28340068043251a268c31e866113720d2c132831d0191010e019800300864cec00e86e71956102c77281990f0624f45b18045941a262ca04904a808700cc00689a3000627343c18937127a2e3c483804314161b9c0228b03267e041c9a592210f76066438083490efd011699d89a300b2011404480c680b31b9c3dd8349268e10342b080630509011637387411ae617dc11781e72a7a3cdc20281ca8087268c3c18937171e1b9c02194d3080a2f943948ce5248d010e581934b022a06643dd8349195900ce01980450006010c0068059138a52fc34d8787126e2e3c2ff8c3880b30034001928d13720d2c0fa87830d3624dc5c785ff05b100ce019804500861ce402c800d1426282c3c18937126a25044008b8f1622296c4038fe111d6470c018886f00e20acc1c88b3f01ea431c14f406da3da27ba019c15300650166001804307ca0664022805900d34d644dc405980061a0c378821f07ca337400e800d268e4b7c3dd8d73022a086c12b82511e6229b463d8d751eaa1c8a022c00d1345010e00180d71825002e076838880130e1c7e04003809a000c504400583021fb400287f1053a244448f874303ee1b72001c009001a4a34005800313461d043c18937126a2e3c4458a5b1372282c13280c9069630e417a863106424c5c0ed8f430a36219a013ca0b04ca27bc4328e8b19c1002e504800d0012000c552800b0a161df4013805929f21d0428a8773006a268c4dc89ef04ca28341a58af10f0601a44e68937008623dc069400b801a00240018aa5251a19844d1800b0a42009c01d8783126e24d44a08a5b100e0112034cf53197a2072022cb8f1372032448088d7069624b4871863301ed002e006800900064a3433089a300161d02013c77d0e521d040ca941d25f61b1c01384e90395002e3c28941100e24d452d8937137227bc281861f019224041a58eed0c66028c87180f68013013450480030012142c581933f0f0a24d452d8bcd001601a42b88045141501a600680091606000c99f8785126a296c005933b134628343c2893514b624f4483893702f2282c85586310a6e1462005c00d0e5239645628383156613a407086808013013400180090aca002c08b858b18e64d1c5598c69040e494c3e6857d0b0210c4034400b94120024001800b0b1e15946349253182e15346b985f90f6608bc0ad80ab156610ec0a1400b80064cec006800b134627343c18937126a296c49e89070e8228345c788f7034e25c450582b30a6e18c41448e8b01a6235c036838f013a3102036c51d0c62207c4ea851b00da445a005c00900064cec3be872925be2a7421f8a5d276a013c0f28e630176163c46d4009809a0024001810b0f0a24dc3a08a0913de002c50586311a3a140a005c785126a2f343a089ef0a2a15b420c8c3101d21ca487a8c350015042e006800900061e1449b89a30e8228244f7810b141618c4159850282171814074d4d31b6209fc24f8ab28013002402640d38d9a3152004c00d00061e0c49a8bcd14b624dc00489a30e8228244f789cd0a2a39b46ea8c791d3e240420c841f1416028c3f882830cb500260018783126a1d0450489ef139a14540048a0b08463544022c63102a100260018605176a000c00686050f0624d452d8e0f039a36c4a6990f5087a2aca001ca13000601347c190588007013400680090006034c02294df0c0a33449468a091372268c65d8a0b0c621e0c49b888b11ae16bc7af40d380061e1449a8b1101a601160068785126e000c49a8b11111605cc0228cbb0f8903560ae827e808b18144d189b903360e2ca914003942603547c1831b001211340268153160605e4285933f0f0a24dc49a88c116222f345b88ceb0f8a1f043098dd71cda291440f80030fe222a4022842b0cc6235a06aca13009a002406a8117268e162c63480d70dc20a041178c4926521d4c3ac8c7b025a4b7a06ac0b30065000e00183cb1cdd) (ReplayFast.packedGroup 6 0x1e1449a8bcd1622184c1a940698f0a2a1449b400d833a0574006405f9026441c3fa403980721a5421c81690b8d01160aa81630065010e02f8970807305541d88201114e3fa4958815d01cd00ce0f9819b020600e2014c15301a9009e96f84331869002e4fa860913ca041c981820318e209e426e814b184100262878dea800b204440b8283148a213c18181d30355000e0268033006a010c00480331346009c3a0800313be282c50687850a1e0acc49b893d126a250451f8b1f171e222c4918a5b179a201c08b82f50dce00a4002813b071e065c005857d060a27bc4dc86bf0d8202740478970805300cc3a0850f004e00244d1857700d6066465b8542800b00cc3a0800913460acc74588c10a1e009c31e879f0052211440f80451fa644740b78c430009011641d8027006600244d1874106920d2c1ae8dd901e2204c2eb848d0b6d010e0138033008a010c66c404580661d0400489a30f0a24dc58f80d7022e143c49a8a5b171e009c330863d0f7a1e7c50682b3008a27bc85580690f0a24d452d893d124624dc58f846f167a1722034c10127920d746ef4045804e002401980030dce1ca407c8f6328d23394034404398b21bc40414027809a282406b80090066268c3a08027006a00ca013c785126e2e3c47b850f141a069c3c28937163e045c47b8027120228fc15c902b0af500a6745847711ad009e3ba8785126e2e3c58f80ab20ce2404319801381fe190c16e4009809a000c019874101ae002401a86e70026010c1078781126e24d452d893d115e222c2878021141626e41328653141a359c15d81bf0d42077446b8ee5139a199c1f1946904c6115436284f90051004e019874100060024373802100261e0449b893514b62f344dc82bb004d004e019874101ae143c00486e705a20c6c1b782c5177209540848013051e175c2be80390f0a06e464386bf093e125449b803b00c6122c01588c10442043c05b8075105220dc849404386de08145f840218e5203e409e86c1064a43d496583db28d203847dd400994120084001804313be00cc01a87410a1e28344dc826505761e046798c87147e24dc49a894107ee0fbc31886351116296c4038d67007a0024829834f069a203a021c021006600d43a080030bae277c28785dd0bb228344dc826505761e0451f8937127a24d44a086310c6a18cc445892314b6201c6b3800906920d343dd8e91101e1b24194886320de089a010ca0901ae00cc01a87410a1e00841b782c5002615f40398bc7017e010c3ed83830f0233cc49b893d12822c7c5b188070a82018c868819900c6143c50580450c6209d4a298a3f12e20af4037820880e7035c01980350e82143c0108cf5141a27344f7878118ea24dc49e893500c62c7c4838bcd21a2065c0398a0b0c6214dc5748a3f0192207a039c36f00660b14009874100061df4453810903a20712010c0d700660dbc16280130afa00d43a087bd0bae17742ec9159177228343648781126e24d44a088f714b6201c01089ef017e010c3ed8a0b01960e0c3188275090a438481540219282201c49a8bcd14b624f448388af124624dc58f88f70a1e065c23785c922661d24039891b01a60082039c38d1bba1dd426f404386de0b14009857d178e02fc47f80390efa010c52b820480870b141b7877d1c0e3c640c585831d65002615d8009207a0c8c07780f6806701345098073008600cc39c80030f0a24dc49a89df0a1e296c58889a307220acc91787c311ae199408a4073809a284c057803300e62efc18d820f0d06024a057c0430f0a24d45888391055203a44dc4073808600cc00180af00e6013450987390f0a277c2878a09057601f2057c04d14261ce44ef8a091346143c159878500fb0e4449b893511ae18c408a4073809a26e450990591426010c30480e913dd010e02180330dc2000c058807d01da02bc50989b9069607d434d8d61183e3c7432b81571b2206640de83ff028e35240c8887100e62c4468540ed800600cc3708043016201f44dc8f350d363c746b08157037a307c32b83ff1b22051c0c880730c0a39ac55680ec80fb1b8456b820f0d3238d40ac946908ce583c03e40b180661b8405880330dc204349a38eb302ae04cc09b92d316f904de9a38343045e01f43dd41338dc204349a3807301ce08bc0ae85ca8087010c02640d78006277a058c17102b204a48b9815680e701cc0cd807d830a00aa021ca1300fa000c0218785126a296c58889df1412282c4d186310722470c4a285bb213d01f60218785126e222c01986e10e2e1b04112807d19764a344dc8afb134501f601986e10e2e1afc0ac826f021a444c910823b25be4d1c1a08b7d030a0032021c03300fa32ec00180430162277a064c7771f5902c650489b914160aec3c0863104c224d42898b1114b6425c84f407d8dc204341b78bb91e9e06140b891ba808700cc370871702ca40bc13786c102b24e2c8088467030a063c0be8043047608b4128822907520bec01c807d2a0a11cc0b3403380660132039c171046100ce3c18935162200cca068a1280d31b9c36086bf11e251a4772403381ae284c01986e715ae2bb442f87b513461a240fa89b91f8e4d1a019ca130f0624d45888bed141a284c38587011412000c4ef8bd507221e0c49b893d126a22bc52d806900e6073434080b108322734966873b0065)))) (q (q (ReplayFast.packedGroup 6 0x1401e8001002600743c1893716a601c45274005805201cc0008013007a007429a83610c7a27ec3c182b316ae024c88e8935027e47246f88a5b0da2179c51b809503020012014c0730002004c01e801d06c2049c51580711be10006000816d0052284a000c12700520004a2c40298052028c3de81270f06022440080408147004c0ad803c80531ef401440718d9201c2044c3610f062d5c49b8935128217845a98b11100e3e5c5218065a39e053201cc87d0071016602b922100b22aca01ec04d0212268c3a0808900ca03b407b87810a1e0acc49b893514b62f3417a803d01ae21940a780a3103d0226009810913461d04093806501da03bc3c082b3007a035c28a814b0a6202940708cab017d00f60328109134600f41a5816d011100f64d182b31e8e0194076810913460acc3c0893514b60bd43a089371d16222c5c7816d0112044c07f812d007a076c20940659416050c08489a306c2004c31e87410f02021c5ab8937127a25042f08b53171e248c48388071f2e293c408811d10860acc74582d902e20a7479d83c1028201940b741718f8e05ea0a1c10913460acc1b080130c7a1d043c18b57012624dc2ef8b53149e050c7bc416d824e02d405e40018f02000449b411d8df60b3408e88108277054c3be4109809a284c0b68073024e042409d416d824e269c53e8b17135105a64fa808312ed059e2b5806a805f135c01741658f46057e2ed89de82b705543be92df02ba2dd20a6cbe9010e29a2052c1d7126e24d418088d714b61c140528306829728dc0fc8786828f1b4c3a182430f4905160ed8dad060e027448f414386ce3e4488e413b81da04e658b80ee824f00d4093404b96a64334025899c826f176c287878316ae32bc49b893506c60d9458f88c11622470c7f088eb0162291425a84ab10721d5a099c459002207547c98670825f1c5c13d405b8d92016a025c0f7009626ca093c04d1426268c03980ae8243061c0154119a88a042e380865080fb061c0c4802a80b71c5c88986bf00fa4aa408540038006016a08bc00303bd044e00195bc80af000c02b410d8006339a084c003025d01ee001807a820f000c81a40dd80060372080c00329d503fe001857e8187000c06140b5800602d207bc00313d103be0018a2881db000c51140e9800628c2070c00313ad035e00189f881ab000c30140d380061bfa05fc0031329022600189c280331b5c2724013941200645058003142202fc4d180130a6a022450640bf806a000c00c90350032282c50989a30006284439c80d30f0624dc5c7836916ae00c40d280be81a71e0c49b8b530c6223dc0648935162224f44838801095a0e547b040cb83121b8c09440898c621e0c49b8b53123a23dc3658c3305a62ddc3d291e3033e048c1088aca80631e0c49a8b11127a241c9098937212a18c447b8b5301922504403803121ee0e548808d27011100c63188989242612b4018836510de09ac5ab40c98dae1e94123864881731e0c49a8b11127a241c49b80b906b61dc205ccb5306b218c44c490950b3a3a6488440b18f0624d458881fb101e02b61b28770803328244d180ad003200d450640199412268c00c80ada7c602ba043c6d10bbe32ba041c609198d006600c8a0c804f059497040198006020c00c89a300261a3c05780c3004e1c5c03e86c9247d01f603e8766805332ec3c288011ec1009e0a981cf0f0a24dc02589b90e2e009c01486c91bd237c40c3822b01fa0d24a39402980521c5c0a981270476017491081870336541c5af80608107000c4d180831436285c91f80030186021a041c0030032268c0098535015a28a44c88783034a0d847fd893716ae1b5c36a8b8f010502b600189a3018602bc91f80878d921c5c36086bf04f61a3495495bb03d5020e05f85e6803300640798a2a80331e1400180af0032268c49b893510022d4c58880410d1e030c16786c90e2e1d9c056905f00fb4aa435f4041a6163d8201fc9f5003f2f3458885150c1244b45b8861319d6308200cc9a30106284c4d18019247e000c00c80b90f061dcc3ba807c8033268c03980031346004c29a899529d21e0c043893712820c6c47b8b8f1182201c00f8019000604bc8d4401f803e12d425b84ab0c9645f43b986350c66424c2db883b007e1fd200cc783126a2c444758941100e24dc4608b8f11ee02c476b835f229231fc16c864b0082044c08c8777056e00641dd85b3078e0e4c3068a46816302c405fc12102460b7a058c8e30bd501be61986cb0f0624dc5a987a5024624d458891cf127a248c5f485df016230cc2ef8783126a2c448e78a5b127a248c49b88c10d96091c1218c5d0e861dcc3ba8633212e01bc40f88b5113621542478f8b06060c1c3df8e8e816323ac408806e815730cc3658783126e2d4c3d28123126a2c445f485df0156203c8e788eb103502ae3c1893d16c6248c49b88f7048e0a64326874903fa114c7ab406f948a09045c88fcc802701344ef8a090f0a24dc5c78b53163e268c057891d0156004c03740af80062842055c785126e1dd43bb80aa80271dcc31a86330bc6004a055c8f7163e2d4c29d88d7123a28bc15c902b11ca150a049c3691e922d5a047c0fd1bd20432041ca1d0006286c039c78110022412037c781126e14ec3c0893716a6247447b896709fe203c76f8a3f057240ac96a8b0880d7) (q (ReplayFast.packedGroup 6 0x4f614b8000827308840004047808e000209bd21f000104d62a7800082633884000407780ee0002096c1a30001005600a800082572e74000407999420002009c01300f104a67a78000824f004ca964125a47a000208ccbf10001045e09a800082274b640004111a6f60002087d4530001042e1d6800081b7036c0004109ac0e0002080d2ff000103fe8b7800081f7405c00040f996f20002046c08d0001022e045800081ef004c0d640ef85ee0002076c2c5000101d6009807481d3070400040e38372000206bc1bf000103560d8800081670c2c00040258002001416290db0c9d000e05780031425006e00082c50829000e00080b3004a1ce40618783126a2c4407080030216006a03fc07f000102ce000800500ff035c0ab8bf080db000436f8c6f022233a2034d03313b5009601280ae8073278c475803880b7176c2ef898513c2278c016ca4109ce02c2012c739016e037403480dd004a030c0028781126e2d4c016805b0092284a02dc05b0f45012600085d7225602ca016ca13000200b4012804901ba1e0449a8bcd0186001416289cd00da2d5c1a4921f121a0cfc4178cc31eaa1dba036c0010bae44ac0368a0a804b284c016873901aa0094070403986ca12b2012c0050f0624d4588802500fe00e2012c001011620749e8840722de045c1d6802502563acc0e240df8002022c0a985992b8a157c0c3818907fa00ac1d681b5032604d2016c0af1426037c016873901c302dc034402d80020014162802d016501a603489de81bf02bc06eca1301ab001406a80d78002023c06b40d580021e0449a8b11000a023c162815701aa3d3c5668b7907062df41d787c301ce0584380815d0d76014411d40d7846e3acc8b786e304e503560008005069245bc5ab86e30bae04a2052c9eb13c200c44f14085800237c49008c5c80b3000426184c101bd014636c8000805b01440004005800a02ba00bc02d04ee3bec0b74005802e01640428741000a1e1449b8b53014a0352002cb2f2976000402c8085002e0014364813d0039021607d86c90f0a24d4588893711162d4c50980d70109035606a87a281af1e841fc40bf91ce185a052c6c90043008400040859372294c1cc82bb0e024d92030c1691455007607c87290d8200741928fbb21e9010600081532c1e2cc40908560802f005c042403996560aa200bc0350e72284c3c189351622296c02c8661002e26e200ec0010a4238cc3609521064a4ed200bc2bb0732419484b9334800b016406e800500021d043438729022237cc96586771e3e10dc21980e2800b016406e801d000a005c0048785126e24d45a98b11017e1e8c3648b1507c6035a00bc00500b20374343801d08723d8c33e801704fa3e6436480b8802f000421c8687164626dc1ff93e0800b000402c80dd0d0e044401c8cbb002e1e146908937126a2d4c5888a5b00821b2480e810f20da0012020c00100b203743438b150cb210241ff81b90056055c8078191021e0184002809718ad001602c80dd003a02944e28005137d005e000805901ba32ec01c801d014a04f46cb86c9203a043c3c28937126a2d4c5888a5b154e005c5bd8005239e01046bf84d5221900e60008687042a00e40db40dd814a02163c1893716a60212002c9b3136a505c8e48004807f00fc515400b801628aa06bc785126e2c7c5a9853f26e503562ed823c817f176c4f589b30bfa276a052c035014902e63c28b5502c9029602c868d0f0a24dc5a994bb0d9226e44a088071976030c02c87170ed20a4472d40938f0e24dc49a809311ad028e54289e48127296c5e6863a80b30164057409196de000202cc05909022832044c0010816022c2cc8f810ac62c0c58d8b4f034502164dc8a0d24fe2822035ca09139a282c318806b13dd016601a805880f7108c432809f026501c6034896a80d71454048405980d603b40748101027200040358059177e0372035c06b28b201ac03d8071137a287c1cd878480e3028c035c00100b2024c03d8cbb00d626f415d8739022a2bca035c05900e21ce431e806a80e3021465d805900e218f40444071800232ec03d80590dbe2efc67c8783130226c449a8b3f058e273c58887750eee0af415f81510e1e23ac210406b8f0a0e2c49b894100d62d4c403906d00e22d92042c07b026e26ca03dc08528b2021403d8085014732ec02c863d162e02244df4085800201640428093944a271465d82bb167e2efc4cb40858126016404280010dbe09bc35f938b0efa055c0dc839d0cb21a64a344095977e0002049ca1300b2030c3c2893516220462039c00102aa00ac06a81112c1e066c230847529a100f6000840b0262049401e8287166101660578a1300b22854a778b170f0a53bc4dd8937128201ac5a9880700e65262044cb170f0633fc49b894100d62d4c4038073a0da01c68d48fca80b301644de8f8d06a21e145c08df1126a250403580191622201c8a683b880b31e0c49a8b110c6224f44839213126e23dc5a980c91282201c4dc80b900b235fc256806b8716440202cc3510716290c84f404b93de277c66b816680830e6415d8b1114b638ec8328b7b212e209201ec18915ed00a60c4816304b1004e168800180020132002d1cf00d500064d180af024e00041b08013007a1e0c49b8b53149e1b24002874100961ca407c911300b100160398a128003) (ReplayFast.packedGroup 6 0xfc365801980d625ca007c00f0009005e39c80010cc2000c00d8781126e24f449a893f16a62d8c4578b111066009406e802300e227ac4f08985003e11ec47589db20be271c00880ad00321e8c3d285df1022204c421882b00260ecc1db87c3002e4cd200cc6d50022006440988bb10563bd400986451ca60ed48a640258002006c3c08935162224dc5a988f70e7219840f880f301ba008c4f0839100d211ec880811520be1dd415e82bf138e454c093805e8037006c00280ed24a21e0c49a8bcd005d006e002802b00a5000601680010e820094001801b0f0624dc49e893f11ee2d4c49189071066009c65787a50bbe17842ed89e512d627844f1898506c6149c93c8d4104d2204440982a508a62914415816b0025009e0118456803700b400280010e82009400180ed0a6a1e0449b893d126a23dc5a98b6314b6006c65787a50bbe17841a4802700620664486833f00720e0c4b9898d142a27c40eb90ce8073000c1b1881311462b4c6c5844d055d00c607680da8037009400187811282201c49a8bcd127a241c5b1802d00021d04018801b12e6263450a8a1713e2547c8e48087013e21947fb8a69102607640ea884d01ee412a00dc025000200c43c089371282201c49a8a5b127a241c01687410f7a1b2c00d402d806a00060838001004a1e0c49b893d126a241c58880dd005a32bc5ab824b004627ac01c89e0805b016c70240018e7200140128783126a00b4029800100c9019e12282491ca50166001899712fa27ec03d89d8800300943c18937126a2c4449e89071182001402c8b5713de0d240008a1280b323dc2f089ef1412262c5098d7f1eb212b2029c0ed02a6032c04780ff0252243409e402d800a014c01280590bbe282c504898b005a284a02cc025000a03b46578b570d920d245a4882f121a036a029c52101da032c04780ff159a04a4022822f024100be001804313de1824509402580a61d0401280238a1e176c002831b0f022d5c679893706ca0d8c58f8b53118243243d184b500461fec45b883d21260f1c0174025804a014c01a874103e2000c4b589e508ae278450089e30f02021c6198c5d126e24f449a85e111ee2d4c4838a5b01922044093817f0289014e083802503e21ce406e8783126e2c7c5a980a50bb6143c86687a304962a148648f2f23ca019c25a8f7900a60af431f4025804a1d04018805903e2000c01a8785127a24d46578923179a177c2f0807512e6285c50a89f1013e4724550886514d101d60018785126e23dc3a08caf0bc2177c49a8bcd14b624f44838b5300ea18c41e78975143e027c8e480a880eb1d0465785e10bbe296c00186490192049c408817f104614544b689f5028a27ca012c107006201640f8873900561e0c6578937126a177c2f088f716a62c4403287a5004a0d8c50e89fb102618c428a884d1a9901ae04189f080b3000c02c86d10da61b2c4b98a15006227c43c0893d126a25044838a5b179a201c03587410a2a027c432825f01421bd42128093057a0afc4ea9013052a3fda035c739020d016600180590f7a1d0401a8977143e285c36b8631006227d43c08515126e24f449a88d716a6241c52d8bcd10ca027c17389190102028415e82bf014e07b2018c02700090096018802480cb27cc00f8a2480b3282c0f88a1300622822015c153000a000c07681110196023c07f802b068202340c3949e8007000c057404981562612012d03313e100760768729244214ba00dcb53142e264450f89f5018a1b5c36a82e71c2218c40eb89190cde137421287130bca09b413c811b1025002647580648007000c00480b90f0624dc4608b530012000c0af8b570496277c070850f0792006a001c01d001200140768215000628343a08a130da61e1449b8935163e2d4c58891cf0095007600187411426002450680150f0637c449b8935163e2d4c58891cf06c6012a00ac00502aa0462004c005011601640048df1069204b4581811880130164045800501da00245ab8349025a14ba004c6c9001201640448015004a012400e8a1280b3005401280090cc2000c00280ed0f0624dc49e8b5312462d8c01380591be21e8c4c58a0d13de0d242ef8123009231ac1b1851508de04dc4088199122a3c5c38a405980063a92013c52102310056045800502a600540278561004e103432a810a809f06240c3810b01d200aa013c153011603b42ae8561026a101407d812d01a2086200ac003004a001406f8783126e2d4c3a0815301160024076804f004e016408180151be21e8c1a485d7026e15844868f65105e18a40ce4059822e01f40a980e4804f022c40e8f5317b2062420840258012000c00280ed016604c40a140158d92009a007c0ed0275002600180b7016a003c00a815f00121e1405c893716a6230405187a70da21b4c4ef801b816e321c08f8023102622dc415814900e9005600187410282284a007c0b5002a006c044898b001e282a00dc005000602d400a8785003624f44838923126e2d4c035844d1412262c5068ea51416149c152401b8e82006c0834015811602d400280ed00ee009408780150256049406a86c901fe01ac02c8159031202f407a41439d4a009205ec401042d02d600180b5000a050c05e8a128287000c0a0c785126a2c44a06413f93ca346c4f14003806a000a007c9ef12522732000c00f0001))) (q (q (ReplayFast.packedGroup 5 0x564374825b22e6039c24981928047000c50f89772616470c00a909e803304fc0008003000a03b400c8235003e03fc09c8b49011a407200fc6e904e5006e4c2800312d61e0c49a8a5b127a241c2a38b6b1b5a19c431b87f501321bd200cc005008a175c65786c90002000c01e8029009e361c020401781fe03b407c833f01fa46ea009c00312e1003600680030f0624dc5a98b1f00020014076801300fd0056001800501da05ac1c780c107760d240318138802743341a480cf02710046046810a801b277c00680010dbe025439c8783127e20cc49a8bcd162224f448388af16c624dc4608b530c7a001467c807f015a019402c8fe111d6470c40a882d002a005c4c389c9002204cc00980190f860ecc6f887a700ce3f2a00cc783003224d458891c31282201c49e8b63126e2d4c33487bf1df63ea41db80b10bbe1e9a00cc935162224f45b187c10f8a19a41da8efa802f001418d8a072606441428a86090e02026c7ad8e6e802b000c4b691ed12d1003600086df012a1e0c4a08807126a296c588893d120e2004001800501da0c6c00689e313d625ac4c291c301b2151c1c8810923122f5483084db0f8644047d482c71e32181440c8775057e1c0404b809d02a2017440a881f148a108441e85e51022271c07883c3094e0dec0288072801b00043c189351622284c003c0c326861942000c0af002a00040068741004e02e43a04001800a003400080150e8203b400e87290a5e043472c8079074a001a00ac035001b003400b8019002a008c4f589e10092279200ac00d0006000400c8781126a2f3452d893716a6005c00280ed002a03640128df10f460d2400d8157019a03ba00dc5d7000600ac0028003033600cc0ce8f0b2226056408080d2801b000c00b80190f02006c49a8bcd162200340138061004637c40568363001227aa006c0050002007c0018781126e2d4c00d8935179a296c0ab80250f46175c006802b8c0a284c4f782e112e1009600b8ea4803f03b406a81e3266d006e0f880170032006c01189eb13c201bc4f2401b800200143c0893716a603b47528df10f460d242eb80450e5a079411a8047159a4ed40c940198a6a005c0008661000600140769251001e007c00d80190f0632bc4cb8a1d12fa27ec5158937127a24d42f085df0a2a2d4c4918b6314b62f346f8846f013e009405480d901090096123869d028d006600b80030f0624d45e68061003202ac037401f801e00140769251002e000c0f8801b0f0a24dc49e8935195e23dc5a989231622296c5e685e10bbe1e940308363001228744be89fb0a2a11bc04f92bc8037005c00086610006415c3c08935179a) (ReplayFast.packedGroup 4 0x24fc419893d120e24dc5a9800100121d04002834901fe43343d387a5094e1ba44f1896b13ca17843698813023a006c06b80910cba271ca348403002a093c8b9803a8013001c01a800501da49443a08781127a24d44918bcd141a472404380ad1022004c4f78515013e002430380a1141644cc66f891f018d002600387410006010a003c0af0f0600040068935179a001c00b802e800f00040068017000e27ec001897d0f0624fc4198941100e24d45e6893716a600640078a2b13d633246cf91c9002a47941e480a1101e447c05f40078002003400b86610f06001400f80070012002c2418683012a1c5c1928c4d00da03ac33d40098f0624d458880ad0011001e0008783001a007c00b8003126a2f3458880ad000e0184004d1c90011007e00b8019001e24d4588893716a62c7c50691cf2392012a00cc683012a1b7c061812e802f001400180ed1e6249440d980d902110036509800d0f0624d45e68b110002000c00280ed002e1df400c806117aa182405d401981da055c0898237020a078400f80ff105d005e00b800d0f0624d45888bd50c1a183c4a08807141a021c05691cf07224b0453440178aca00343c18941100e24fc4198935162220040008003000a055400c8bd50c0a008c012801707062c5c61f8b7b239e25d400a8a44804b)) (q (ReplayFast.packedGroup 2 0x15a005c0070002001400480ed0efa2c0c071801d0dd2004480e4009815e002400280070e82000400180ed006a1e0c49b8935127e250458f8a5b1066201c005813900c63c2c75980f907062acc267800d2192278c4b589e504ce02b400a808725820774534400d9e320462005c007006a000c3c18941100e) (ReplayFast.packedGroup 1 0x4d0016001c000800501da00243be87410006005c0e8800d1566008401b86e900aa03fc09c400d806a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4069 u48 48) u91 91) u112 112)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z4134,Z980,Z980⟩,Z1724,(R Z2379 u112 112)⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,(R u71 Z1146 71),Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,(R u27 Z1339 27),Z2043,Z2806⟩,⟨⟨(R u1 Z802 1),Z4034,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),(R Z2217 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,Z1752,Z2424⟩,⟨⟨(R u27 Z484 27),Z3633,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1190,(R u117 Z1892 117),Z2689⟩,⟨⟨(R u6 Z651 6),Z3828,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),(R u121 Z2093 121),Z2838⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,(R u27 Z1553 27),(R Z2271 u112 112),Z3178⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3469,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1069 6),Z1789,Z2548⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3706,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u70 Z1944 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R (R Z2140 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z889,Z4087,Z889,Z889⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2307,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3515,Z417,Z417⟩,(R u70 Z1103 70),Z1828,Z2594⟩,⟨⟨Z578,Z3739,Z578,Z578⟩,Z1296,(R u71 Z1988 71),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1494 32),(R Z2168 u122 122),Z2900⟩,⟨⟨Z925,Z4116,Z925,Z925⟩,(R Z1687 u113 113),Z2339,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R Z4140 u48 48) u112 112),Z985,Z985⟩,Z1731,Z2394⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,(R u71 Z1153 71),Z1851,Z2677⟩,⟨⟨(R Z628 u69 69),Z3791,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2063 u72 72) u112 112),Z2814⟩,⟨⟨(R u1 Z811 1),Z4039,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),(R Z2222 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1034 117),Z4163,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R Z1768 u3 3),(R Z2430 u112 112)⟩,⟨⟨Z504,Z3645,Z504,Z504⟩,(R (R Z1210 u72 72) u96 96),(R u6 Z1912 6),Z2693⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R u121 Z2102 121),(R u117 Z2843 117)⟩,⟨⟨(R Z866 u2 2),Z4059,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1582 u91 91) u96 96),Z2276,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3488,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1076 6),(R Z1797 u67 67),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z555,Z3712,Z555,Z555⟩,(R u121 Z1252 121),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2147,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z896 u66 66),Z4103,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1649 1),Z2317,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z428,Z3522,Z428,Z428⟩,(R u7 Z1116 7),Z1833,Z2613⟩,⟨⟨Z590,Z3752,Z590,Z590⟩,Z1301,(R u71 Z1997 71),(R u117 Z2785 117)⟩,⟨⟨Z739,Z4020,Z739,Z739⟩,Z1500,Z2185,Z2907⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4121,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1696,(R Z2353 u48 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z992,(R (R Z4145 u48 48) u112 112),Z992,Z992⟩,(R Z1742 u66 66),Z2399⟩,⟨⟨(R Z469 u66 66),Z3613,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,(R (R Z1876 u5 5) u53 53),Z2681⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,(R u57 Z2072 57),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2257,Z3098⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3433,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1041,Z4167,Z1041,Z1041⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3658,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1216,(R u6 Z1921 6),Z2697⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,(R u121 Z2109 121),(R u117 Z2847 117)⟩,⟨⟨Z873,Z4078,Z873,Z873⟩,(R u32 Z1589 32),(R Z2297 u61 61),Z3199⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),Z1803,Z2580⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,Z1269,(R u7 Z1965 7),Z2767⟩,⟨⟨Z709,Z3878,Z709,Z709⟩,(R u32 Z1485 32),Z2154,Z2889⟩,⟨⟨Z902,Z4107,Z902,Z902⟩,(R u1 Z1659 1),(R Z2326 u125 125),Z3247⟩⟩,⟨⟨⟨Z437,Z3563,Z437,Z437⟩,(R u7 Z1124 7),Z1837,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3773,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R u71 Z2003 71),Z2790⟩,⟨⟨Z766,(R (R Z4024 u48 48) u112 112),Z766,Z766⟩,Z1516,(R (R Z2194 u44 44) u59 59),Z2911⟩,⟨⟨Z951,Z4125,Z951,Z951⟩,Z1704,Z2362,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3380,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4150,Z998,Z998⟩,Z1746,Z2419⟩,⟨⟨(R u27 Z477 27),Z3617,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1176,(R u117 Z1884 117),Z2685⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u91 91) u96 96),(R u57 Z2080 57),(R u117 Z2834 117)⟩,⟨⟨Z845,Z4049,Z845,Z845⟩,(R u27 Z1547 27),Z2264,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3443,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1051 u69 69),Z1780,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3689,Z528,Z528⟩,(R u57 Z1226 57),(R u70 Z1935 70),(R u117 Z2730 117)⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,Z1466,Z2124,Z2859⟩,⟨⟨Z880,(R (R Z4082 u48 48) u112 112),Z880,Z880⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2302 u61 61),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3508,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1097 70),(R (R Z1824 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z574,Z3724,Z574,Z574⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R Z2164 u122 122),Z2893⟩,⟨⟨Z911,Z4112,Z911,Z911⟩,(R u65 Z1675 65),Z2334,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3569,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1130 7),Z1841,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z612,Z3778,Z612,Z612⟩,(R Z1319 u122 122),Z2017,Z2794⟩,⟨⟨Z792,Z4029,Z792,Z792⟩,(R Z1528 u96 96),Z2198,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z4130,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1715 u2 2),Z2374,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z4136,Z981,Z981⟩,Z1725,(R Z2381 u112 112)⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,(R u71 Z1148 71),Z1848,Z2674⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2049,Z2811⟩,⟨⟨(R u1 Z804 1),Z4036,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R Z2219 u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3388,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,Z1754,Z2425⟩,⟨⟨(R u27 Z490 27),Z3635,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1193,(R u117 Z1895 117),Z2690⟩,⟨⟨(R u6 Z653 6),Z3829,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R u121 Z2096 121),Z2839⟩,⟨⟨Z858,(R (R Z4055 u48 48) u112 112),Z858,Z858⟩,Z1575,(R Z2272 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),(R Z1794 u67 67),Z2551⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3707,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R (R Z2141 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z892 u66 66),Z4088,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1640,Z2311,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3517,Z421,Z421⟩,Z1105,Z1829,Z2606⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,Z1297,(R u71 Z1991 71),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1496 32),(R Z2169 u122 122),Z2902⟩,⟨⟨Z928,Z4117,Z928,Z928⟩,Z1693,Z2346,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R (R Z4141 u48 48) u112 112),Z986,Z986⟩,Z1733,Z2395⟩,⟨⟨Z463,Z3591,Z463,Z463⟩,(R u71 Z1155 71),Z1852,Z2678⟩,⟨⟨(R Z631 u69 69),Z3792,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2064,Z2815⟩,⟨⟨(R u65 Z821 65),(R (R Z4040 u48 48) u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2251,Z3095⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3415,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1035,Z4164,Z1035,Z1035⟩,(R Z1769 u3 3),(R Z2431 u112 112)⟩,⟨⟨Z507,Z3653,Z507,Z507⟩,(R (R Z1213 u72 72) u96 96),(R u6 Z1915 6),Z2694⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,(R u121 Z2104 121),(R u117 Z2844 117)⟩,⟨⟨(R Z868 u2 2),Z4060,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1583 u91 91) u96 96),Z2280,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3489,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1077 6),(R Z1798 u67 67),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2764⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),Z2148,Z2886⟩,⟨⟨(R Z897 u66 66),Z4104,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1653 1),Z2320,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z431,Z3524,Z431,Z431⟩,(R u7 Z1118 7),Z1834,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z593,Z3756,Z593,Z593⟩,Z1303,(R u71 Z1999 71),(R u117 Z2786 117)⟩,⟨⟨(R u32 Z745 32),Z4021,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,Z2188,Z2908⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4122,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1698,(R Z2355 u48 48),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3375,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z993,(R (R Z4146 u48 48) u112 112),Z993,Z993⟩,(R Z1743 u66 66),Z2401⟩,⟨⟨(R Z471 u66 66),Z3614,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u32 Z1168 32),Z1879,Z2682⟩,⟨⟨(R u6 Z638 6),Z3818,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2074 57),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z832 65),Z4045,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),Z2258,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u117 Z1043 117),Z1775,(R u57 Z2496 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3661,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1923 6),Z2698⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2112,Z2849⟩,⟨⟨Z875,Z4079,Z875,Z875⟩,(R u32 Z1590 32),(R Z2299 u61 61),Z3200⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3500,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1091 70),Z1812,Z2583⟩,⟨⟨Z568,Z3719,Z568,Z568⟩,Z1274,(R u7 Z1967 7),Z2768⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2156,Z2890⟩,⟨⟨(R u27 Z903 27),Z4109,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1661,(R Z2327 u125 125),Z3257⟩⟩,⟨⟨⟨Z440,Z3564,Z440,Z440⟩,(R u7 Z1126 7),Z1838,Z2626⟩,⟨⟨(R Z602 u5 5),Z3774,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u71 Z2004 71),Z2791⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4025,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1517,(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z952,Z4126,Z952,Z952⟩,Z1705,Z2363,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3382,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z999,Z4151,Z999,Z999⟩,Z1748,Z2420⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,(R u32 Z1178 32),(R u117 Z1886 117),Z2686⟩,⟨⟨(R u6 Z647 6),Z3825,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u57 Z2081 57),(R u117 Z2835 117)⟩,⟨⟨Z847,Z4051,Z847,Z847⟩,Z1549,Z2265,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z368,Z3445,Z368,Z368⟩,Z1057,Z1783,(R Z2511 u53 53)⟩,⟨⟨Z529,Z3690,Z529,Z529⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1938 70),(R u117 Z2736 117)⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1468,Z2126,Z2862⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2303,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3509,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1099 70),(R (R Z1825 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3733,Z575,Z575⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2165,Z2896⟩,⟨⟨(R u27 Z913 27),Z4113,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1679 65),Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z448,Z3570,Z448,Z448⟩,(R u71 Z1139 71),Z1842,(R Z2643 u113 113)⟩,⟨⟨Z613,Z3780,Z613,Z613⟩,(R Z1320 u122 122),Z2023,Z2796⟩,⟨⟨(R u1 Z795 1),Z4030,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4131,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1716 u2 2),(R Z2376 u112 112),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3337,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z982,Z4138,Z982,Z982⟩,Z1727,Z2382⟩,⟨⟨Z457,Z3578,Z457,Z457⟩,(R u71 Z1150 71),Z1849,Z2675⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2059 u72 72) u112 112),Z2812⟩,⟨⟨(R u1 Z806 1),Z4037,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2220 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4157,Z1004,Z1004⟩,Z1760,Z2427⟩,⟨⟨(R u27 Z493 27),Z3641,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1196,(R Z1900 u69 69),Z2691⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R u121 Z2098 121),Z2840⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1576,(R Z2274 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3471,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),(R Z1795 u67 67),Z2560⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3708,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1249 121),(R u70 Z1947 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z894 u66 66),Z4089,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1644 1),Z2313,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3519,Z424,Z424⟩,Z1110,Z1830,Z2607⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,Z1298,(R u71 Z1993 71),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1497 32),Z2170,Z2903⟩,⟨⟨Z931,Z4119,Z931,Z931⟩,Z1694,Z2348,(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3359,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z987,(R (R Z4143 u48 48) u112 112),Z987,Z987⟩,Z1736,Z2396⟩,⟨⟨Z466,Z3593,Z466,Z466⟩,(R u71 Z1156 71),Z1854,Z2679⟩,⟨⟨(R Z632 u69 69),Z3810,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1416,(R u57 Z2067 57),Z2823⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2252,Z3096⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1037 117),Z4165,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1772 u3 3),(R Z2432 u112 112)⟩,⟨⟨Z513,Z3654,Z513,Z513⟩,(R (R Z1214 u72 72) u96 96),(R u6 Z1918 6),Z2695⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R u121 Z2106 121),(R u117 Z2845 117)⟩,⟨⟨(R Z870 u2 2),Z4061,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1584 u96 96),Z2283,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z391,Z3491,Z391,Z391⟩,Z1079,Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z561,Z3715,Z561,Z561⟩,(R u121 Z1261 121),Z1952,Z2765⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),Z2150,Z2887⟩,⟨⟨Z898,(R (R Z4105 u48 48) u112 112),Z898,Z898⟩,(R u1 Z1655 1),(R Z2323 u125 125),Z3245⟩⟩,⟨⟨⟨Z433,Z3531,Z433,Z433⟩,(R u7 Z1120 7),Z1835,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,Z1306,(R u71 Z2000 71),(R u117 Z2787 117)⟩,⟨⟨(R u32 Z751 32),Z4022,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1513,(R (R Z2191 u44 44) u59 59),Z2909⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4123,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1699,Z2360,Z3317⟩⟩⟩,⟨⟨⟨⟨Z187,Z3376,Z187,Z187⟩,⟨Z994,Z4147,Z994,Z994⟩,(R Z1744 u66 66),(R Z2404 u48 48)⟩,⟨⟨(R Z472 u66 66),Z3615,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 Z1172 32),(R u117 Z1881 117),Z2683⟩,⟨⟨(R u6 Z641 6),Z3820,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2076 57),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z835 65),Z4046,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1544 32),Z2259,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u117 Z1045 117),Z1777,(R u57 Z2497 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3663,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2699⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2117,Z2850⟩,⟨⟨Z876,Z4080,Z876,Z876⟩,(R u32 Z1595 32),(R Z2300 u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3501,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1093 70),(R (R Z1820 u44 44) u52 52),Z2586⟩,⟨⟨Z569,Z3721,Z569,Z569⟩,Z1275,(R u7 Z1968 7),Z2770⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2158,Z2891⟩,⟨⟨Z905,Z4110,Z905,Z905⟩,(R u65 Z1670 65),(R Z2328 u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3566,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1127 7),Z1839,Z2627⟩,⟨⟨Z609,Z3775,Z609,Z609⟩,(R Z1317 u122 122),Z2005,Z2792⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4026,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1525,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z963,Z4128,Z963,Z963⟩,Z1707,Z2365,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4152,Z1000,Z1000⟩,Z1749,Z2421⟩,⟨⟨(R u27 Z480 27),Z3620,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 Z1181 32),Z1889,Z2687⟩,⟨⟨(R u6 Z648 6),Z3826,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1431,(R u57 Z2083 57),(R u117 Z2836 117)⟩,⟨⟨Z849,Z4052,Z849,Z849⟩,Z1550,Z2269,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),Z1784,Z2541⟩,⟨⟨Z532,Z3691,Z532,Z532⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1940 70),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,Z2135,Z2863⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,(R (R u32 Z1611 32) u64 64),Z2304,Z3211⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3510,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),Z1826,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z576,Z3735,Z576,Z576⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1977 7),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1492 32),(R Z2166 u122 122),Z2897⟩,⟨⟨(R u27 Z916 27),Z4114,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1681 65),Z2336,Z3291⟩⟩,⟨⟨⟨Z450,Z3572,Z450,Z450⟩,(R u71 Z1142 71),Z1843,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z616,Z3782,Z616,Z616⟩,(R Z1321 u122 122),(R (R Z2033 u8 8) u48 48),Z2797⟩,⟨⟨(R u1 Z798 1),Z4031,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),Z2207,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z977 u28 28) u52 52),(R (R Z4132 u48 48) u112 112),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1721,(R Z2377 u112 112),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4139,Z983,Z983⟩,Z1730,Z2393⟩,⟨⟨Z459,Z3579,Z459,Z459⟩,(R u71 Z1152 71),Z1850,Z2676⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2061 u72 72) u112 112),Z2813⟩,⟨⟨(R u1 Z808 1),Z4038,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1536 32),(R Z2221 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3410,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4162,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1763,(R Z2429 u112 112)⟩,⟨⟨Z501,Z3644,Z501,Z501⟩,Z1202,Z1905,Z2692⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R u121 Z2100 121),Z2841⟩,⟨⟨Z863,Z4057,Z863,Z863⟩,(R (R Z1581 u91 91) u96 96),(R Z2275 u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),(R Z1796 u67 67),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3710,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1251 121),(R u70 Z1949 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R (R Z2143 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z895 u66 66),Z4102,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1647 1),Z2315,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z425,Z3521,Z425,Z425⟩,(R u7 Z1113 7),Z1831,Z2610⟩,⟨⟨Z586,Z3750,Z586,Z586⟩,Z1300,(R u71 Z1994 71),(R u117 Z2784 117)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1499,Z2181,Z2906⟩,⟨⟨Z937,Z4120,Z937,Z937⟩,Z1695,(R Z2351 u48 48),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z991,(R (R Z4144 u48 48) u112 112),Z991,Z991⟩,(R Z1741 u66 66),Z2398⟩,⟨⟨(R Z468 u66 66),Z3596,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1158,(R (R Z1875 u5 5) u53 53),Z2680⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,Z1417,(R u57 Z2070 57),Z2824⟩,⟨⟨(R u65 Z826 65),Z4042,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2253,Z3097⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1039 117),Z4166,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1773,(R Z2433 u112 112)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3656,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R Z1215 u72 72) u96 96),(R u6 Z1920 6),Z2696⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u121 Z2107 121),(R u117 Z2846 117)⟩,⟨⟨Z872,Z4062,Z872,Z872⟩,(R (R Z1585 u91 91) u96 96),Z2289,Z3198⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),Z1800,Z2579⟩,⟨⟨Z562,Z3716,Z562,Z562⟩,(R Z1263 u91 91),Z1958,Z2766⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),Z2152,Z2888⟩,⟨⟨(R u27 Z900 27),Z4106,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1656 1),(R Z2325 u125 125),Z3246⟩⟩,⟨⟨⟨Z434,Z3550,Z434,Z434⟩,(R u7 Z1122 7),Z1836,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,Z1307,(R u71 Z2002 71),(R u117 Z2788 117)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4023,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1514,(R (R Z2193 u44 44) u59 59),Z2910⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4124 u48 48) u112 112),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1701,Z2361,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3378,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z997,Z4149,Z997,Z997⟩,(R Z1745 u66 66),(R Z2406 u48 48)⟩,⟨⟨Z474,Z3616,Z474,Z474⟩,(R u32 Z1174 32),Z1883,Z2684⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1424 u91 91) u96 96),(R u57 Z2078 57),(R u117 Z2833 117)⟩,⟨⟨(R Z840 u113 113),Z4047,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u27 Z1545 27),Z2263,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u117 Z1048 117),Z1778,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2122,Z2857⟩,⟨⟨Z878,Z4081,Z878,Z878⟩,(R u32 Z1601 32),(R Z2301 u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),(R (R Z1823 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z571,Z3722,Z571,Z571⟩,Z1277,(R u7 Z1973 7),Z2771⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2161,Z2892⟩,⟨⟨(R u27 Z907 27),Z4111,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1673 65),Z2329,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3568,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1129 7),Z1840,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z610,Z3776,Z610,Z610⟩,(R Z1318 u122 122),Z2011,Z2793⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4028,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1526,Z2197,(R u57 Z2928 57)⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4129,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1710,Z2372,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4154,Z1001,Z1001⟩,Z1751,Z2422⟩,⟨⟨Z481,Z3629,Z481,Z481⟩,(R Z1186 u8 8),(R u117 Z1890 117),Z2688⟩,⟨⟨(R u6 Z650 6),Z3827,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1449,Z2086,Z2837⟩,⟨⟨Z854,Z4053,Z854,Z854⟩,(R u27 Z1552 27),(R Z2270 u112 112),Z3158⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3467,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1067 6),Z1786,Z2547⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1941 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),(R (R Z2138 u44 44) u58 58),Z2875⟩,⟨⟨Z886,Z4086,Z886,Z886⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2306,Z3231⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3512,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1102 70),Z1827,(R Z2593 u122 122)⟩,⟨⟨Z577,Z3737,Z577,Z577⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1493 32),(R Z2167 u122 122),Z2899⟩,⟨⟨(R Z921 u3 3),(R (R Z4115 u48 48) u112 112),(R Z921 u3 3),(R Z921 u3 3)⟩,(R u65 Z1684 65),Z2337,Z3292⟩⟩,⟨⟨⟨Z451,Z3574,Z451,Z451⟩,(R u71 Z1144 71),Z1846,(R Z2645 u123 123)⟩,⟨⟨Z618,Z3783,Z618,Z618⟩,(R u27 Z1336 27),(R (R Z2035 u8 8) u48 48),Z2805⟩,⟨⟨(R u1 Z800 1),Z4032,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),Z2214,Z3052⟩,⟨⟨Z979,Z4133,Z979,Z979⟩,Z1722,(R Z2378 u112 112),Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)

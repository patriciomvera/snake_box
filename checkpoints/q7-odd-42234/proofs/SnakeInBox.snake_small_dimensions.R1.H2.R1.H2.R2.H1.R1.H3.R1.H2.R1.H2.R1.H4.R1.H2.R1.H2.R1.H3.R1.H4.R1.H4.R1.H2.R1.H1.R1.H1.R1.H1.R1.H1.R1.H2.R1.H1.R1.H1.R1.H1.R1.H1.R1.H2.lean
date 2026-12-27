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
private def s2441297 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (lf 12550774955) (lf 114912455614661) (lf 999920078052524192)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (lf 131953275027624) (lf 14027448523) (lf 132506789159081)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 990910679573102740) (lf 16040911055)) (node (node (lf 55528894275619) (lf 119859250413626) (lf 55528894275619) (lf 55528894275619)) (lf 13624729795) (lf 68725718556749) (lf 141304224653501))) (node (node (node (lf 368669) (lf 3227943) (lf 368669) (lf 368669)) (lf 11879686315) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834789) (lf 14027448521) (lf 15973564586)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 119311441764553) (lf 1657386792527724592)) (node (node (lf 125906229469349) (lf 119860995244116) (lf 125906229469349) (lf 125906229469349)) (lf 11953940561512800755778) (lf 14832803997) (lf 141304358887615))) (node (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 5167996997) (lf 1612349146651181126)) (node (node (lf 101715631349909) (lf 3457383) (lf 101715631349909) (lf 101715631349909)) (lf 828761849185206420) (lf 14430150867) (lf 16980484325)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 14564270233) (lf 9445818463007429755056)) (node (node (lf 127005338427555) (lf 131956025983066) (lf 127005338427555) (lf 127005338427555)) (lf 1630279) (lf 14967070935) (lf 1157564759124410608))) (node (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 14832738501) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 1531274456545771540) (lf 62129856897071)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 175926021685296) (lf 121510733373595) (lf 136904835801273)) (node (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 118211393151171) (lf 9371950412022486253726) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (lf 12550758563) (lf 128107132035271) (lf 1153042465383121056)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 13893198023) (lf 8855486620552901755048)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 1540278906820018198) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 12839492372788570325020) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 1486237360290627659) (lf 130307766132933)) (node (node (lf 117658348617879) (lf 3162463) (lf 117658348617879) (lf 117658348617879)) (lf 1387141674136125460) (lf 16174948553) (lf 62129722662957)) (node (node (lf 6375596059) (lf 126454038577176) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 16711885015) (lf 132507192074449)) (node (node (lf 1026919682362613922) (lf 136353669906516) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 117111747289283) (lf 139103053717661) (lf 140754602934462))) (node (node (node (lf 5570224147) (lf 3522875) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 14698602707) (lf 16980484269)) (node (node (lf 2214846489) (lf 138549740404776) (lf 2214846489) (lf 2214846489)) (lf 69823216705567) (lf 1794139) (lf 203416228479026)) (node (node (lf 126455515504802) (lf 126459138850916) (lf 126455515504802) (lf 126455515504802)) (lf 56630151028807) (lf 14967038159) (lf 3219847))) (node (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 1695823) (lf 132506789404841)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 119311307530437) (lf 69826438291503)) (node (node (lf 6644129827) (lf 1736788) (lf 6644129827) (lf 6644129827)) (lf 1597507) (lf 120410684874907) (lf 136904768684216)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 14967054497) (lf 3293453)))) (node (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 128107668906181) (lf 6913024067)) (node (node (lf 954862087519248530) (lf 3359063) (lf 954862087519248530) (lf 954862087519248530)) (lf 11289668610479358230546) (lf 16040714439) (lf 16040960203)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 122609976631495) (lf 62129856946257)) (node (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 46734412128323) (lf 14832853149) (lf 69826438225983))) (node (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (lf 15906218149) (lf 13758980291) (lf 129757943210180)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (lf 101716973740181) (lf 6107603027) (lf 68726792429613)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (lf 851282596235411612) (lf 136903762043033) (lf 141303419347153)) (node (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 125907840344261) (lf 69825364451415) (lf 17249067261))) (node (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 7315628109) (lf 130857454854342)) (node (node (lf 32437673615379) (lf 3309935) (lf 32437673615379) (lf 32437673615379)) (lf 136351858458792) (lf 14698569875) (lf 139104396091597)) (node (node (lf 10805829785) (lf 109963242962996) (lf 10805829785) (lf 10805829785)) (lf 139650796044462) (lf 51133398212635) (lf 3080313)) (node (node (lf 1333091880732508168) (lf 139653278580836) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12027664488512367419458) (lf 17114587295) (lf 3449251))) (node (node (node (lf 46732801187861) (lf 3424585) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126824) (lf 7449747535) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 121510599237829) (lf 17114734831)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 990912328639266970) (lf 68726792364093)) (node (lf 8560118009301034123400) (lf 1035945575865442498) (lf 14832836817) (lf 3244303)))) (node (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 62127843434569) (lf 15973843146)) (node (node (lf 14832607389) (lf 98966247473176) (lf 14832607389) (lf 14832607389)) (lf 8389107765) (lf 972895731106496662) (lf 1657386792662171728)) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 139103053766861) (lf 1720444884026638398))) (node (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 14698537163) (lf 1062977070777794724)) (node (node (lf 1261025489527668744) (lf 3457381) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973625493) (lf 5839151171) (lf 16175177957)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 1135011022027194524) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 1324114368627269666) (lf 138552827412566) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1026932878649893058) (lf 69825364418639) (lf 141304224751857))) (node (node (node (lf 12013723795) (lf 3391811) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064487963) (lf 51132995624981) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 12765561280206010400794) (lf 3080313)) (node (node (lf 101716705222823) (lf 139653412798566) (lf 101716705222823) (lf 101716705222823)) (lf 118210990497987) (lf 140202699612367) (lf 3383707))) (node (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 6375989319) (lf 136904835899561)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 132507192058031)) (node (node (lf 1351717) (lf 2080894) (lf 1351717) (lf 1351717)) (lf 97322144410151951708749891) (lf 68725718605909) (lf 1711436585126035516)) (node (lf 102816082665643) (lf 1477224663142154308) (lf 17248788641) (lf 3195157))))) (node (node (node (node (node (lf 548883) (lf 3424537) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 119310502125765) (lf 1153043565163249824)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 131953275011240) (lf 14027448519) (lf 136904835670185)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 4094124085) (lf 1761367) (lf 16040911023)) (node (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (lf 14161600707) (lf 68725718556701) (lf 141304224522429))) (node (node (node (lf 630813) (lf 3309863) (lf 630813) (lf 630813)) (lf 11611234469) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 118208171532435) (lf 3195229) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 16174948559) (lf 1941613)) (node (node (lf 6375612447) (lf 117657945423896) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 136903762043093) (lf 132507192107241)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 11953940565911115702338) (lf 16980353229) (lf 140203773386943))) (node (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 6241755211) (lf 1612349146651181094)) (node (node (lf 101715631349897) (lf 3178861) (lf 101715631349897) (lf 101715631349897)) (lf 846776247694688404) (lf 14698586323) (lf 15906676941)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 8523341871) (lf 16711884953) (lf 811091)) (node (node (lf 95668787273890) (lf 136354072559706) (lf 95668787273890) (lf 95668787273890)) (lf 47833655337027) (lf 14967070927) (lf 3162371))) (node (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 15906480325) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 175926021685280) (lf 122610245066955) (lf 140754200363224)) (node (node (lf 128105521160357) (lf 139654620758136) (lf 128105521160357) (lf 128105521160357)) (lf 127007486173379) (lf 17248805085) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 128107668906183) (lf 6913040483)) (node (node (lf 810733705035423890) (lf 3424597) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187603) (lf 14966972619) (lf 9150634525732254580904)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 10773132750418941878306) (lf 138550948364346) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 42336097181763) (lf 14832853205) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 117658348609682) (lf 3211615) (lf 117658348609682) (lf 117658348609682)) (lf 1387137825643986964) (lf 1080978823360118984) (lf 68727060930637)) (node (node (lf 4228112407) (lf 131951596797976) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 14564384921) (lf 141303419347177)) (node (node (lf 1026919682631049378) (lf 138552693194836) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 125907840311491) (lf 9298154428528259072156) (lf 1153061708313116862))) (node (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 7315529805) (lf 131407277777095)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 14430134467) (lf 139104396091621)) (node (node (lf 2214830105) (lf 139649252048936) (lf 2214830105) (lf 2214830105)) (lf 140200551866543) (lf 52233044189259) (lf 1728691)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 17114587351) (lf 3227907))) (node (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 5436465227) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 119311307530389) (lf 13503521126143398363182)) (node (node (lf 11208532131) (lf 1753174) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 999920078253867210) (lf 1153058409375531192)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 17248805073) (lf 3326221)))) (node (node (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 128106595131529) (lf 6913024035)) (node (node (lf 954862087519273109) (lf 3408215) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550840499) (lf 16040845519) (lf 16040960171)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 122609976533143) (lf 62129856946225)) (node (node (lf 99517145063587) (lf 125357748158536) (lf 99517145063587) (lf 99517145063587)) (lf 55530505150531) (lf 121510733455565) (lf 210015244632158))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (lf 15906349229) (lf 14698520779) (lf 129757943210148)) (node (node (lf 18143619751945) (lf 3375461) (lf 18143619751945) (lf 18143619751945)) (lf 103915996995749) (lf 5704933443) (lf 13429734148748914294828)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913260) (lf 14564368585) (lf 141303419314385)) (node (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 52232909938719) (lf 141304358969585))) (node (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 14027432139) (lf 130857454854310)) (node (node (lf 50031738740763) (lf 3375473) (lf 50031738740763) (lf 50031738740763)) (lf 136351858458776) (lf 8043744303020015894674) (lf 139104396091565)) (node (node (lf 10805813401) (lf 116560312827956) (lf 10805813401) (lf 10805813401)) (lf 139650796044446) (lf 52232909905947) (lf 3080313)) (node (node (lf 1333091880732491784) (lf 131956831289446) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 12027736546106405347394) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 10182836931263069331474) (lf 3457353) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 97318524526761) (lf 5302214727) (lf 132506789388489)) (node (node (lf 981886983952621714) (lf 3473785) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276699) (lf 119311307415701) (lf 16175194319)) (node (node (lf 12013854883) (lf 1966192) (lf 12013854883) (lf 12013854883)) (lf 5033746499) (lf 999919527894007962) (lf 208915598770268)) (node (lf 8560118009301034107016) (lf 1646665) (lf 17248788697) (lf 3260687)))) (node (node (node (node (lf 11275534473) (lf 3227941) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 1252017190694215698) (lf 3359067) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550824083) (lf 62127843418185) (lf 15973843114)) (node (node (lf 8117414157133615939732) (lf 1245208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107757) (lf 999917878962077846) (lf 1657386792662171696)) (node (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 55531042054213) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 14698504387) (lf 1892455)) (node (node (lf 101715094462613) (lf 3359079) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 5839151123) (lf 16980517101)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 119311307448473) (lf 8892402629997261095088)) (node (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (lf 1026937276696404162) (lf 69825364418591) (lf 17249050873))) (node (node (node (lf 14161207443) (lf 3457347) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 14027432133) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (lf 94902964506261946789871642) (lf 46734814781461) (lf 1957999)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 12765570287405265141786) (lf 141303956185305)) (node (node (lf 128105521160359) (lf 136355548954736) (lf 128105521160359) (lf 128105521160359)) (lf 127007083520195) (lf 140202699612319) (lf 3178761))) (node (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (lf 97318457409704) (lf 7449731143) (lf 128108474212521)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 990910679573217428) (lf 140203907735759)) (node (node (lf 29139809902627) (lf 109963645616186) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 51133398294557) (lf 1711436585126035516)) (node (lf 11745468587) (lf 1477220814650114056) (lf 17248755873) (lf 3227925))))) (node (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (lf 11745452195) (lf 128106595147973) (lf 1153043565163184288)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 14966989007) (lf 9150666052579048063176)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 4094124077) (lf 1540282755446358086) (lf 17114718415)) (node (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 14161633475) (lf 12839352759550854397980) (lf 140754468831452))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (lf 12684992683) (lf 50033081278531) (lf 13134568224772871192612)) (node (node (lf 86871620378770) (lf 3277149) (lf 86871620378770) (lf 86871620378770)) (lf 29140480991253) (lf 14027432137) (lf 68727060930661)) (node (node (lf 2080595991) (lf 119856968712216) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 119311441764505) (lf 132507192107217)) (node (node (lf 810742502202319010) (lf 126458065109076) (lf 810742502202319010) (lf 810742502202319010)) (lf 117111478853827) (lf 16980353181) (lf 140754603065566))) (node (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 7315497035) (lf 1612345298024710182)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 14295916739) (lf 15906676909)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341855) (lf 136903761928345) (lf 811059)) (node (node (lf 126455112851618) (lf 138553095848026) (lf 126455112851618) (lf 126455112851618)) (lf 56629748359235) (lf 17114587355) (lf 3187075))) (node (node (node (lf 29138736029715) (lf 3162439) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 15906611405) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (lf 11584834533905444192282) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 6644097059) (lf 1523770) (lf 6644097059) (lf 6644097059)) (lf 175926021586976) (lf 122610245066907) (lf 140754200363192)) (node (node (lf 101716705222793) (lf 139654889193596) (lf 101716705222793) (lf 101716705222793)) (lf 127008023044291) (lf 14967054545) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 128107132035269) (lf 6778806339)) (node (node (lf 954848893111279762) (lf 3473749) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840803) (lf 16040714443) (lf 9150666052579047833768)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 12617996332616565440534) (lf 9372026984762097385646)) (node (node (lf 10773348923201055662114) (lf 139650460008506) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 46734143692867) (lf 14832853197) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 13893214411) (lf 128108474179749)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 1728595) (lf 68727060930605)) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 136903762043081) (lf 132507057856721)) (node (node (lf 1026919682631073957) (lf 139652204838996) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125908377182403) (lf 1826911) (lf 140203706269886))) (node (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 6241755205) (lf 131407277777063)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 14430134419) (lf 132507057823949)) (node (node (lf 1297054836638056472) (lf 1474612) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 140200551866527) (lf 52233044189211) (lf 1720498)) (node (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 14967038111) (lf 3350935))) (node (node (node (lf 46731190542357) (lf 3375433) (lf 46731190542357) (lf 46731190542357)) (lf 7583703085) (lf 5436465223) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 121510330785989) (lf 13503584177088541343790)) (node (node (lf 11476967587) (lf 1785946) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 999920078253867162) (lf 1153058409375531192)) (node (lf 8560081976655523119240) (lf 1035945575462789314) (lf 14966988961) (lf 3162383)))) (node (node (node (node (lf 145138219417609) (lf 3293473) (lf 145138219417609) (lf 145138219417609)) (lf 3288703013) (lf 128107668971721) (lf 1876069)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 8781650092566125297862) (lf 15906463915)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 999917878962176198) (lf 62129856716849)) (node (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 139103053766869) (lf 210015244632126))) (node (node (node (lf 148439304618014) (lf 3162419) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 1261025489527685140) (lf 3391845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447589) (lf 5704933395) (lf 13429788193594314162220)) (node (node (lf 12819112095) (lf 1376296) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913244) (lf 16711885013) (lf 132506789224625)) (node (node (lf 56628003266595) (lf 131955757547606) (lf 56628003266595) (lf 56628003266595)) (lf 125908377247941) (lf 69825364451407) (lf 17249067257))) (node (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 3408241) (lf 50031738707987) (lf 50031738707987)) (lf 136351858360472) (lf 1744981) (lf 139104127590605)) (node (node (lf 88521290514584) (lf 117659824472116) (lf 88521290514584) (lf 88521290514584)) (lf 1144019321196232862) (lf 12765570287955625001034) (lf 3080313)) (node (node (lf 101716168335525) (lf 136354877866086) (lf 101716168335525) (lf 101716168335525)) (lf 12027736550504854519879) (lf 140202699612375) (lf 3514795))) (node (node (node (lf 10182981046451145187346) (lf 3490121) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849709) (lf 6375989323) (lf 132506789388457)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 121510330671253) (lf 16175194287)) (node (node (lf 12013887651) (lf 2031736) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 1810525) (lf 208915598770236)) (node (lf 1400875) (lf 44535120453701) (lf 14832836769) (lf 3293455)))) (node (node (node (node (lf 13423018121) (lf 3309861) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 3391835) (lf 87421443301523) (lf 87421443301523)) (lf 837768498751226002) (lf 1513254010252525640) (lf 130857723052202)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 8389107741) (lf 999917328870719638) (lf 13577312605488510795824)) (node (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 14832804045) (lf 1720444884026638398))) (node (node (node (lf 13825851550) (lf 3473717) (lf 13825851550) (lf 13825851550)) (lf 7449485359) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 119307280507029) (lf 3408231) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571364) (lf 6107586627) (lf 16175177933)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 136903762026649) (lf 9445818464107209818288)) (node (node (lf 127004935774371) (lf 125358956118106) (lf 127004935774371) (lf 127004935774371)) (lf 1026937276964839618) (lf 12913148743045081579550) (lf 17249050865))) (node (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 14832771277) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 3422855203) (lf 131953475846196) (lf 3422855203) (lf 3422855203)) (lf 4228259873) (lf 122610379350219) (lf 141303956185273)) (node (node (lf 101716705222821) (lf 138554572243056) (lf 101716705222821) (lf 101716705222821)) (lf 127007486189767) (lf 140202699579599) (lf 3211529))) (node (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328744) (lf 7449862223) (lf 136905372803273)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 972894631594852500) (lf 140203907735727)) (node (node (lf 55528088969251) (lf 116560715481146) (lf 55528088969251) (lf 55528088969251)) (lf 13624713411) (lf 68725718605901) (lf 1711436585126035516)) (node (lf 102815948431523) (lf 1477224663142154248) (lf 17248690337) (lf 3277077))))) (node (node (node (node (node (lf 141841429446674) (lf 3162395) (lf 141841429446674) (lf 141841429446674)) (lf 12550791339) (lf 110514274869385) (lf 1153043564894748832)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 16040730831) (lf 9150666052579048063144)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 1540282755446358038) (lf 17114718383)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (lf 945866985711370435) (lf 12839492372788972978204) (lf 140754468831420))) (node (node (node (lf 147339658756124) (lf 3457321) (lf 147339658756124) (lf 147339658756124)) (lf 15906218155) (lf 1486230763086635074) (lf 1603340847750348836)) (node (node (lf 117657945956498) (lf 3342685) (lf 117657945956498) (lf 117657945956498)) (lf 1387141674136125476) (lf 16174948557) (lf 62129722662989)) (node (node (lf 4228112411) (lf 125354526933016) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 14564384969) (lf 141303419363561)) (node (node (lf 1026915284316102818) (lf 131955623329876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 125907571876035) (lf 139103053717709) (lf 140754603065534))) (node (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 5436448837) (lf 1612349146650951718)) (node (node (lf 7969822186296669536392) (lf 3244397) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 14295916691) (lf 16980484301)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 9150562459341049888920) (lf 679987)) (node (node (lf 126455515512999) (lf 139652607492186) (lf 126455515512999) (lf 126455515512999)) (lf 47834058006599) (lf 14967070879) (lf 3195139))) (node (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 3422904355) (lf 1638472) (lf 3422904355) (lf 3422904355)) (lf 175925887369248) (lf 122610245001371) (lf 140754200232120)) (node (lf 128105521225897) (lf 127008023109831) (lf 17248805081) (lf 3260685)))) (node (node (node (node (lf 13020446866) (lf 3178785) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 114912455598217) (lf 6778806307)) (node (node (lf 954862087250813074) (lf 3490133) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959840787) (lf 14966972615) (lf 9150666052578913616040)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 122610110882003) (lf 1974385)) (node (node (lf 10773348927599370608674) (lf 116561655005256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 55530236715075) (lf 16980353243) (lf 2089087))) (node (node (node (lf 13691617436) (lf 3309867) (lf 13691617436) (lf 13691617436)) (lf 12684992677) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3342687) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136010772) (lf 5839167571) (lf 68726792429645)) (node (node (lf 6375858207) (lf 138548666662936) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 119311441666201) (lf 132507057856689)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 117111747322053) (lf 52232909938767) (lf 141304359002361))) (node (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 7315497029) (lf 131407143297191)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 101716906541208) (lf 14698569923) (lf 132507057823917)) (node (node (lf 10805829789) (lf 102266661453876) (lf 10805829789) (lf 10805829789)) (lf 105015844126878) (lf 51133398278171) (lf 2039929)) (node (node (lf 1333091880732508196) (lf 138553766936676) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 56630687948871) (lf 17114587343) (lf 3416479))) (node (node (node (lf 46732801155093) (lf 3408201) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 6376005711) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 121510330785941) (lf 16175194343)) (node (node (lf 12013838499) (lf 1867876) (lf 12013838499) (lf 12013838499)) (lf 5570601027) (lf 999920078253801626) (lf 2072701)) (node (lf 8560118005452542083208) (lf 1035945575865450695) (lf 17248805025) (lf 3211535)))) (node (node (node (node (lf 145140367032329) (lf 3178789) (lf 145140367032329) (lf 145140367032329)) (lf 4094042157) (lf 128107132035209) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3473751) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 1712209) (lf 16040681643)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 999917878962176150) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 131954818023496) (lf 99517413499043) (lf 99517413499043)) (lf 46734412161093) (lf 121510733455517) (lf 210015244501054))) (node (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 13893198019) (lf 129757741613220)) (node (node (lf 1261025489527685128) (lf 3424613) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916265447573) (lf 6107619411) (lf 13429788191944442740780)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 1135011022429847708) (lf 14564368537) (lf 9445818464107210014928)) (node (node (lf 1324083581899038754) (lf 136353804124246) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 954875284611965122) (lf 69825364451359) (lf 17249067249))) (node (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 14832738507) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 3441009) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 139650795946142) (lf 12765570287955625000986) (lf 3080313)) (node (node (lf 128104447402149) (lf 138553901154406) (lf 128104447402149) (lf 128104447402149)) (lf 12027736550504854511682) (lf 122610245099679) (lf 3547567))) (node (node (node (lf 10182981059645553156114) (lf 3539273) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849705) (lf 7449731147) (lf 136904835899593)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 990910679573217476) (lf 132507192058063)) (node (node (lf 801734203301724323) (lf 2064508) (lf 801734203301724323) (lf 801734203301724323)) (lf 6644359235) (lf 51133398294605) (lf 208915598639164)) (node (lf 1342097980676988962) (lf 44535120437257) (lf 17248788689) (lf 3326223)))) (node (node (node (node (lf 13423149193) (lf 3211559) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 118207768879251) (lf 3440987) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 1513271052884099148) (lf 15839346858)) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 14564384981) (lf 1657386792661942320)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 11953868503918762827842) (lf 16980353237) (lf 141304358887647))) (node (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 1679437) (lf 61029808136231)) (node (node (lf 101715631349911) (lf 3424615) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571348) (lf 6107586579) (lf 16175177901)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 16711885001) (lf 9445818464106941382832)) (node (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (lf 1026937276964864197) (lf 12913288357382577569822) (lf 17249018097))) (node (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 15906513101) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 1531274456545771588) (lf 62129856897103)) (node (node (lf 6644080675) (lf 136351522422836) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 121510733439179) (lf 141303956054201)) (node (node (lf 97318121808009) (lf 139654083887216) (lf 97318121808009) (lf 97318121808009)) (lf 127008023060679) (lf 140202699579551) (lf 3227913))) (node (node (node (lf 117108525670547) (lf 3440975) (lf 117108525670547) (lf 117108525670547)) (lf 131953275027628) (lf 100949364644900102929465414) (lf 136905372803241)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 855786745484361882) (lf 990909030104334484) (lf 17114718439)) (node (node (lf 55528357404707) (lf 117660227125306) (lf 55528357404707) (lf 55528357404707)) (lf 14161584323) (lf 68725718605853) (lf 141304224653533)) (node (lf 11611234467) (lf 1477224663142137864) (lf 1153043565163249872) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2441297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8610482fe97bf1a9430f4bdd80c60aa25edc5350ec52c8659082a697b313143a648ef8ea61a94477484192122104153490b92162f5e48688d297ab1c3434c4bd3810e032a5e8cb410eed2f3e4778752955f2abc47f4bcd8dba2c025e5c08105852f26168808705a92f1e0c38a56978b14c45a34bc3839a1c6a5e0c6a30c3d2efe1ef866b0a5a107a5dec52d0ed12eee03782aa977323c445f4bb7830e0a9c54d8a58976b22242704bb38aaa1e4c21186db0d312ec6449890111bd2ebe1808776943f287c5cb4bad830e0aba5d5c26f03a12ea637f87a6913312bc44c4ba7912223aa5d2c889172d226628387d58faa22625d1c26f0e352e8625784de973f13440774b9d8db61e925cdc3010f152e661648764972f12bc2704b95951218824f7c74913de1d5a42ac58f0f111f5e3eb885493e327c445b4b938732187a5c8c38f07860fea5c7c7bd0f0902d60a5806b01692e36003881f0f8f23ec3e34a0f941e00d25c5c21b042a0d9a5c4c06b05512b660378ad8970f0a1c18182a68fc31f8401348ef93e623ba5c2c4af170701bc2704b818736187a506caa50c3d1f163e28a0c96ff0f2c2824b7b8ea201bc5bd88f496fb241c5bdcaa709c12de618c877696ef01bc1544ad389922b4a5bac0350dd61fd445688d08f330d043cc487991f221e219ac37d08aa0ef2199c33500520cca5b9c4c30ad92dc602c80a496df117c22d863096db1be40e0865296d728f421e4b5387ce2d4a5b4c461076d2d9e32886570df2070a5b2c46107792d8e37c873e96c3004c05c4a1b8b36286a5afc5410c0d2d761ee865096b71bbc3284b598e82094439b4b57837607ba5aac7d10ea121ce46d887296a71bdc3284b518d4618c25a7c2930e992d361d98500969708bc0174b498dba2ce25a3c2cb0ecd2d16165876496871dcc5a0ca9111f92ac6298876894831b7455848398de229023e7c7cf1072297a59fca6b0a0922564788894943f287c2824891921a2242529c2cb14a52cf652e88b2942328444514b3b8d761e1259cc3cb0c812cde3518b3583ea1a6a599c4c30e992cc60d08675165f1ae43194b0588de2c12454c8f911511fde45787cd806a1f343fb4b2d861e0b7a57fc4c915fd2cae1bd83ea96530c9c3c54b2781da0bfa592c6cd005d2c8e3738792904b23c44124b2196361dda3ecc90b0fb222cc3114b1f954a296258ec3b30c612bf63688afc963727c441d4b1993e2222a58bc6dd162b182c3204b138c161912588c60b0dba190a587c5dd0e121e92586c3df0ca12c2e12c803c96130f043204b079606213a3eac7d511ea1d52582c4710f252c0e480883896032aac3c94aff8b82145a45ac90111692bf6369802e900b22c44024afb8dba1e5257ccaf10ea52bde33e876295eb0f7c28d4af3875e13da3e8c7d111dd201e47c880695e323bc478885095df1a0c54e4aed82860d5a575c79708fa1e52574c29305f11fbe01a80d90fde202647d880895cf1a9452b4ae58eaa2a4c3cb4ae38a0a11ec3c94ae18dc61e4a413c32705f11f4e41383610fa6214a56fc5cf15bb1c143d24adb876a00ba56cc4af09c52b5e184877695ab1f4c4134ad38ba610e42b94ad1875213da567c6d7005d2b362d6879295971d5c564c777158f23b4562c90111fd2b0e54888369583148c3b44abf8b96145a55bc4c3156d2af653282a695771bc43d24ab9887615ca55bc58b0ad921063eb8840956b14a45304ab389c62226557888895631f644858794955f1f3c556c8ed0ea92aae549875495531d5c476890110720aaa553c7d5111d2a9627188b99172236c4464aa3911e2a86458883e953f24044444a9d85921da254dca2710792a6636e8a978eb22a563ca8a9391d62a46486890a951f0f0432b4a8d94ba23aa545c623151328dc3ab4a8791de23c446b4a858baa1472541c3c90c812a06305862294ff21cc46d88f2904323a44104a7d86060b7253dc6ef0ca529e616e88438fb2210a53bc7d914eb23ac3ab4a738cbe1d8a43ac7d510e929c6360878694df14e43b14a6d879e141423e864094d72254478891094d30f7c32b486991d221a23e4c0350f921fba533c4b70b5e0f3c28247c98f9220ac0fb4a658eae28d651a883894c71994530c7bf0ec5297e143830f054d297648688ba94b711840174a598736188a52bc60b0c4129563da8a538a861d9a51ec4571479294626085230a2d293e31a863308c61b3c0174a4d8c6a18cc23183b6949712445214a4984121a82523c1bd0cda195a522c6ef0d41290e12e803c94831ecc3d24a3f88b215c251ec4590f0928ee3a582ed0ad928e60fc82fa946f22d451ac90111d9230646d88c094670a9c518c1790c6d28be02c874c945b0d342ef87ac9457131c3a64a2981da15b2513c7d3117128961cd84de943f287c4484a2385e21d32510c06909c1287e3ec8886943b18dc31886790349280e00381891405286e2cc802e94330cac5004a178d361a841198a1588b200ba509c25902ed284647d8810941f1fbc3f1c0270f921f8a506c7c3000d282e21d869e941301a4503c071140b001c501c0270f8623e43f04a018d921b1c01749ff887217642b549fd8d4a27ee18c877493f30f7c28a49f7800e00d43e388fb0fdd27d63f7803493e71dcc4f8c7d1120527be46e890d11d527b61be869893d706f432b49e9875a13f24f3c1930581) (ReplayFast.packedGroup 6 0x3626a2c82b13e9350e35c8d3c9a831b1431b4d3f80260ffa69ec65d0c6534ee36089d09a73061c5328c369a6f061c3134d3593ba1b744eb4d3384861fba630c7890f0a31842b64d2f9a5e0b7a698c57719d934be42489149a5b1b0431b430b850e0c2a26dc2ab0e86136c3114d2b896612d43e244bf897e001a694c6b51a4f009c4654d258a461d8a691c4bd113534860d981b113ed347e29284f69a3b18d43188d1b8462069268cc9471a12276a185c30b1a2f060c1534d1583a607440ac81b89a231b046888d1398aa1e12688c6d70f0e08bc11286370d361a7c1d6848d16d5343e1c481790c6934360e1800d02d62932685c7d71229342613783609a0f1fec4054d05921e1e4a681c49107d1340632f865099ff13141d6838699fb099438f4cfb86920d1c5074cf994ca237a67bc6650ec933d606a8a0499e719ac3b14cf1906e237a677c287113533a667480d699db0e7426f4ceb8c16226a674c80913e9339e3aa88eb1522333246fc30311bd33960fd869c99c708246334ce18026074a66fcb25005e33761da863699b7095c12d817699b3070432d4cd78412326c34d4cd599361a62669c03b09161a84462820a99a3199c3284ccf92ca33361a08796999704f40774cc98e4e1cac34c4cc7852a1d32662c2bf058a0a540d34cc392de23a44a64cc189fa045c27b4a2b852e28aa473c59311cd32f6110869a91cb002414b88e4982b2de43b986a512b12436329865b08161a3a480cb1b0ee923ee34c88c50db123e634d8637116305b445848f18d3618cc0ba88b091d3061c52f48e78aba165c462802e91cb020416082bf045e069a471c53911c319ac3b448df850e061c15348dd88760e1a46dc539119f19dc3b448c58d32089c35048b184460692456c9ed076a3052451c18514ad212e1258cbc804f212c0134035915a00d240ac8ad10291f9e46787e68f97233c3e5400791d2001a40dc8e910351fee47487fa8fbf23a43ef48a191f6231244ec8fb114521ee47d887a905723ec415481991f620623fcc8fb0ff10a4647c8290905323e4414483591e220d244dc90111bd1fae48087ea90ff240444e4845920221123fac90d0fe9215e486889a9093215c424485b916222821bcc8db06f11d26473874890b323943a4483591c21d223fac8dd0e911fce471874888ff21fc23f437990b60de23f5c85906f10a4641a8290806b1fd401a47e78fe600d2013c7eb004d1f963f280268f971f9c01340078f96001a59ec60b16792a363058a8c8ed70b343b543538cc20d4a413c293104d32fe33c87688f87182c3088613000e06343e188f9102d32f6110827e997700b419c4cb9887215aa65bc4390d3d32d61f3865a99671ce4243874099630fd438c4caf88721c0434c4cad8032107a655c4c90a2932866508754995316b43004ca78032032a547c1af151d3296153883b91e220ea651c6c30d3211543184ca191fe23b264fc13d05f1327625b899e99371af435f802e993328043c34c9784020bda64ac1030eed1fb63f6803499270f2c5eb4c918b961ea21d1c3fd07fe0dac1d14c8f86421dda646c06b06420aa2645c10305511fa601388ad0fd132262d88c87896e1412642c7430c3d320e3a582f899031a8c31b4c7f8e72117c39f47c78f8e001a430c8e910c131f610382f690bf23ec42f476b8d0615143b54c7b82e605c417b4c7992161c6a47fc90111fe1dd263bc6ff0f5931d610482f698e70f6428c4c6f87b214525ebcc6f0c8122ee5eb88ba98e312dc4d04c6f8e861422636c71b0eea31ae56288d498d30ec43184c6785fe0bdc0858a1698cb1a8c34d4b258d9e2c92432c8f910c9318e31086270c1a0e7a630c56b0466317e0858c5d947a00ba1a9c3dd0cad0d461a9803706a12e9e1e58751174e142a62dc5bb0f2d31663a28c290f2922fe45f88f112221e5262bc26f06820d8262ac5a90b4e00ba629c5a30b4a00ba628c46d0a09313e015802d06612a363a98a8d0c89313616082bd022a0232625c67f1731237e46f87489893065431946fd8dfa0d2c3d34c4784ee1bf439f4c458962289257bc52d15ed310e264856c9883172c3d24c3f850e259261ec4c10a4613ea54dc18715362f1a61dc13f0a391fb647c87ec95372a6c1534b3d8c822cf430f4bb18e922ec428248cd91f2233261cc183062a0a241534801806a026c3f988cf100130de14382a69173137c45c86228f671ecc3b14c3584de1c82619c57515ad30c615c8634985f09bc38f4c2d8abe1d324f9c6a513e5222e478888a93e70e6c26f89f3111522de47888b6900723c44014c299852244a615c90310e323c44384be58a422f92614c8c10c81309e3db8aba984b01740774c2389921d32610c60b0d4a2e0260fc6db0d3530761cd84e698370cec1b24c198a0a1904460889694ef29dc45d4c17853a1d3260ac43d0d31304e377873a982306f43294c0f920223fc5bc4ac986022b22606c65f0ca5302e5578ad698131f542824c0787ca145246cc8db11b130163dd876298070a5c3a64c018ce62c725ffc4c10a292a860d086630c69223e4478aa105512ff61a0879497f70e6c5fcc88909bd2fde1e58b1497eb1b741e58bf3967e1e4a5f8c32714e1134e004800d09a52fbe33186308fe31fc401a4bed879614225f5c65d0c612fa637f87a497cf0dcc2134be5898227e25f1caaf16f1)) (q (ReplayFast.packedGroup 6 0x2e241a0830f050e2de46d285830b0230ac41b8b771a5e24b42dd852b136d1f261a08d83061e0a1c68c85b50b6e353c48188fd1076210c5488a5f06160b7471e817b0f91353e2db85b5061e0a1c5bc8e190a9a15f42bf82df0fc621244fa89151c7934666c18b89061e0a1c4e18d19120623f441d8c2b055226a403187f69a33360c5c48da51856213468c4d2f861e0a1c6a78d871a5e38f2615c30f050e210c54882df1c7a2bac0948d8497130c3c143875311da23ac5628b03108a2a445bc87751c320a9c71e86a30d5605ec5c48c1f85ba307c3ca4b8999160a1c18787e11b2a20a42a68d7c87171fc418785330a6e266449680651712001c355849b07161dd46158d3e9b070c3c4ed8d390eaa360c4768ac516062de43ba8c8b1ca711446f5c7e91bd5026e25780690135393e2be857f19f5393647e88570aa9391642489089a93352449a4e2784ce0d826afc7bb0b3e14043048603090a116c3b1840d095535266af82871c8a35244ee83410606389a6a4c28712e639342a185350a5235244cf8923060637845838b769c9b25cc3dd85ad05ae39347278b031ca3213c6f04e4f8f76393c2db85b506160a1c1a083031bbe30dc427884d02f6211454882dd1c7a1f22727ce210682377c539884d148226fa6a4c2870b7616e42d883410606377c428884f109a20ec4228a91186e0aa418582df1c7a05ec07b8d489c9b163c30187850f12044411983309c9730f427e859d1c931014723c37b07711fde261858b09f516f63fb85bc9c8b342c4b94e33870212241f44e1d9772225470e4e259546138a6afc2871c4a25244a3894506820c0c55587971c7a1e5457586db1c662504360869b03ea0b746af87529c670c0c143875311da2c0c4228b8705ba0b7c0c081891c65390e440849c9c8317342e4803c9c4b0a1c7124e279c4e377a71fca270fe538f61a38e3b8dca1e52567c6d5159d38e608786089c6f167c71ac4c109f538c624e8e29804e2212712ce2d1c4a38c41a08e289c6704a43e44e318ea623dc717c7d71bc1389614389db06820c0c3a988ed11d62c0c7124e2d9c5a342e1a08ddf1a161e5a716cce713b538ae21984aa9c5334641818e2790a2213c426883b1c4b2114548830b186e37ce16f8df305b9388e3eb8dde9c43237c4de4e1f8a66162c2618d9093f3149c4fc4d198606346270ec3cb1c3719043a185049c330c4470bc6ad0ee92f0e58886a51786295a0e8c23d048e074270ac21d0ee9026e04d85069c2715d45cd4e118c2606c43214e0f89ee38361be84550771382e42f87e3030a318a704c56d1c0f372427f4d5d82f23572702c4b109bd37be0318d9c87870f0c6f74e0380c613fa700c60b13b137fe29284fa9bfb130c2ca84fa9b9b37340a64dfb901a20bc505869f086636a40bc82ad00d2136406c8835006237e60b481f69b470a1c2ba854d187a0b7c0318da29bef20ec1544df58a8a233a6cac7e9105e0c3c1438d949be72bac3ca817b0252090c3e44da98c6618dc33b83b696372c6c5bc4d9594be36a46ca4c298dce0f246148b229be30ecc27e4def897214126f6c26b0d5a1c6a6f5c8c90d6537a632f87689bcf12bc2824de58cd62c32470c54511c1378e29689f897132e2418587e29bc30d046efc3031a11377630588349bb7010c1724dcf9b9e15aa6ecc6b90c61375e31b8dd591621a7a6e9c8b10c65110e2ab84430ab5374600983fa9b9f04f42b84dcd8fce204a6ddc0131b75372e21186989b930424028808a99170a1c6454d959b2a0b8a6e3c661161934ce14382a905be0b7403481291a653716360878a99170c346454dc388a21f8a6e0c30305bd2e26143830d171136fe188877504260b7267ec6e519f936f61a4834713e936ee582847b07f936e635888a29b6f01fc08d4db585ba0b8414780d891e323c43a64db3958a2b5a6d8c4c109f936be4d286dd134d0496092804701b136b60b7874c9b5704ac09080b69b53049c6c34da7848207da6d2c287061e2de43ba845114f2229407c810305be368e1548da19076211a452c5850f9622926cfc1031b3b29941544a79850e29e26cdc15b042207da6ccc9f10ee9365e02084bb0a0d36560bd81f69b270ecc31c4d499a9227d26c8c3b309ed363e61b830b1b1b05ec5024d8b8976011c2834d89875a13da6c3c28706160aa43e58043101a03625eecbdd09f5360e532830a9a9f0a1c1878d8515d62444487883b158a21146a7830b16f20b7c2c08d83100e1f826c2c287061e1f9c3f6880d1b0a2de43ba85810b061f8453cc30b042629e441b4d85850e240c47e883b1086360c16f4c1f83ea307a6c1c2871a9e0aa403480d8944312d45104d8191821fca571c5b915c535fe23d8504967f16e459f8b229afb07dc17143918fda0e444fa4d7b873a283a6bcc95d0dba256a6bbc7890f0e1b5c50d4d758cce2c321c8c7e107221f1a6b9c60f0c1a1f1a6b8c4b3096a1f1a6b7c171041535b636086329aaf15146ab4d6b895e26ea6b4c88f172d359e29783df0a3135961cd84df0e8629626b1c23d048e073a1b8c3711135358606682de872312cc1c884de9abf1f444234d5d871218da6adc39b0c4d35662968cf29aaf19dc3b14d558d821e126a9c1ff0d35354625785069a9f0a1c1868d4d80e20aa26a5c01303a1346e31a863102d6346a6a4c809105607dc1718d478086) (q (ReplayFast.packedGroup 6 0x3c2e38285d90f593c2609081230f2d3c1e37f865a9e0b1eb439387a89e0709bc18c8c6c9e030d843ba8eff958a213a77ec28b11353be61228ef89df7058c0ac82a69df308e41b04ef78602328277ac38d14093a261cd8e8917013bce3788ef18f6e1e9a38bc71706cd3bbe2c78b3a9ddb0c9c1614eeb8aea17fa774c5790eed3b9e258857909c1345e18a8d169dcb0c541538ee3842a0d8232cc1bf0cb136c62928db09dc3206c0c64edf88f21902607cc0f109d3b7610386a09db709741ab4ed9840e0d2c17f4ed786320d826c6c1831b19353618b8d4c9dab16e41e385049da719b43b44ed18f2e2bac2de4ecf86322e22766c67f059d3b2e3b387630cf20b3a764cb1b05513b1e4818b789c4b061c7124ec58386196a761c6af1a6e3b0622687729d7f010c06b4e17863e385a75ec4c309fd3aee2c087729d7308fc3f64aa389622a8a75bc5db0ad52a8e0378aa284fb094413e4eb589621382759c7b10f493ac6223844917413abe756836301fe03ec5cb4ead820a04045cb4eab8a5e145a53cc5b914f13aa62e287a89d4f0c243ba4ea580d20aa2751c2070d353a8612a86a09d3b2b1474e87729d3f186c27144dd89ba0aaa74eca9f1136185c26f4e9b830e2e5274ccaf906c53a5e695881703153a56306860f0f893a4e0f781f3049a09fa748c5290ec538961cd8a5905561d0c712488f911e139a747c2cd0ecd3a3613781ce9d171b74636477d958a0c643be4e898e86138a743c6050eb61802480c90105513a1648187749d07031c0a880aa9d03194473fc6570e06070a73ec6450132348273dc39d072a28125cecb9d0c8d38d628f8e349cf31b14361802e9cef0b2c73ac087057d39ce18082c29ce319f421043838706120c1f84e6f879a0f3c4fb4e6d865a0cbc0174a5b8f0e1e14196832f14b539ae3c387850c6604645a54e6986520cac62a802f08c61e12733c0e50ae13996257806f111e138a731c37b07e1398625486089cbf0be411282fe9cbb1c6454387529cb704c43004e59834218ca72bc319030e38b2235c6a504de243c4898ac511b211ac3904e55916a2352705c49d1c16220a71fc31d02960d9a235c6a50eea0c6c18e83090ee638bc224803308d611b4238846f114a1f845d184b7100e235c46a889510fe156c06b80470a1938be3ba8773063a0c6c2248e309c5b22dc41d8dfb8c4237ce3a282a69abf167c3c287890466357c017845f1bc317fc304813702a9357e08881151abd32c671f861e9787183c14488349407060450148bb863e1ac43ba43f58c1e0a2444d43998d4a182c36e83f50f2a0e6432088bd17722b1446b877506b21c6a1ccc6dd07ea1e5445d87930c161a941cc88d711aa22dc5628a570c3e1dcc3ba844d020a086c6e943998dba0fd43c9847907321e5445d812f0c161a9438c87ed11022f0c30f8a27120a1dcc224849c978711e4223849c87eb1b7430586a51222243c48988b717722b1446c8a570c3e2c445e187730eea086c0ac844d020a1fa440e89fb03150e6636e860b0d4a0e643c98911122622dc46c8cb10c3d0e661fa86dd0c161a9446b88d511a622dc5628a9114ae187c3b987750f2a086c1cc81051176374e3f18da287eb1b7430586a50e321c6c24d83f50c3e22cc5138a91120a1e543b987751176368c08282170fc522ee36e86a5048a08ec58888bb0e352a8e187857905522a8c2704da5827202926d1c4791b2b04bc4fa4d8780ca0a2c1544d85863220ec45b82af054e01ac03287450512188431186af0d620e3c5024d8389f613f408c8ada9afb16d45914d4f8a32123c5954b2f8ce62cba5f5c3b517d535262d889b09a5f12c42ab4d19809e022a685c7bd0f1123c66a4838b128a0d044784bf39b360b72478c30f050e23c45f989471a161e5c71e879515d61b6c36e89431a320c3c3ba86a30d4a250434d865f1ba5342e26a830f050e2444487883b158a21145bc87751c320b7416f85790b02160c35186a503ea24fc3e587e91bf625025f9c8f115ca2abc187828716f238642c085830fc62d54423891105be38f4575812913e92e260378d9c946b28d415448f1861e0a1c49d8bf3128e2e24685890f1c7a1e5457586db0dba250c4788d19920623f441d884305ba0b7c0948035105e366c52f48f1861e1dd46a786a30d4a24fc4a084c30cbe23c25c4c30f050e2e243cb4bf397e61e5c6858aac97e70c3c1438b899222243c41d8ac5108a2de43ba8e1905ba0b7c35586a501f21fa4452881d0a9e20d40b4818d054d29e637183c717e51f260af818c871735241c587c914f20d045c44d0b861e0a1c562884516f21dd470c8d4f05be1aac615c0f911492e266858b89185621346f04c2b96f215e46154b899712342e71789089713353c6d24a798f920d045c4830f050e342c187828716f21dd42c0858314f21fa43f188c90d6623a441b884315220b7416f879515d604a412189f497130c3c1438b891a17240c47e883b10862a4452f830b1be52e264d3830f16f236942d88da313691f26685830f050e0d043cb8911121e2b144228b790eea36fc16f80f908a21fa4464883b11d21aca1c5cd491c5a360c3e4838b17120d0418782870b62353c4db89030a56147c41d892d16ee26a21c5cb8906820c3c1438d19120623f441d8843152230ac52f82a905be38f457589a902f604a41c589f49a33) (ReplayFast.packedGroup 6 0xee284ec59d0b4200ba84dc5930ae1426634f869904ae082a84bc255041542562cc859b1cda3262849cf690f0942461d98d910c6218d46608465211f08c4017508d89120e0421e508b886600bc2c880df0ad94226336865294d319bc5345087832a336a842c299001d420e38587aca103180c3028527095540fe09c903e8e63180c3988600a0ff15cc83ec2f50d3d41ee3058b80a0f3043c0aa507784ba095434d50758cba194a839c39b07f141c63308652a0df039417e506d84021a6a835c0191f3941a63708e6ea0cf0c6c13683609d7f15642aa81291d7d41962e786fb0f49028e051800ea0c7240c4458ba0a0c304fc0304e638d46125c39b41e59cc6079400d4ca7859a329a4f9c4af13e5027604e800ea0bf12ac2ff505d8732257282dc22104f5012e02580d6a0b32ff45a08ea6a0af06f40f750558a521452829c16703ed41462dd879702561432827c94f209b3a9c825cb41199941265628ea6a08f0e6c59ec3cb167941164c18187126d330e6618934a08704fc1a75041930e1a944c1503f80ae03ba81ac7a9206a1e9281ec95d12a6256c6108950a077182c30f487190e20fe281cc5dd15b940de20e841f08b60ef281ac13f14953e4612d803c8717072c1c54f63821200ba04dc06f013523c614f88f0885710ac7c84aa3850e2a8a5f5c6cd17d5334e2498cd29c6f1be47b14df98a3e38da109c2131bf135be1298d6e9fe312247f84f4382da3d0a6d2c0571b4940ce4f9896696bb2d7401e5031834a18da502c61114093136004819b189940be14c874ca05b13043a6502b953e2e82814c0650555409e1c2843ca04b0024045502391621a6a3bec77d11d940861878900a03f1d54476901d958a27ea80dc08720330b1c16048418632210280bc30f0ee940561848ca0a0270b343b4501185361d32807c1730e9940360b981c8961305b40d3441b9612106a805c06305894026104869a9d0b021c1614a8589922a1272bc3191cae3a12642ca9f116a3212803c0090121401645a8b031bf508ee1b18367047609c2642cc8509bd400e30781590c412e365c681b6a0031ba43ca82451fe92b2656487509fff22d430f4ffd8016022a731ce711cc6107a7fdc39d17f13fe610c821f06cd3fde10b82709feb182c3214ff38d521f827f8c38107d53fbe3518a309fdb03fc1b14feb896e16c45bf4fe98afe15f43f14fe78f2e04ac2834fe5863a3f8e2c187769fc31f5c1b34fdf8b020e5c26f4fdd902605341b24f5384ce3d4a7edc6ad04da1c6a444c88917413f6674e83a09faf19945ad4fd5899e1d327e9c31b0d5a32827e8c06f055d3f3e04c85bb0a0d35fe23e8d7e95c722445488ae2945313445144fcd83360b0a7e5c3430dd21e527cdc911121e222c5628f9b09bd2d461c48b5096332c647734fc98af238127e3ca3b0e993f162bc8bce9f8709bc6704fc186360d827dfc46f08fa1c627dec17914ad3a7e74f8bba9f7710ec2b54fb984de0d9a7dbc4d30e993ed6407814c9f670e6c5454fb184320d827d7c6a30e261e2c18083609f5b1aec5c74fab81da0bf264acb03158a0c8464a82ae9f4b1a947d24fa98af21dca77fceff06c53e9e07685709f4b187c517ca27120a1dca02dc05b145d3e8e5488ae09f4313146c44f9f87d219427cec0cb0192013c0554f9b87122d443b94f99810e13ea7cbc41f1cc610827cac0351f27208c0db4f918d860eac34c8491070d3e3e1498f8d861225927adc6631eb53e2e48a8f898fae0d827c3c11716d2002c0464f8584121a7a7bec2c1057a04547be4f8385260af47c0c323064a00ba7bfc29505820af43198635022a118c7bec233005d284e34882311426319a7bdc2991ef30a6c0074e3b847638ea7bbc66d153939f63b987770d560c4c3f0450b94ba224470d85050a161b9c3a184b9097639f270dca5d1122386a7bac2c90596006a7b9c6190d653dc6260852309ed3dbe26884cf001d12fe2328119005d12f625e84be9edb21fc2aa8d2f0f2e11dc093804301ee09243f387f113ea20340038d7301ae0a3444d4f6b9ed616946298afd06521e1a674c55b0aaa049c07c8ce89ed71e243c2832b15f93da6500832f0f113d9e45b883b1be6188a7b2c4a90a6617fa7b1c6691ec306fc3294b938d5e2e4a7afc14101493d763ca8aeb1e1208f44fa4f5b8cd21b627acc6191be50e0e21083830839023e02a808e9eaf10445b44f55873628327a9c26d141d3d4608c810d05f53d3e23183b89e9b16c43c94f4b88aa10f27a4c10b01dd3d1e112869e9e8b167c5c74f438446082a7a0c10d01e136562378d949e7f1ec43c44f3d857e0b0c16481a69e7716ec1a2879a9e731ec43c24a03873a0e5450141cf8c163ccc0be8f35039d3cde28484790a0d05f652b88a302f9073e69089f5039e08643f14f358366358c3214f33830a05f60be8a049e63060414482aa9e5f19f47934cf38a7e33ca552c06f154917b62f6841a9e5b19fc5304b1b9636297a795c7031d453ca609c80f0954b0e6c5528e249e4f14fc3b14f25862a06241574f23813216cc6a84f21888a10a278fc3cb0736374254dc303050e2a6a78ec5b70f2d01ae190806b055d3c6e2dc8b229e2f12dc78b4e25830e38943a28a589e330e3c30686229e2f16c42834b05960a127a78ac5350f6a1d9a789c345141d3c462d887969e1f15ac786c4930d31)))) (q (q (ReplayFast.packedGroup 6 0x44ba1aac3550ae5305e7368c1699a7268c44489cc86ab043409d80ee85e70d54669907d20ee47141d6918f05e646e40074a238e1a288c34d51c5a0fa41dc6698355238a050c8dc91d123ab0e9c00751d1a38a050c83b91b323a1474e7dd91cb9452003a8e4cf81058541f68e4918f19a6472c83b91b906aa41f41d2800ea0fb130c706907d0ae1472e8e48cd305e72dcc1798b32a393334c1aa833523163e9c8e491cb23a31a648e7c4930079473633e866b0e19472e12e89ed001d472683e856e99a741dc1aa91c519a6471e0a1803ca38b41dc1aa8fbb238632e40074af18eb22bc46844cb989a232e401e51c38276470600784d10ad946ee8d991bb076d46fe261856b0ada38348c3841109f546f64c489e312be33341438df7122128d64c689630ea20a1c51a519b939a278c4f0919b13a946ee0169098a37300f42458fa789a23e9a5e5c297179546de28e85150a6236928dac753232326244f19191128d46ce22a837d076d46c64c589e512920e2c4b051af9312257c14382dea35b25fc47889549b830a1c6e04ecf935a26344b1893113c60a1c76751ab80760d3a822d045129d46a6040800ea34f17942f3873ca34b0dec1f451a3858e0afa762c66d1d894686085903ea30f01448c3519f920a3a9a8cec9f11d4d466e1cc89daa333103422d83bea2e700ac016833686ab0d548b9918f20ee00f28c7c14302762dca8b9c355001a45cc8c7862d2326465c01e80eb028615bc2198209076e1a6c33086730e19465e14c8259232b080c0bb5193869646261a6803ca2e70d548c4840d082241dc8b9803ca3230e2c4af518f86aa0cd48c5803d231b097434c5189801a0eec1db862d005611548c4918b828604ec2b75189801200f458580ef04aa15c43a5817686ab0d5426184390d3244b42b55187821203ba786c48b1e192cb61438b2ca01f403c32d435588720d528c0c943130a377c4ad5179934e12bc4da4355a2f200e401d918106a946164bf84af12f9460e20884050a2946068bc8039001a00242ec917f01de00ac1db8405081a1c1424a517f8bb215ba878c2c921e145f64e983cb132d45ee0e38176a2f310e47c25177857a0b0c163808ca2eb0cac01751738b8e04d4300517188b60eda8b7d0cf1b2145b622488a4a2d7039408a82fca2d30a4c34d86bd193641be7c0906ea2cf09641ab51658272015c055487593ae15e44df4859879612bc1fc887510b1458e0658cbf003d29de53b8ff4a2c30a6c17f4fbb899e3eea369c32d0da61e1a776c2931dd937be6f784fea2bf16546aa515d8e7a1cdc12582210cea09ea8adcba109be12c44d75159955e27f25afc4a916bd455e33a90b4a2ab14cc8a1515397fe25aa8a8d1090e99453e328865b0cc6070a8a6c663229706545264525a19e14947cc5149833a0b128a3c0a1007936c60438db099eb198c32940cf819e33d28a2c02711961ada8a1c66121214506419823aa27f13f4660808aa27b179c2f184f6a277173c759513988761a6289bc3e5001d44d618c8362a2670f9432d513189561822897c24f0e7944b62498143148544ae3818701007944a637b86f90079449e39f8737045a09ea892c81b0fc9448e21d90989f1309bc7c48908a24309bc636511f87ce00f288ec11102a9446e2ee87050f59446601783b509ed4456015810f2229445e0888119222b12ac300511389060fa2888c537213a13ea887c19b0581422e2e3908aa21b1bd413b873aa21705cc0b781eca2130a5c14a800ea20f12bc5d851058af21562880d1010ad9440e2618b73220315ac0728433005d370e18c88511206244476b836313f62de410c8f5d01fe370a87fc6a1118a35ba87ec4d1001d2d165a28b470a8a1a22583c361160e0a9a87dc52317fd325e1948c969e7f167c79f50f98f62324287bc7870f0a169c73650f5832a18d2879c9b50dba26ca59acb3505b943c60c982bc8da31e243c286d11cd9340e3298d030cad43be0cd86369fd30c241a08ad71d4e0d8c1b0857d0afe3ec43f18f5c9c9f23b44758ac5152238f47f48e4f0dc616d43c94e4f8692386472787ed1cf93fa64758a911c7a23b45628e190f2e2bac2db87ed13ea3fa473e50ed8e0e00f2875c205007943a62cf8f38a1cf29945c34f458d763d12872c65b0ca619841f450e38e161e9a66ed0e3065a0cbc66e50e38e960b0c86f84ef159e1e2a399c7330c05438601d8356a1bf1d2c04482c2a1bb1e2c86dc32b21b30ca40174cdd805e2b3c66e50d794921a6c50c823308b21b6286ac209001d434e15e8bc905853dae3de8f6aa1a308240bb50cf898225aa866c3cb1761432e3ca8aeb16e93ec610f8fb09dc7086c77150c994021e2a863c6f3218b1bd401e50c38de600f27a0c2fd05ee04ec7a050c1895e27ba85fc18914ae087c15350bd8cce1bdc1ee86548b2f165c2c9802ea177021c08881131cea1d2c27d50b9821603c285bc231058530e63e38c390fc542d60d08e590c6a118c7be445d8c06181c22e84aaa167172c64887a5069a292c28a851b099a029257bc7bf15ed42c65558f10a15f08cc11882c48ff31fe440850ad94021a6a297c5150a3a14bc05250ab86560ca4174802f143610cc2b750a998d61c62853c4c90ae62a142b590a5821a40fa851d0a10a2e1304266808ca143013c0524c9f8286327a55fc529157d427e27d84ff0a66) (ReplayFast.packedGroup 6 0x15aa502c2dd024e036234bc01d05a607a2140cf39011618b430a82e7071215249048037023a176c7828c771d6e12b43a584c3099213443d6800f0db6055c8fc8411081a19ec1d8860105021a5c0a3814f02a205dc01781af041a08d41808a0513c227744a4875104de3f8447b4a059a4e251c4ea89a913b624b41378c6d06ce1aac428884f11162ee456284e30c863f940338a049a4f1d4447b87d7245a349c49b8fb9130d349e3a888f70fae23cc46088ed108a2b14650877708a2349c6a392450c86191c3a283cf05c60b7c6d382411a8949167dc89429b4f0b8c6d382de9a8f03e445287e11566201c6a34d27934e1acc91e8d26a45b24f47dc89b4a3f3022c3168389076e1a348d9802b22e6072c34f856f22ee07d4066897523ee1d544768845245a47e44c5522d91e6230446c88ed108a2c0c8fb8969156648b44b991f912f6253c4c28b3900d20c647ed87c31be548b64bf91ff12a91a5e34b81ff0ade037c0174eb7a412176c2b680df1d6e1154017820d1e0a04c42a49151245a13544bb89750ea223b45628b0312ca0c24650877712e61aac4528c8b129948b692291b29e0b176c7825209a4121714916521f807a038c90f802ea45b130c4ff8b730e9a0174916803ca48f259c921cb7f12e14826045862d05ce171490484d10f5a490c923856f091a00f2923c0ef0056041c1db92458822103430052098b8a15ac2b691b30822103430081072411490e3a58cdb1edd4906071800ea37b01bc559509ba36628d690c803c8117022c8e78a35098613441de83bb23320cd40158411213646f291fd125031548f6559810317f148ce1378940a37b28d426183bd005a00ac19a84d10116473c34c869f17be426272dc03d19b2003a51ac08b239e28d46e78e0d082210342e38e5b0ad928d604591cf246648f43c58785237e0c042f385ad0fee018c9018115086600bc7368225215a1b6c8de8b01146948f6919808b239e0cd42b585ad247725d453a9239952248d64b28ccd12f1022e04584c309a22d941de83bb23320cd4015802d08221a6434f9099242f2f7c84dc5c7242d2f7e07790eb092615ba045c4f10116171c8f7856d0822103472d408b811648cc91a85ad0b86426c3428411007a13c41c49219066a00f48cd84fb17be48de90c843319961a6c0fd9206a4331a6412b869ea13748d42e1808b09e2486484d868f08220ebc01e870319961a6c0fd920709f548d6278856b237e0cd2919c4f10b8a47bc2b5856d0822103419a8601026246fa700c9710dba25ca5efc6db0ea623b445a8b0113a238045ef5231837605da917c2a912b948b6383922b9996003a914c19102ed489e4c58bfd13c9489601b870d1791488e01b870ca4432de44ae521f8e0e48760fd869aa43703a400751d9939a27844ea91d913b5467e460919ea13719bc65792191c1a0ee48f7869921361c0c09e803ca43332bc5b283bd066a00b434f8dcf21d6426290bc56f0c0204c4077521593e2405a909c5c117fd48463e0860502620552907c96f241b0e644b9520b857e078c1615209984a1d3216dc84505b5022e04584c316ca0ef41dd8335005a1a6434f8cc921321bcc87585c723e947fe18782e2a38b013c0074ccba1d61a6a045c4f101164714340802b005a11541dd91ef0ae2480c6e78ccb0012431c34e820b09f609dc8d34bc981be03a48ff408ba402104c20892091b9e0cd427d8bc90b8e15b40848051207e04c406491510115482686392010822482c1d784fb240610e4904520b866a1a62904c69b21d6481c0fd803ca40f00bc902c07f001d47fe8ff802ea40715ac7418570a403383434586ef0d313c161738f04a3ff354c00751fd80a6003a8fdd187058547e6171830912ed47de61f894c9d0704f48c348e58196239474151f5882210342ff51f38a3e2bfa8f8c341130547be70683b908c215aa8f6c341131547ae0c38960a39f16545b244f18b162d920d4c29303510b9e27891cf05cd477612a824f0469473e1be84cf0d3e41dc4f682f50ae6050c8e751c984021a7a5efc9d113be2f7c4f251c58cea1a041dc42f39ef61d320d4c29903510b9e179858b05cd46b6378869aa31b17546554a2385264722173c2f309e22d945b486610ce60b9c511507fa0ee080434d869f08721c32511ca2309a2157c7abcf85001d288e83b888f144610e483f4a23a0ee288a616c13f00790b9e1798b6516d219cc33d862d09e211841a582810b2200bc10082e7185a1a7a173c2f105ce08d265bd1ad1375223e2ae869909261c32278c351231a18b41798461111e0d54278858b1b51223e2ae87a30d3113c68c682f308c215d41c484f106aa16442c5858f005e2da47ab84130cf6223c268855f0d3e07fc007488fa2a2477409f813505a203244bb91c51206223c56b91d686ab133c1aa44f1a0ee0bcc264874d06aa47a427885970a2e04fc02c8cb7001d0d56005843b06a947a65b48f57080a32aa8f3c591005d47964d584af1371478e4be89ad11e2254a447c98912be0c3c4d48989125a257c0378287111d478608b81190585477e12e87a4a3af25f48c28bf8a31b0bcc8eb855d231a050c1a74cb783fe32dc01e51d785e6162c8eb4e45861e2de472282dca3bb41dc1a751db998e003a8ecc60b1f49475e19a8b650016133c1aa51d195ae260a8e2c7d1225f1d4c4ba507d84ba)) (q (ReplayFast.packedGroup 6 0x196a933ca350aba4864176428185022782931c29903fa0bfa8fdc5350e653f1e2e985d700790bb62e1925e83530bb40d482349e933d248fd47338e66180251acfc706fa28d2930c953030e24ea86cc78b0752436292acf8105ed3c3e2578b7e946b133c6e78f0f1469473638691cd0cbe38328dccdcf00793f1e92a808b05ce3f1c63ac29918e93f1e7e3808b05ce4982177c2ef0ace2f847bc82ff0402081c0178115001e498c8dc5265a4ca2d92930d26124cb159c7bc82f8a4ab3f1c92a808b05ce4994177c2ef0ae149962b3925d17c30a645f05263828201827e3c08b24aa440410082e71f8e3dec17b52018cce4802930cfa7001d497e2e3803ca4bb3de43a6525b8532465492cc1c1007947ae8f58948a42f1d2c90b5257a48e25aa92ac4d1001e022c1738f850e9615a45f052519c1a3e12900c6692401485e01e81bb2329484e795803ca39f03ac2e3856ea32b465401e4b658d32486438642ef85de1a7a045c08b17be2d948e791f98f761e12754c39913052d960458b6509862f7c27885350fee3aa4335904a9d53022c5b285350fee2f7c27884c31d5219f48254ea981162d9429a87f717be13c42618ea9209738349014ea99d522f7c045868323f2412c904d23712c9412e4e8898d13ca27644ef894b2096258a8fcc08b16ca14d43fb80810986476a5b2c08b17be0eec335867d08220ef4016802b066a46645b28ea917aa1a6484c869f09a2485a5efcbdf0b1647e45ef83b5011619dc33c865f0ce23aa42618f0f07d648242919212a41314d42618f0f09f648245b985ad1666014c14e81750d361b6c65b8979199e244491b897b1c3a261291bc8f112992f5690c8f0f17a947e67dc8bdf811619dc32f86711d522da45ef51839392250c46f895aa0971a9454d4ea981160b9c0bd427385860af4165808c82f71ed4754408b82f6163c0bd808b04e619848c1427382f6022c1398673230537f68258ad684e709cc0bd8dfd13aa278c4ed86dd13c226242ba91d6a3d326248ebcad716822ff26fec17b011637f48c1c58b16d146061f5851aa0c7275c4ee8f058dba2ff26fec57507120ecc6fe84c90b82460a6fec28117af302c8eb4a118eee0c245bc894e8f870c2418c894e84e705ec1c4858b0b8a47a4139858b135226dc4f089890aea10168318ad684e70e242c58272850326ac44489b884e715d44b4888912d5084626485c10ad505ee4ba82110116198c32e828104e61e2c0bd878b060210141da8e6d12f214366b5875311ee1f5c4b288f118ae24ca202d1b30d321b6c92789788423022c14082730f0a1e2c0bd8301071210140e5867517be130c1da8f0f1cda0fac7828a11131226644ea89e313b6257c4db86dd050e0d041e58bfd1222243c41d88951772211459c91af05ba1d0c066856d0b5a179c2868dfd008e018c15682110f852846261878b1a4e3c3c1f58f051cda072c1808a1117ae386e4bd8985130e25fc01e86dd0ea20f2c11b88f311d6386c46085b90b7645ce59c86471f2700d43098f9297af130c3c58d2717ad30963a9874d11d63094548856d195316b46664bd789861d4478788eb152233342d6856d021600f401781fb215a1b6c5fe4a11931a277c4ec899d1376258c1e582870ea62d546ce88f311d621440318873118222446fe83fb07f214dc49880b3015e0d9c38a8bd6880b1e143c5817b0f7a1a320bdc3010ede0e242a48411080a10341d986610cf60ec43398e6d22e646448f1875311ee1f5c0bd8d6b14221b7466f9180942335ac3a988f70fae23ac54888f311b223b454f8bfd126e25fc8c2894f11122b6491e826f1e7630bc1b38eb1029a28442c3417b8ea623dc3eb88eb112223b458191e3131a277c4ec894b137632bc4b18ddf156630dc137833f067a01a40bd83671cde051c6548504a37714dc7cc51b581fe0d9a8d3c48f07d529fe53f8d3ea18b018c1615079a0f2180a6b5c98711e2257202bc057001d337e1a08984995f35ac4d6462d9c021e4a139d0c5011632bc139862d19bd43160458caf076a426c1394cdf89863c3c86284c31e1e332c34d803d001e48dc12581fb09f6469c66f80e316e5426e2e38b73179204c46a3c7270e521812657c08b04e619cc8d983b723761a6434f8cc908b61bcc91690ea84e70a04045862d1a8e09cc3308663195e426c1da84ab24a246d44758a9123f2494e2d69234a4a34424869509ba3660edc84d845b0f8248b2927c753249b23ac548923997fa2592916c5c70ade04c430242738502351c045862d245a1a345ef83b504e51a5e04284fa84e748e42618c6d095647e43a691090d2e014c01e84fb0bd209ca34bc4c3053a00f40ba81731996094411a8697249700bc924c085222147e63e091f90a6e17fa91cc4c31a4d3c3e21c8f0ea45b0a04045867b0f8247d42d685c70b8648b43a69109236a48e4475522d8ac628d2912d0eb02ed4826912918684e748642b3811b005e07ec1398234a3f31f045b98605020e48428d0cc8b11493c162e0851f1e092f7e8d983b723761a6434f9219005600245ef80390e1930960858c24a2e717047824fe1a2220b526a3c33322e6351c1db8fb9a2122cca6a3c2810f82351a782c4c90ada468428d4eb7899200e491285d70ad9351e2068411066647d43048111066e089434f856322a1349e63685c7244a15b2636c4390b86) (q (ReplayFast.packedGroup 6 0x3d92286c75311d62a4447988c1160219043ca8da306d6217c1cf42e78a1a278c47c92710d820b9c31b898d02f21b2c8738962984b020475e46cba5424a8a286c8f924e21b2c7a886c105de18dc28689d513b6262436e8c250cf606540cf8999001e426450d84d108663714017811502162ff475e856d122226a42d685c1112a3c3c4db4c25928e26244ed86c1253e2ff41a092a1122a388c4af450da4e223e436086370d960bbc7a8850d039619ec0ca819f2132286c6e28433005e042c21c8a1b001e1344845856d0b82309470d450da4e223e436086370d963d4428652a38346286c6e2450d8d824a7c180850d254308bc360819b1cda10cc84c529f8b1e1e2a94ec9731a1224d27a8c8f90d820b9a365c8f924e21b2c1738f510c6e068c0cd8a1b213237142198e6c9ea323e493886cb0c6e3d443c28d77045e286a5c7c6cb0b1e2e3a47cc8f912f1471e2c185810fc144862b9810d1cf1412604b8e6e9bdb0c2489048f991f225d255ec6a31d4d23e655e91c711f249c4824867b12ca37b43a850638c561b0c7be4ded91d62a448318e0111d62a4447988c111b223b456287950f2624d44b98971068e37b4708929d0eea1dcc38c8fbf0626112467d529d92e225cc35186ab05de18dc0d1819b2132003c219803f005e03d43f28dd3000e4a6e3088640a0932af48e388f924e21a344b2904913ae27748f68a98a093068431b87510d4641244764fef8a3a102c28b4d3596062b1480b8fef14bd2af647c91c7157a47dc3a8834111d62a443ca8d791a6a4a664768ac50fa20c3c80b86a3108d2af68e3896491f3471c93886b911f24a644f2898d0d7249c44b18287061e18dc4f1896302f22af294cc63703464a6247cd27111f21ae431b81a3238e4a660cd9099087628c293fc4c3011249fa949c0e30ad928c600784d1180523e68e386b924e223e451889e0a5231f3444292909463257c4c48287061e0d045188846983f040c7294a31907628c452f4847908e244460f48f9a38e1ae433a927111f13e4e0969292952b0f2c47988c1152a2ce4323834706923e4a94bc30f050e0b7294ac3191b3923e63a988eb152225945fe86db11f14a4e09180b6a5230fec1fe8447093d4a3e2dd879ca51b052c507528b8986162c8dd52718c520a028e3c2e70c561b0c73c91c701ca0a4c7c091e11f4f0bf434a8fa6a38f0b9c73c86c50d86471c93889750d461d4c4758a91251625e407287c10c5a16b4944811124f14a2e3a988ed158a15d43b98976a4e349c44ba4fa79f4e15c43a584cf21aa0bf2944d1010ade1d2c34a82fca4e31a8c3a988ed158a49c44f2928793f6258a938d1e70ea623ac54887c101ca49c434a8439095618b42d680e522021d2c17e928582221812938c56f0b5a18b2932c6dd12e148462b787c10bfe150490851c78d720b9a7d5c59716e53d4633a872720453c3614d8faa85df133c94142e785ce3d4478682ef20ee471a177cf0d16ca10ec2b385630aba10cc5f082ef24c93d461738f51099e13447ab84390ad23dbc1048be10d3641dc3864f5181160b9c31b928324e23d5c9428433087208240cc869b220200bc38690771ea149c614d80ed24f628a42b9907f20ee10cc21c802f24e200f2942c08b001e4a0e21d83870d3212445b252819f0a08240bb84390d36096c3864b4396861e5293fc59709fd49f61ec8386885f133c2b6856b01ca10bc017527b81da28a472f91e6a4f3479c20ac605082a180a173c97905ce25d2938c13f24e10b9e04582e70c6e066c14992779ede1d32938c11700c149ae2578bec85cf3a8c664867501160b9a933c33b0db62a52173c75105ce18da92ac6db1aa50b9e458869b0d3e1b6c54a833b007a0b9c07592018e960bfa173c8b105cd3a8e37a8ea298fb41dc63e51e78b1a479a8eccff10a39332621c86f30d310b9e01e80eb05ce422a5ebc58b09ed28d60d18a228ac308bc19c4405899215cc07681fd03f2003c1f083bc85cf08bc17d408b8502022c51a84610b1649b2045c28124ce0b9c63b808a877b133c01e80eb0ae5022e51a858f0502499c51a8461080a0ef4045800b099e0df42b9810d01de04c4900858b23320efc20887c10c0d0ef651a858b080a28d42309254850328d42c782e7050205ec6644281a4e2158451a8461077a133c00583bf0822466419a8e4924ce15d417383890ae61644664927724d603bc09886070f6e0a045eb91d8999328d423092710ac20ef426792670b220cd42b9800b077e10448cc926b01de00e4098860719922d92935ca3508c249c42b092558b2200bc19a91c8a3d30c644af4561a3d20b9c0bd856097bf00e4099845c8ac328d4230926724e215845ef84cf06fa47a4935800b0ae6043492a51e9946a163c20250a7868225e2202c56117be0dec1be927124ce28d42ba91e9214e0e241408bd71352262420289b6a3d315845ef837d099e499c2b98a3524e20dec2ba838913da1b6c93c828117ae47a44f15279821a40fc28e5277992217cc8c652759f020a4c1394561a4ce28d423082e70ac200bc072811905f21d2c14c829b0ae649ce21d800e8ac328d41739273074e1582939d27123664722938c58b1469498e0ce82c0a4ab03bc01c8b649ef3288c149822324a915868e4856124c63de472f526f86122632936c65f0cd60efa935c6710cfa0efa934c25704a6) (ReplayFast.packedGroup 6 0x211456284c90ada03341a08ea7061214345fe86af05c20b7c121816703ee1fa441752558dea332a84dc0f511d62a4447988c111da2b1454f88b50b5a15244bd897d130a0e6c3058ec120022a2c81d821d254e1fa4575881d1ea2062c4bf8157099207ee949800e83af07842d682e703ae273c3a888ed11d62b14548898303f615d48e841d783c216b417381d7098600b42c58ab71f76426c8c3909e975f34ac46141fb9f7648745fe9255001d075e5d781e103624b0413c85ad259a13442b68c6d01d200f486381fb066608d40eb835104bd4b362d68fbb04f20ccc00792c9832207fc11a52c18ea223ac54888f3118216b47dd921d001e07fc14a8d5324521b6c0d787951fea337a90ec4d10ada31b4074803d218e48725d7c20d03c206c434081cb0e1e15d45d788c7190b2abc96448c793ae266c4d589610c160e6c7d9875117f2060447688f3096a12cc0038d2b153e321443988c70fb6139c35a806f25814b2e00a83fea59315d45084baf955e2eba952c43b11892ebe2a481b103961a040f0820d053e3a5c0ce8279175e08d40fd8cc925493a5e4eb899b1356262c305839b1f661d444448bf911da23cc3a3884511823a5c0ac815b1fea1e4423e86e905ca04a42de52a5807a047495f92a50ea14afe56b8984a54b4a9456b897ca54b23cc46088eb152240044768a9f0ee61abc95292a715d507862d682e703621a040f086a30d7e326c88180e50ea223b445a8ac524ce41ec4e752678d461dcc3ba857506024a2283dc9d7133641ec4d54ac981ca479c942928883c30b9c56481b10b5a022c3a881e124ce256293dc4331f09499e4758a9111da2b144e792c708ce49ec8f39267005d49ee100927b16f215d495f856c83c316b40f04ac99592130c2d6858b156e4afe63680eb257d49ee3a5869b0d3e1b6c2b4879506760bfa830c29b24f6418401e52c78876332475183bca58b41bc219869ea0df0a4c837802e95932b244b85267945203949334ac98116119c2d681b10d02078456491e7005e3eec51480e50ea2499e007820917c2499c34d4ac98c1616b4100827914162b24514800f03220a646a981770db606bc53b52bf9d4600f2564c201141615d456492bea587157c8e452bf841a072c4cd89ab12c23ecc1cd92bf0ea206045fc830111da23cc3a38d2b160632144398d4d17121f6c3f092c1802a112c1ff4ac995924afe11a8f0d0322003a0f0c08b03c2119e253846683c34afc0f081e71f054af6191827925794afe14988a31f024af401791e701ca3eec17e820904aa470c1ab52bd8402067411a4fa785263e047d3513999c644e40074ad381da0a6c93d8ad305fe175c103803c99c70a646714a078516281a95dc29b24f54ae64818dc3256f0d0c78952b59076370a959c6e7079e19020d8c1b112e927c66dc89f10a1949f645a88451b721fa43f1882f13ea04a4829c2e120a60b7a881c59722051a2e21d927c83630b9c34581b125661afc395872d1936165c2998609021e1fda959d2b30361228e1498f8111454ace04582e717ae1a2a958c07b001d06c64b88fad036145d62368640992f228c64b9174a55339b43c541b185ce06c44b741cf80de05320d8c1b1039e252449d8753160223b447586e70dd22b14548850d255e1e5a951cb2319f61e5a0e7c2e70d1606c40e748a385f20bdc07281cc839f25a4305875311da22d425492a30e1e4aa46dc81cf11454aa63a984a925461c3c47988c12556182c47688eb15222c8c3cb92af039f4aa40e78960a55f2b147608f1283633eb40d88970a5471af4045846683634a8c0d8894912761c3c2a492ad8ea623ac54888f31182400447b87d711da3b045628fe50a1a4a9c3f487e315d620cc4fa827102460d92286c6b106361dd20d8c75105ce1a2c951850d053e06c44bb52ab83661ba47fa52a9867647b41498f8105ee31d417c8201034e3d8c16148a391ee1f5c47688b511450a46228861e836325a44768ec111d62a4447988c1200222d46dc8ac5153e15249538aeb1ea24a9478488ed11e6230447b87d703610736100802e836322d46dc860b158a2a7c1f98fe506ca0d8c3f187e10612219c0d88d2b11360a44022800307a219140e686210ee21382233c6bd086616342334fed91ee1f5c4768ac5063a3fb43bb4ec1958a22d43578ec120751436305870f0a1a25840e789aa8a1b14342a488ed116a36e495387d11b862532953c60b11da22d46b888eb152223cc4609001158a2a7c3c8812f0c8211e4952cf510b7914364758a9111e6230480088ed116a2b143e8860b07e6254c9308ec30c4614343c88dc2a5470b9c4b752a1943644027d6c58f1f594a7e1a18794a1cf10cc2334fc184d23f02669cac5153e268c7a8858119a642fe22787729fc70c847f14bd7898614cc5eb4f6587122f041404b0984462c22789cfe51e25228e7d888a29ea316ec4fa87e31dfb160c7568776836300140d883d10c8935c61ce86af0c3d073e0c3875311da22d431183951d36113c47988c115aa3cd447b87d711d62a445818d710dce073c1a28efc839f1fb446186b5004242fc14581ce9dfb3ec435a88c311921fb43f48f09062e0d8a6b8c1870ea623b445a8623072a23cc4608ad51e6a1d4c47988c11c22190432188eb152223b4580879508f204bc6d18d211ae23bf2711c1311c37041c0aa48f98b16))))) (q (q (q (ReplayFast.packedGroup 6 0x2336396928515f9231e12a82f891870a1c3fa482b8ad62e7c2b7473383f20bda395c4af12d1136e64d86f519c90bd645a8b0309b6226a140c7dd259508ee1528ab280933eb402441d786060d820d8c0ff0475059e3588b9504361dd2024c97505ce25bc555804902ce333a024c72b03ae059c17381b10fb20bd455586810986162c140873313ae25842c5870f0f261e5c59186e920f6147c29b8751137224bc47688f311d60f2c5d38345160621cc4488505252201243f883c3015e3cc400347338d02130c2c5828109aa072c38785490f261e5c124907b0a3e14dc3a888ed11d623dc5628b030fae1ccc4ad89b3125222ec5bc89fb08a222948a08c8d0e8e2b8a399cac50f261e5c1248b231d82253445d84d503961c3c2a4914085030a047068e6719350bd694982f48e57059c0d8921d0362075c0b3872b0d0225444cd89950ea623b44758ac51d822a4445d8951133613540e5870f0a922c8c3c987970dd21d4447b87d722811cae94987d905eb165c451906f005e0bd493f8fa70501075e0b382e703621a042a4873313aa27344cc89e11352182c614872b12be20ac449890f0f261e5c36d81d7199a26220ebc33b1352266478789b715a617040eb913890570e6c30588b5158a29646b888bb1fc606043f087e510f234ac214889b0516001c1e287ea8e5727844d4882b13121cac4878ccc8e5726a430589890d0226641cd88b5158a187c3518ccd1222225478789b70b821cac74b482b93c21a044cc882b1126243c3c987970db60cec45186bd22723c3c56989b690574a4c34089990c1630a41cd88b5158a29646b8861f043a1a8c4158911112a3c3c4db85c11a8d20ae3c987970dd23c4a399c16705ce06c434081cb0e1e30cc46688c319ce2334305882b133626ac399898b12c23ecc10e82870ea2060446388ed08a2226c5d786b49057182c66a8c291f8e25f44a98751050e0c3c47688eb158a2c0c4228ec115222de454a87971b7a33ec415810301f20ab40c08da69f8f182c614839b1f661d4447688eb116a2a7c5628ec115222e043cb86b125324af44a74cd592f6263c4a8875111da23ac5628ec115222a547f192a2919b26544e489a513ae256c3a888ed11e623ac45a8a9f158a21cc54888bb1fc61e4c3cb824919aa1f8446686eb08f611c48394cd597261d0c7ef48c38d02230c4c989cf13461d4447688eb158a2a4444887930f2e1b6c19d8ce31e1e26c4569800f0876231466a86990d4203941038fc724cd230e34081cb0e1e182c92a899b13561ccc4b0839b1f6606240c088c708a21ad446188c91a56448a92ac68103961c3c2a4875111da23cc47588f7158a3b044608a910fae4004591879724aa4abc4a988bb22830c645bc8345114a00d407f9140a55f22d43058fb31702087495752999fc606043f08d2b0fea0a942715255931e254456288bb255d30ce0b38c3324aa1d444758a9123da1e5a92acc3302ce0b9c673925512e1339e6738982a4ab495461981670fb24b0401780f51556182c61487930f2e1ba494c8ccd12f94a66305875111da22d47608b810d6233ec94c52c1955608343058c290f261e5c3748ccd25314af667d858306261dda94cc97d0ea24abc47652559866059c0d8921d8d02339c4bd4c3382ce1d444758a910f2e0cec45187d98d7a022c233416782ce25d2395c20d053e2624340899913520e6c0e58c331f7648747538fe5001e1abc3f481571aa6207436d818b0fb22ff20ebc72b0e5a1afc0eb8c9a9a8f4b1c045846723ce00bc51480e5001e2f841049255026a351c34d52938d7e4af283dc4c309ed310e0a89186952b1ac418887748e672a2483d41e1848a11e409785bc82cf059c64d86bf0e5a1cac2d682e703621a040f084c30b2e3eac2b581091c1a3af20f0c5ad03af479c2ff860502a6041c621854682cf07842d681d72136059c261859725823eaa0b3c1e105ce059c4c189cf03621a044c989c903ae022c2d681cb13461d444768ac525262564143830f16f22e242ba892708ce00bc0a987330a5626c42dc92990f222a52949c1e103ae16b494952c18ad610cc01780df01c64954007529383623a5e84d808b08ce479c0178e972526003a74bc68103260a5492a814f01be1ccc2b684c92581059e0eb808b03c216b40d8868103961c3c966816713ae266c4d5898b0c163ecc3a888ed11d622d483d821d1d2e0a7c1438181118e1fd4695845111861ad274bc75111da22d483d89ab1336275c3058fb3043a1c3c2a484671d2e00bc22880f51a514b3626192a78b2e3eac2b584331ec63af20b3c1670ea10b860a9802e82cf07840eb81b10d02059c84d808b0b5a119c8f3802f252603d44758a9111e6230447685ad254e003c92a80df0ada12b426482e1050e1fd494c860b19bd0b865628a9f116a256c4a8895305c22552953c8eb152223cc46088ed158a15244be894f130a003c45d8ec1200249543f092a7023a2bac3f6416783ae07840b381b0a4ab332492a803ca24748f43f4500b82f2402a84dc00d2245059e14f808b0b5a1a040e5846723ce00bc7dd909b02ce4a4e268929282cf16b48f38fbb0116119c017868102ce003c96687270e5217fc30281530a8d4b36664829503261a04665814f0e664b062a3808320310b861cd860b1d8240042dc8a8b207608747a8416781ea479c4758a9111da) (ReplayFast.packedGroup 6 0x25746bc83f3042a254c2998bd708262e2a10ac60b0ea22e5447688f3116a2364460903b0e361c6458b839d042a10262368e30865f1b2450d41e181160d640ed816705ce012434281e112b624a43a988ed0b1e10244d98b03153e1f745eb89a515b212bc86e8985050e33bc30d8bba83c30b9c02486850d0e072c0b381db01160cbc20487dd0c162f5c3a888ed11e623ac3e888c115221e2c86d868b0dba2c445fe897f230a3cec95981e08d17211c4ae440985ce0124342832f06b2022c264868b0fba17042938d270ada386c20486009957080478645998b32436c3c34b8d99de34121bac0ed001d0d661ac8974847f1b74305895f13120d041438bfd1222243c5dc8835108a2c4458b8375235e0b740268161047e2e323c0c5990f09106e4888913116e2ee446c841a86b31e041ac830103b6059c17380490d0a15242a08cd50d46280450c8c8d195634ca66ac2e700921a143c0835906020cbc0ed81670a92022c3ee90db17ae3354699c95b134a337c4c282870ea6367447688eb00e22c0c4228a9117fa1e5c5758d3299ab1d4436e924c8f030d6419781db02ce0b9c024868513a62574305875311da23ac3e888b515223d942a088470f02280450c8153130e32a430148478fba436c0fd898686b30cbc0ed81670092211c86481530f161a8c1ac8cab19a7256c66f898506060a1c3a98d9d11da018c4228d61023532ae17380490d0a1504343801917172e2c3a84c8d810a1fda5c5c6dd11da23cc45a88d91182106e38c849708350d6601480e5251216b41ac441b8c161b747b2841a908f1dbc2a489d312ba182c3a988ed11d622d454f8b03108a2a4486480f50f161a8c310903b0312211c4c3834106060a1c5fe8ccd15d60b7c69985ad019a2adc4d3484782a600a407a854901ca4a2408d85c100c602144da89a7073a281c5cb432f8b1e059a0fdc34106060a1c42341db83f6275402489db0dba182c0b382e70d0a1a1c2c78b8b0056323495489890d462ff448888b70c4205e40ed41fb85ce0124343868502ce1d444758a9111da22d42c78b8b00564aa43518c8d03b605e40c98a5719be3dbc3cb85ad1f7607ea0edd23b0b5a3eec8848fbb00564aa419782bd0586076c03e8109192f003c2b7869502ed32362c7802b25520cbc014829301ca325c837928904aa0bb25c5c58f1402022c3c5858f212639b43c087dd894a439a2f6d095212505fe462910282cf0124173919b0ea201240b389df05ce27444f286a511da2b149438167191a26ec4f282e713a2276402489df11da22d457381790c163d9447b87d711ea2014475889111e6230446c8ac50d4a466c34283f30d0e072c3e08ea7195626344d68caf1ae229b42f689311fca1f746a885050132025c5c58fdb02fe41a25c5c7e10fc61fb444186e1093a39723eec3f30a9216b43ee820d1716051c93c47dd8fc21f8c45487dd0b7e005c7c945ed858e150400c8cd30b5a35442828095078217b40644cd38a820b1c6a38f8282bb2b143ba8fe511360c6c3f2815d1036062a646c2e702ce274447689e50092277c56286a5250e0b9c02486850b82059c4e889d90c1622d47b289e513be2b1435286870f823a9c6558cd51319281e01388a7914e161a0f0c795113609140b18f9482cf01243e082e723361a140b38a070b5a32ac0f08c8d179a272a646c60b191a1d42655c5330b16130c94587f709ee02242068de0940f162c8fa8bd682cf012417381670b5a466c1acc75111d62a44316416780920b9c8cd835902ce07864e989c913ae45644ad416786b201243e082e723361a140b389cb139e25643a886dd11da334c56289b116f2149c2ba8fa682cf0d6402487c105ce466c3428ce703c210540a38a0719ca182c3a888f311824acc47688f70fae23ac54884af1136059c4ee89610dba2c5c1fa828b0f2a1e4c1e687c70686368a0b3c60b158a0e64760900102ce25747899134940f0b9c024868503c21f047d64409881232aa0f0d19b0aea479c10681e119ca12bc3a8888911da0e741ca8a9f172e2b143058e67113625841448a0683c3466c3a885030a9223b447988eb158a23045488e6713ba1b7458b8b110f2a07843c94e67873248821acc0490f820b9c8cd868507e6399c4e989c913ae269447785750b023eb435289a50ea226cc47688f311d612bc54f8ac511b22a44571850d0eea38bc38c87210dca0d647a887969ccf01243e082e723361a147338e971396273c4c186dd23ae334c2ba8fad13613ece0878111057d3a5e02482e723363a5c3a84fad8a4e3e9e26485ff0812145274bc54900920b9c343919b1cce3a5c6734c6f98de442274bc8eb1522072c6678e9713ba1b749134e9787324ab2733c2e71cce25ba669c9a3095e1d4447688f311d623645488ae31fb61e4c3ca834319a5399e30582e70092466c34386850f821d4447688b51eca2a7c6738cd519ca399c74b8f81064a129421992109d2f28a41498fbb001e064c104917722d60b0a733c2930aea16348f38b971f0206748624d478b1a12942ff4ce7934e0e644d54ce5936a0e644dc4cd589921a2c66a8a29082a15b48808c6d001e04c4191819d007a465c63a4cd5852616442c691e71f0206741008f0d22ed323647688b51eca2f5a619c53b1f312ebe35e927a973f069c0b692c4809301244bc4afd879a1faa569c29905f9)) (q (ReplayFast.packedGroup 6 0x25541438bb691bf24ec4a988df06824ad243bc96500ba19fc33e8c6b12ce25ac3df89690e56294c1e4c93507960d04305891b1e3e21bc4368877116a2a7c5488a5d11221f5c4f88b931d5e41441e44ba18c1619fc1e58969073612bc59f8f490fea2e844438ad912652e86257839b0c163c7c437886d116a2a7c52e88911726187c5d08bf725562dfc2c187710f2249f27a4c919122e0a1c0c387f51166296274bc59101212c7e1cd8b1f050a1fd4459888714b2402c2714b1f87360afc15e806302f22c7a65cc16b001d0f2630592ab19720f245074cb98c821b9c5074a1b953e286c5d04c978016029258bc4c30b162adc29a91fb162e13ea50dca1b09c531ae2948c6189922bfc28a8ff10ef12cde261859518c11e0636a87809437040c50347798ad642942b946d786122e8c63587788d0f3eec90d856c80bb01744ba46858dae066431b440b834618da16dc03923550a4601c800b086a03bc2b942159b8a15b4117810b005d017602e821505221a1c36092710c6e05e4365875912ca23b45818b8712990a4602e829124e21b0473386371436426c0d081951b8a0cc408591c08523017410a80490d0a1ec42c784151d661c143838b370ade05763488f38811f1134148405d92ee012402e870702ba085416d868d08163d94938803d192e133c268800f017a18dc0cd808e817b39e434885911f4d023e26784d1001e1c1c36d863702f23d0c0cc869f23ce10cc2b4802f029e49e43d087590666051447688f302362c0c46c8063011e02f430091f7092e0aac4ae8c2f1265325e3a683ed0d8a3504111816f1416003c074856d0aea230e3a988ed158a3e343bb405d82ba0b6c461805d12ed230e9388037118618ac73c86c50b22037c1f68fbb0ade1d2c268869522f6003a02ec04902ba085416d868d081649c43d6833b11aa3a5c58586a30c5616447dd8cb900ba1d2c2688f49192d01767dd874d0ada01748ed4cb98eb223b447b8ac50fae3a9c4c38937129e0c64684440b8e0a10e474f91e708150b6e16d897687db479c845856a85b701240ae92711cce19ec8f38fbb042a3d9416d83ed09a232e4383803d001e065431b8e790d223e9e06f856e997301240ae92710f5a2354423c6a30ea223b4562851d9d4e25921f6c04902ba49c4733867b23ce3eec10a8f6505b60fac1f6856b0866422c01780f521da19ec3d6875111e623dc3eb88eb112223644768ac5153e0cec46a86a31d4e26144c3897b12fa25fc8c2803d108e3f7c9358237025a3efc8338a0e87db479c26482110a3a4634845874d00b214ac05242db9f7649c401c803b08d21c146368439118632e4256874b09921a842b7882b0f5a1a8c31583ed03ea033407a833b1e92125424b8fa713161d444b0828711da0c0c16d4fa78ea223b447988eb11ee2a7c56288d911221f5c7538985130e25ec4be897f108e1c849358fdf025a419c1338a0e9ecb49c470f8f650d193e4e21d8fbb2242426a7b2c4c31cce4a9a7a8cccb243e003a789c19b001d3a7e21c88c49d2f39e446a4e67833e35026d1c60b0fe935861818d9c82bb25dc10a815d13a627244c286a52029351e79b85be866f285c112833682bb085434381cb02ba1d42699c135027e03220aec8ed12de2b142a48d27158a334c4c389fd02b9349e4b98d058d4a3a9a0aec60b158a22d44c3904115ce1dd40ae903a99ab15b4300903f02a63692669c7730eee0c24820440b894200e424a917f1056102c083860089f3461c27c4b95805611944154b8b869a2dce95d800e966f04c401e4b178262461a566c135069d283637886b911a923765b98ebd0276461a46ad07711871a6c7a1863682ff10e40bf4215842a012226bc309158a21147538b3705b90576226821b020a229426b815c914f263c4c88951095e230a423c98512fe25ec8c28b7e8fbb26944cf8bf7131d1e6e01c803b0df60d3c3d5468b8baa04fc09d85731fde47622cdc34b19c6003a20dd1bf0827130c2b6918709fd1026268901086b300a493f432f8baa1e92173c4cf11b908e604f800e842b1edc37885c50f49076e46088d90dc23fd411c871a809301244bc4167a4063af2024c1db05ce01243428167139a1d4c4758a910b1e27244e586dd17fa260c10a8a010d9228640728acd251108562c7808b0fba43720f0ca010b3628643c441db83c2275402489db0dba076c4af835902ce0b9c34381cb0d0a08543518a010d920cbc20485330fee2f5c6e4807f08260e9455b800f083616b45fe879b13120cec5f04409936e280407a86a3125a1dbc2a489a900de182c2578a0d073a1b742048893117a23547e78b110e3608e413687e125661fb2204c06f153e2c0c5c28f25140d0cbe4af84c90b824a844c48303047d08560b3858f03c2275402489db03b60b9c34381cb0d0a022c3ee878b0602436c11f41e182ce085402481e105ce1a140ed8359065e280407a895b12521a8c3b785490812269426185330fee2f5c08a810f00fe0e94669846da05e003a204c75311da2c0c54f806f08121d0c3a28e9e88131d4c4768a9f116a2e5430f818908d9085602482e70d0a059c0ed81e10d46280407a821507e61a2c3a886dd11da23cc45a88d91182295c81d8719162e062422384088d17182c3b785490ea623b445a8a9f1eca295c81d8bd70312269c236c39d1406009c4538a20842b) (q (ReplayFast.packedGroup 6 0x1a2a714ce290185399635c8dd58c6218cc8d98dd49c5301746fb8e289cc70b343b64b5f86822d7a714c7bf0eca1d8c2a18d77059d37de3df8f269b031ae431886332366068c0cd90989aef1ae431886332366067c0ca909899cf46cc3184b5180de39945a89020985706846154cb183362932615d0b51cb229343a586c51f25237e318882ba3661f7690c868a8f670b2c6fa47ad85b61eb2061c0c312ed0f26257860b1961030e1e488a70186132482a85290a2e1f743d989c91396268c18489d118c247c48eb905917fa15d42c185810d461ab44878fbb18da20ac3f488451d6e00f42b6882f046e033482948a7899221662948517114e41523eec985114e237a3d9c97101861f741e485290f650f264b783c90186017442c89852082237c4bf87b50f4a1b6c823897b0a7e261458b88de90b321644b848e58a86404a42cc8590792030c472897290b321644b84b5f86120a1c5ca4b178f6a1d8a42cc53f01861ecc3eec7b5162d1ece02e876289e31a944b943c9818601744be89a51346269c673860b0d4a26b418487b50f4a1dd436d8903120a1f7445b8bb911b214fc30f86410e320e241e084970831030e3df805d1d22030a0f2c13302a9030e4b2897112de30ac6bb896b0c1625a43df805d095e079416591f7113622f442c87bf09522d7c2ff80c31ce2107c1bd84f083cb12bc3df805d0f660f243df84a90c0e17fc08991e702aa00e40f286bf0e8135de615896900ba25ac3df853f0a8612bc41c83c992f235548fb82c90792259a6aac4af0c16226c45e885990b2259a678c4af154932c66c08858985701743df8764979736fc61582de976f339c4d14b9580de2cf66fb8dc2960b12bc57dcccd19de243a42cc4af0c161fcc513839b17ee216430f86db1cc5023602881090119233629890128d173d0c34f44158f76163c6aa40819aee1e04736405d80ba020434587bb0b1e21543c288cd0466313c198810b022215bc3028439082a12aa43bc95911e22742345c08100ba17b63dd858f10aa1e14736845908be48b45ca441b8f7617b2177c67911e102064b8897710ee0bbc20d808100ba49c44b2867902f61ed43d28705129a097433b834f017a04d431b817911621a7c21984ab0c0a15d458d441b88360174177867718d5106e02e82ef24e23c4c02e82ef0cf2020443b91b10102017417786790cee21dc4b4897919e232dc20d88f112c9106e257894f12c635e4499895106123c141a0905923ae0f2c488890f18b21ab43558583112a2ee441a88450fca1424708861105be011c00342ef80ba0bbc345858b17ae10347438ab70262106a345c2ef00ba130c2c58f13083638346e742ef80ba0bbc59e84c90d163fbc2968515114f1ed481a468b89921a2c02e42ef80ba0bbc3418bcb010221dc02e8549114e13242b6856b1fe246da453cafb11be229c5db89a3132627444d884af1d51229e46f89b513be269c8bc89cb132e2574305839b06820a1c6778cb1114e216448786b10896160c7148b0499e335ac4ef4bcb8aea020443b805d0a920bbc3418c6b179631846788f6593ba1b744f24c6193961b744e84bcb9796237c50888fd152225bc5fe8bb713bd309601c9222979727744e789ab1336286c4dc4afb93ba273c4d5899b13ca26e436e8a1a914f237c508890311fa22dc54888a7050e20d48bc8afb195d229e81e89588753119436c42ef810221dc4bc8d6b052325dc1cc896e8103017463084c3010249c41778291010249c4630859706b3068c6a042ef98c20204938835910ee49c473c82ee852313dc46e875b0f5102065e58c6100ba0b2434184c310ee020470691ef011615ac1d486d909ea42ba040c05d0d06229c16484c306b20a448ed8c25052e0204931859685230b9c14883ee9797318443b868909863d9404583af074a1b6411982311796476a7b2c05d1e27130c2c5853509ed3bae5218e7898c3318402e8eeb0cee49c4635817b0f6a1e94383870507de0b9c1a780bd22a218dc2688f129e93120422984aa98c325dc43b8eeb12f249c417789730d4628c44b24c4d852a3132521c2cb0a86020c0a9916294631b7482c42ef8c6e0bbc0cd8a308d1731843ad87a90f4a1a2c81c8a429dd70174775868318d62cf2775cb3d10ee1a24264805d0a5a3ae6637874c974308a411582c2967b2e844bb4a1b895e0e6c5fb8b3d117a1aa43538a1a97432e844b74ea987962fd453c85bb0dba260c8f8830920b22ff48eb8c590d5a1aac488890f0b062ee442287e10c8e3ae416e4ba180ba21dc5d086831d521ed43d286db12e61a943ee88e512fe411c4bd48e592ce1a9447247dd8d4a25f48cf87dc9d5301745d0868310ee33c646f8973176f1a941cc89ad11ca2672415c02b005a10cc2c683ed10552e8643b805d0d1214fc5d0817b0f6a1e9436d8707069e04d420a86070aea125c4b986a521521dca5d0c877162d237e46f898c962f48344bc48e5a33a308246fcea9130d21de4b8805d107225e44bb805d162e21da45cc087059614f447248a78a46318243bc05d10ee19c44b7487780ba19f463586710cfe182c43b88a712fe24dc4be918512f6253c82283cb073627c418c88b9167e3d9c2c092b8914f182c33f867d11be24e44538cf112a1237e33f88df0612182c3df839b176e12bc8fb8ba1106a21642a18903092e3bac5084bb7927a) (ReplayFast.packedGroup 6 0x12cc4d289b3130a2c144ec44b3813617142e185c70b5a12cc4bf9185007a08dc4c6897d053e1524345858f0f761e143c48233066203d4088871d12f63c3c44b88c10d762d244c3471d8d461eec4c6853f0e9218244c384970dba1b044c1871911ae234c45b8bb91522187c7f792b31e7635ea345c23713161a2c4bd83cb1e1e441c59f8893112a0a241458a9f12223f7c3cb83450f9a27d443e87c708520e343f5468b853e1c744c386dd0f261a2c488471d93160a7c34386a313f6240c345d1f7106912ce04d85c50b8616b425987bb0b1e1e143c4823306020a7c62783310222045434589690f3a12ac30485430e3a1fce14389bb136a248c36e8b7715861e623cec969050e1e7465784af22f21b743cc88f11222329c41d8b7712451ee634187628f3b0a1c44d890f12f2429c4b986dd0f391d2629f8e608967026c2e285ad09651c7614384af17620f2c8be8b8d133912ce1438549047e1c744dd89b91bfa0d0418185810b063334488890f107620d45628845096a12cc26c8dbf05ba0ab43f2815b000d1c762578afb12f11a1e3df867d09522d621e4cb77124d02d613b80b4847f0a1c4d689ab060637f41a0904d199a11444878ac5108a2f2a10ac6711855058635c9076816b19fc39c409b8186275402e829f0136163c05a860b139a2e3c3608d6d1b8a3eec79c8c4f232208540ca90fc816b026c2c780c3131226dc4d484af13aa02d44e68b8f13b61b0479c89e319de1b744878bfc816b026c2c7876f018626241818287136e26a44ea805d0a9205844ed823f13c63aa43d886db0e0e1c1450d803d133204741e4815707e224b40378b77107a20fc5818d69144e2304402884f011e3fbc3208cd5140e412405a43f18a82054430143c99f76003c2688686847f276c4c48303053e0e2c11f41618b1e0c0c14384af0f7a0f243fa8999106e12a45bb85ff0a8224b204dc0c3013605844f043918b2239e20b0c0c313aa184c308860b131226dc4d484af0a9205844ed81fb00e2160c5be8fe483f7184c30884af03f61ab41368e191206241447e889511b2210c1c885090a0a1c7451883f08e3b11f4237871c87e304b42df88ab115e20243e68125067a37021c8c63d1fb507ee18182870722160432481fb106e0d04520439186060a1c2578b79120623f4445889510862884003880b105a369c09280d90252141a0fdc303050e12bc32487cb0fc220dc41d880d10521f1442188911206369c0928d8b1e6e40820b0c0c3139a26244db89a9095e275402e86b902c2278c59f81fb111620ec1f8839100e2160c270439186060a1c324858123ae28846fe86e90b760e421f8c6b90186262402e816113c607ec41d89a916be24b43dc8287053e083468b909b128e0fc46158541095232b2324c7e11d4a1f120b0c6b90f6e1bc43d587370d32235425491b28137030c4d4898913c20a1c4db84af1136224c3f988c10e9221243fa88fd106a0c0c4ea85490eea2b5c7f286a308a240444fe8e170fc61f2c3f087e50ffe2034414886103f6026c81083cf08fa3cdc32481251d7205846d3409b850e12bc44d889316fe026a810c3030eea2b5c2288287204204a481ac33f1b81026e14384af1136224c3a488490fea221c5d88d51079a04941d08dc109c60cfc04d50118186262418189a9136e12bc14387f511fa1dd456b84511fca20d448889d513b6404418184af050e1fd447e877515ae11447f288371bd6087461b50218b7e22ac45787e30f9a0cf46df50118d621f8c61389e317fa333437485bb167e27d25c6c6dd1719402e03884e09fdf1aa40c48a569edb12c47b64b9586322e5273ece191cf9357e3dd8d5e94270a645094d1189624412369d15f1a210cbe37f832f17522c3c3d285df1fdd1b463de86d318a61b427fac6ff0f6a1e942e285cf0f4e050c7f7cb0b0cb600f412a86a120ee11648464c17a1b6305a7e3c0ed20c12b260148ac89c8b0a1c7224fa38b723e8a6afc5351abd2cfe1e78b3e9f5b12348e64fa78412435a7c9c117222937d66fa916294270824509438b853e0e2a0dac613036902f62e380bc9ef300b47bc4f878286470a7bfc29923293d2e006914c9e0b00347404eef850e4082637c74b18dd323629b8c8c89b700a426d459b8e0e166a75cc28723fd0d561aa8fba9d6f0a5487845258a061492453c5c1114d3aa62e28eb29ce30a548874e6589ea3e1a731c37d1e9512fe11984be836b1b840da864299ab1b8477c864299931b7c4fa47b98d7233222f6c0431b4d030e02e80c30f721eec2c785ed10aa1e146278a01021604443b1856f0c0a14fc21c84aa90571b04318882b0c651b2e36086cb0c6531ae2678a4c8f73030c345c7b91ddd030e34584c90a52030c75c8c6a81871a2c26485290a2e030c02e905518d61d3402c829d02de18d431984010d8a479c66a4df783363dfa6bbc1a1216a18d41d39108994f1514653468b8d1625da615cd771cc92d462a18e628d17259402e80c316a21a2c6fb8c2b12f239c44b84e91879a25aa738c309068225cc49a86dd04de3e2c5fe4c2b859230ac714c53f15dd37de02e8df71b012b66037888b10762b6468782ae96a338a473880c312ca25ac4a68969061247dc02e88e596a225e447888e5123539c634580c29c37181470d856e8d1701743da87630a7e05ec3d2825d069e02f431886332366)))) (q (q (ReplayFast.packedGroup 6 0x25c44b3896f129a370c1e5839b10e107766778cd501361efc33f84090eca316413c81dd03b2479c1f68a29239e3e1c3a5841b02ed316619d87bf0e721b6c4bc87bf12d625a44b8896712de35541e58c589907003468e4409813610242e385c3007a1ae47514b698c0a388c0aa856d0222320a204c09b08122da25b9ca29040607e4217800e96d31efc42486b923664b1c5b483b7094e17fc2a18e1a8813212466a8cef23662da48c5409b8e9e1024040c09b010115764c18985131a261c1cc898a88132dcc2c78ca716e6479c20485910aba36061008e790d3d35ee2a18e8f0d121d8a5b9cb731ad3329c3f9c7bb0fe52dce20485c716e51e063dd87810f112dce5b9874d205e2d6414d927296e7133c26885650ac6003c5248edb17c1285669d8a150c611cae395896a87930f244d94b05925224ac1cc892691cb3eec5148f57160a15ba236d1e7220110262cc8ca7081216448f38e792586472483f902f08762dca204ca291f7611b420480e50ad239e47ab440988da1d2c4478fbb076e10242cc856f087212ac6b4833b22ce3b6c1ab90771ede231c3518e7906020444300854312f225dc472877511fa242454887d71aef3c241b14d6997c2228c72f82ff0d2a2872236cfbb145211b269dc635046218c2204c5990812329a672c1350072462c7158600994f25e41568970881316646538039006e1c34075811d111e33541db8ce5038e33bc19d88e50812003a472c9790a920a6410488e50d360bf40bb86a3060218ac4bb8775120623f44848a910fae18b43ca8aeb06c235e411e85bd1017202c4b44cef99aa03ac95d8be1001d339666a8679149a399c0ca91e72395335601b80390779329e2a18151194d32b61668cbe994f00e401b870d111e12ac300859123ce39e483645998f76163c42a85990656436c22f8a3d0c0a17fc8e7854302a931ce4ef86a513a130ae4ad896312c241744ac4c15805600a436c4bd584b61a825e8c67f1199231e46382fc97971d0439b825104f52ede00780a518e52ebe13b81f0971f132428a85171fe22e3a558c2cb156118e60cf8638971f36942b94b8d899214547f8856a97172f44316433984660ce21d4c23307512df623183be96b32f54582857096932c2417b4afd91162e12447cafd111d2c160728e78911f3dbc4474afd8d8649ea57dc293041228fc8b486f3007a03ac17e8baf1f01287e2578a1e947f1bd41039168842b08544d243a98db20ea451f46cd8d9a31a256cc2930336434254ec0290346293a447c6c3086648645b28bd5111e10ac2b980ed1ead290633c82c92169286e1498f811f060afc0d18083005d2396149819b04124a0436286c320dd235631b808b0c65234e1678764915f0f3494d48ab81ca0bfa424c6711bb11ffe2ed834d0f511e063c090da8fe707842cc479d84ce1c6a2ccc5990f091d261a687488ed7464c3a4803d0b37166c14d80ed1db11d260758be1006e176c1de8b8a8e3b1514345c68320250ef621d83bc8b371c1c103859b08761a82343c7970f260cec36d8ce2883710ec86a43c999ca26c2156d20f12ed08565db89ac810325944a6821501020ab44b840818f760202156c6870836030c1e489690b8a170c4bb90a70b5a33344878845158a1d146df8ad71d4e0c247f284d70b020b74386823705591a1e20d80c30b5a0f242e285c312d225ac2578ccd12222254787890f158a25cc44d897712ce0a3c1468ad71d4e3f9470c86770b021a8c3f2863116ca001c1c4842315f919262a184b38cf22a7220dc0c30b8619c46c087bf0a7e12a43b68f751f2d0f2606185c512f107ee164867903f639646bb8eeb00390a4629f88ce842b25c44a6841b12d6030c2e2821512e60a444bc421592d2030c2e285c30b8e16b485389790f2e244401e8977112a413478786a30d0e259a0fdc1a11bee07be0f981ef049a072204dc09b0b5a171c2e185c509661d140fd8985007a182c3088613130610544c5898d12fa0a7c10a89870dba1e4c488890f10762b1411fc31913f63f945bc8e1708a2192210ac68b042907ee3a285c50b8616b414f81fb0b1e1eec42a8785060208cc627833102222cec11f89a513b23334478891110762ddc49485430ed644c211fc7bb0e8a182c69d823f079212ac30485430fe61b04305874313962fd44c943c99a761eec3a486c118c21e6448888f110761dac1e4423f8d82268a0fdc7450b8a170c2e385ad0a9208fc0fd803d13b2275c11b8cdf1bfa41343cb85810b06243c56288451b7e4a5c156c7e9105e084a0fdc5490b5a171411f85c3053e182c156821503f63334478879d122219e444a871d13723c3c4cd471d999a243c5628ea70d4618c48d98b6483f708fc4dd89df13ca267478781fb11262b147f242158e3a08543ced1f11362264c3cb8a6b1e1d1c7610a89d0855b182c2a485ad0b8a08fc14f83330e8a170c2e3853f0e3a1e7466688f11222243c341883b158a21143ff85ef0bc62124156830316ee24bc166906a855b0c3c75386a30c6218cc1d883a702f2067c0ca82ad005e003c03180e30235212630986110c161d1414f89cf23e2272c60a830f1fc636fc2c086488fff20ec341876b0ffe25ac4bb830f10172b6448d47ff939e0c3c1e4479d937627944e883030cee239238ec71d0d721a1c01e471d8c1625ba345c6b90d0d12ce04d85c50b5a) (ReplayFast.packedGroup 6 0x1e544878973158a1dd42afc6a512dd05ee04084090e5a04d4264800d001205ec05e853f1f0a18cc318855f02d6180420086568f03082414c84090e5a03ac17e81350992003452486510ca63e9c2af83e902d618d429f876d88021802204ccef0811106e81780939ede020420d865f0b32024c236876d0f0228a4655803d097e3caa3c0c405001e10ec47d441b8b3202047b7809308da1e0439692bb0836003c362843b007a1c0c47d47819ede1db666a925c8e9f00ac65d473588721c04524472d87762c2c52586528deb231c7e3441b99de484a204cce3080b1c0c01e43bf87b63c121ddc6571f221942174c3e9148e003a127c70116b905ee1f4817b1499077624684890ca106ae32984910cad06a61d890da82f732e432b40c385962952040c0810b8a030c0bd87b50f4a1c148c940b58f7e19fc5a84093805a163488040818102170406180930b821324294851720aa1efc57b87630ece2e347f886710cfe479c2b98405171e02fc303872d0e6a06a43a64093810217040618599194e13242e09055205e024c1ec925c812713242e090550a522e347f881dc81031d3c049808081372c144974093812614fc04d867d14c1026e04d81ab0fe6093c05a82e91f021b640148cab07750ba62c68433239e3b6c7508356849f223c05a86c523ce41bc1038695239e0d5a05ad07720fe02d4962835723ce134420d91ce8357093c04d82e903560c9c65342e98136223c451424f813638a404940b5a0ee41fc1ab91e70b8e440204dcd6901360ba405a897712f20cec127825d04aa41dc35086a31cf210ec07283bf0721093e19d83570072171c075870d049e1a8c36291e725120efe180877511fa242454887d70f2a35e476b8973067309bc49a40b581360cec1748977016a097412a90770d421a8c3628e790876479c07283390ada16b41c883010be225e21c8c8c71e1a421219cc03700763dbc0ca9216816b026c19d82e9012602d44bb867706ae00e42e380eb0e1a093c35186c523ce4a2418089790eea240c47e8a910f2a35e4405896a849f171c83f91e7147102d629f8019059a34cc1ab803b0a7e1a0c00c8b51059a3e5c2fe8f9c813735a4049867705d2026c049824f040e02d47b7833907de003a19cc43b074e4a0c1c88b58816b0a648438ce28137026c127803b040e0ce412d80b5077e0fbe14d8b26816b02d463a43bfa3aa347219cc20718ce0a6c19c40b5853202d47bf4339840e338c3508d1d06fa003a174c58f0f01093e04d803d0b8610e447281dd8b2236048f340b5916222ac2b0409b8b8e33ba049c74f0102026c05a8a3f012506b67c082e9097e11642b741ab85262ba417b80e501da2c2413940b58126026c37a8093016a026c7b58409035616b419c833b049e096412a897712f207743cb890f158a1a6c01d83ef0d461dd41808f0d0fb20efc0d641dd8f7e0772391c3010be31e5c5a0877488cf081c6334339812600ec1f7809b0812081c34d86bd19360efc07291610e4506ae049809b0f7e06ac19c825508ce1cb434d446788ce41f219cc1ab012600ec1f780b50136102495d833923321c8a19cc0370f7e1db48f381f904ea1cf412f84bf11a506ae049803b07de02d404d84090f7e06ac25383bf0672093c12c873919361afc0d6859109a244020d6c03700760b9c35f800f035a3dfa19cc1ab094e3dac3df83390be21d8a19ccb731966039401782750e72097c19c88d398f60712391cce305ce003a0d5c0370f7e1cfc127827523ce1db2049c0b50812026c3df82ed0356024c14988d30e521c8c1ab92bb0eda16342c88f81169249d2391c72301161ca401c8cef07de04d457d87d905ce3a1c7c0800f1956479a1ddc23124e9024e04d82ed03561efc1dd88d30e521c8c1ab8039026a3a1c3038cd50b22479c2a18093258640bc7e3800e91a70eec04d82ed03560d5c09a8a3b1d0e234c56491e69477026c17681ab07760d5c3968a3920da479a51cca29239e106c34d43bb81360bb451c809b016a0eec51d827b159308b465e4a3b9476128c01e4a3b85da234e3df84670e791db65b485430bfd119e5648c9a87770bb467741ab8812026c3b681ab06ae335457d83bb1f0e003c23391e71f0232aa0d5c09b0f7e1db414980b50356234c51cccef2185234e63f88a28edb02d404d87bf0eda234a438c9b91356273c4cd8961129233c4497476d81361d063df85430ec506ae13d822104560bda05ac09b0f7e19fc5a8801d016a170c2e3803d04ee06ac164876d03e2179412d873e8357026c3df867f16a202d42e185c7007a09dc00e840903563b6c0eec73f0bca1d8a0d5c2770b8e170c33f8f6b0f7e1d8c2f2873f0e823e4462c81ed053208c40d540b581361efc33f8b51003a077401b8277016a0b240f881f322ce06ec0ce92bb001e10be8f3842e816b026c0ee8277006e1efc33f84091ed602d419d8edb10e21cfa05ac09b03ba1efc33f8b51003a3dac3b18a3901ca326c3df86f5016928e651d8cb323ce12fc51c4cb396e648042b64a3b84ee19fc3df80b50e82095c62c85f114760bea62cc0370076095c7c882ff05ee07b4072856083bb026c3df8c4b01361efc33f8b51003a3dac0ee8357007a128c5b4859123ce09e4659822704620ce40f6900d05ed077604d8cef06761efc2048f6b03ba326c5648871892e25e44b5897712d2)) (q (ReplayFast.packedGroup 6 0x17142648c9116e600f409f813b03c101760ae876b0b8a2fa402e80c90a9203420f0caff150a15cc2938ff082bb17142c78b8d0f5207841a7858f1d5205748c541e183c242ac3c64125824a00ec2368039069e3c2a236c4390e0a17145248f6f08da15cc952837489af3ac46048e5c824b1edc26b89730f621dac2e2805d0192152406884c9024a1de421d897712ca17cc01e8707155a2b1456b8ea70aea1a8c2b68ccb00ad17ce26485c502721d4c2b688ed0aea36ca092c5c515fe2a1429385f31f760faa068c78f12ee25ac4b2897112d21cac184875111da23cc4758ac5118222447538e19164e2e7c7f286a30d4a21e44b780d10e8a0a3c1468a6d0f8a10a41e6863107121faa068c8a91052201c422889b0c22184c3e28da7024a362c0688d469813113c228888889af1edc4b987b70f621dac2e28c7706761bfc4bb896506121d5447688f7158a135c3eb8ea723ee4a7435186a512de2f6e3318e589793127438c4b9f8d563aea5c7ce2f18692e362e28ea904ba1ea25b9d1df19212da60c682ae96bb25f458d895284e747841394b5987020fa25a8cd0700e52d26367873a968302847554b279c32471c73e417182e2070a51bc1a1058e0af24ffc71b0e323ac47a948fb82f223e60318eec914f0e6c559447f878e11fa297c00b07b214ba3a4ca4f033e00ba182cf530fc60c141b04659860a1f8a2ecc65f0775103e336888e87db1f546f343bd9d4e25f2168c989230a30244bf40e98cde1962064c0e9019217143db88f88497092c34d417f81c636da098c1bf01df00640f640c98b8a03a455b8533019201443fb40c9898617142c58fbb23b6171455b80e91c3e229c261858b13fe3eec077853311f60e2401e800f231e04c463b8601081e171445384c30b1627fc3a480e90a662adc09883330c02125c2ec8e1f164e04e41f6856b08663eec84f80631b9247dc064875305a223b447988b5158a2c0c46c817f146e1b6c34892c904c21c7c1de922e91f72f5c07440ef806e1c1c47d80ee966f25243528944964f276c4e689e10d4a2c9a51bcd530d4640ec4ac8983146e273a593c95f131227344f089d5242a40ea582c4bf216d166e0bc8a2283d70b4c0f540ef806e166c07748fb805600a447d86d9087648aa57dc67b21e9104e3308d3a877b27744ae830f130d05fe57d89d681d317644ba85c5184e104c2e2858b1f762adc0bf84c3077a017458283ed01d21b142ea800e960b130c2c589ff21da130c2e2858b0ad60ef455b88a713fe10cc7dd89770ea223b45628f5115931a8c28e44138986162c2e28fbb156e104c074800f198e1714261858b13fe15ac21984ab156e104c09886010a6e3eec8f78ac895f7274c4ad89fd1391104e2e284c30b160ef47dd91ef08252b262618e08947f2cac3184a37a02e2de435185750d323eec2b68433179123763ff89608bab06643194599959e00bc3c5822f0c6513e63a88a3720750d5616390b482ff28fc0bf85d506aa162c63b84c313fe15b446e813b11ce1cb21aaca3f0baa31dc0bf8355098647bc2c591f3156e147c09f84f882ff1bfc2ea859902fe28b401e4a6f939e258474d8948947f130c2c585c5156e27fc7dd8c7702760fa451dcb0b1e0d239e314808a914f1ec459b47ff9b82262a3d6c3ad05e51c2e0df8cf48bb3176429c87ff0cd62c5a2edc3db0831176645387ff09861bfc1de87ad0bb2176c385803d234a49a468088e08f5b1bfc63b87ad06aa0fa47838651201e0964762470b877a1ffc261874d0dfe17642ed88e70e1613fc901805324e50ef6261874d205e166c14d8a3b001e28fc1de4a4b8526288c191822305f9291e1c086508f5b1c243d64a3f8bb2176c01e4a3b8bb21c140bf429d8016003414e8bd88fff1ed43ff407b80f613f251cc5392121240629c8aee8fff24042cd87ff0b8a1e94514c705007924062e2805d17b5239618c890091c3383435048d38a7a3a3a455d1831309228e33b8a6e911f1c0c7b0487187d20eea3ecca4d1a3a069401683b684070204101808a8f031c0c350470b801a00f41f4870b19b11cd616588e08b330d2c8414565a4660d82247c17b07533fd4040425196da00f20bdc093010205ec332839104a22db42cc803c84a30204049817b0cca09441c8c48f092619420bdc7f302f5080e231926c82f705ec049808107221d2c26784c90aca1cd41d4803d04060bfc396825d0cd60fa466c47359ede0e4681783908b3303ac1d4c14317c10e4604085990cbe05ec049925f1e561c0c10386a10ace10ec1d483908b3302040bd809304a3171c396825124bd0fbe2a18cac84a31c0c10386a107de49ca126c251049a194a217c5e50bd61d8a20dc25304ae194a0bdc0810e6a0204049848f0926194401d8ec4812702040bd809288130f9c82a417b8e6a10e43808e9f1ede479c2b540938102024c3df86650dde2d6c0d6846d085e13240bd41ad84021afc34d417b8ec614fc1f440938102024c004800d02f619ac81784c907d206b401e82e98e06396a0d6c081012605ec81784c90cd6197c33685990812082414c800d001203ac17e83011f4e1b6c32682e902ee06b41918b9e82f702042cc80930812082414c841b0e5a03ac17e83010f021b6c0bd833b0fb225da405c4f112dd0ba609a813f06760204174801f1016150c6728e970189202e43887d992f2) (q (ReplayFast.packedGroup 6 0x14f41658087018d41961f3839121f534fe1378c350d4634fa43cd09310f21bca830c9971336264c1cc8994a0bb22dc445883514b2416615284e4a0a70bf417b813b06ad414614c8fb6a0932c3c8c98b0f0f52438c2ef803c9b1314d481584fb1b124812794c02b0e9e3ca417c4b1996323ea277ac4b11dce137c7ef806d00ce3bd255cc4cf15712b4e1048ad2868f1ba41a387949a47184469150478f6e419257dc4c7098a003c1d98afa9ddb06447769228a08b0f6c1d2841884bf00f40e090eb0e06097a81fc1c119b6194a81ec3e5206f14542e485138a32144c28a502ba13a4462814d013204339e456dc6330c62068c56d50138112168427d501198a6424a0d3c231034d403e1c883baa01b1164846900c9877050c61d500d8d2219427f9c0df0ae13f662bc915a9faf15e44d64fc78af22f8a7d3caaf0aea1dca53dcd6f14f53e7e2a18a629f3b26a42bc89c29b7b36f494789f499a30f7466841eb889230d2077c0ef03d53e1e044802e9eeb14cc6c84eeb8a8200647754e399c72378273bc0871bef14dc7624355858e19ec0d083551bee18d414b91d48b2f01742cb869b0d32425c016908c8b2f017436186c5211a425c35041678b2e059a735c79304921e5a6d1c6650cda23c256fcadf0079289e3dd8a2712f219e46d189349c4317340524da38f7633944b286c1150a0e2c4a64b7399ca43e42e58b7305b62b36566845c99cb339456785a506561e2264cc9791e9a25aa547cad510e62eac54783fa983b25e472f8e2f1f1648e25e0c5b11ced2b0e33b88db0766228c7ba84210bee30c42804aa7987e48e456182a6944f1b043c2863108c239aa41fc71306cd1e1e3c387bb0de60c046a98c3f16ee20fc553883d144e01bc4b387bb1781305e2948c0497830e6c60e857509c61e143a18bc08f7312c46d147878f7614fc3dc80ad053e0b3c3b346f38f12169464c45a39c4224fa1c2c7bb0d762cec2d185a50b1e1e1c6298225142e1bcc34f843d001600341c28c169e832cec62986bb0f0e08948d64f3d85b61e9c24987a882f71eec0bd4d5d8736247a232c4cb0a2d09ce3178500844f13dc27d84631ec505ee193878904e6089c02e859502f509ce193878917e20a4c0048c990052045c79e4227864e1e1c3c4846517e20a4c7a0822718aa00bc139811702da3cf269fcce11aba34fa7bfc5cb16e53db604b87c69ec3004c9484f578e8a0a2414580071a421fc437486429baf1b046eb4f518faa2fb27a3c181097a226a79bc22d04fd3c363d88d539aa63392785c559088a1dca5f3c4b70b6233a45f385049ddb08840f64eeb89521a0420f4d539432354a677c6790d8233bc4154bf5896e16c45fa4ed9810a054c0624ec58b3e13ea75dc029040242b2755c6c520d92bd62938af48b5704642d54ea98a6e3622752c3df206e0dfc328865713f2096c720409f8142027c128800e8a27144c0a083ba9d433db43c94e7f9cfe340274fc1a10c5e35d600d84209acf359c6ba80a122513a5e2ff860702260552697d0cf09f5335625f81190c6e11841be8f47005d0a8e26283ad09fe12fc31b4045958a2a7c2588ee90ee6137c10f8101089e1f843e580270ffa218c4658d2f008a01cc1518cd51135011600180451fb134be54f84b109be113c1cd86b29a23000c0218d111a5e11d623a8426945713045158cc70e9a2d3c00783ad024a17ca74ac8e71e2539f629a87f69cef1e5c3c98ccf06761b6c1498ce31ccf2f6432cca2b001d0c1e18386589cc340ac4494a47948e07747cf4c71801a340a5b3c6650f7e2e64638800d16ce0e0437786530386106c3504caf995e01744d74e5f9f1a25da638c6650f7e2e6455a87630a7e31c47eb4e5b85fa0bdc09d8eda9c370cec17b8e2e98e30fa4889803b1c3526be63889af133d38be85389649c573b9c2718e2993360e6c4e74bcb894e2f2a70dc6f7224d31c64d78c709c13173429485169ad3130428c8515028235a26dbcd8b214136ce46383569a9f148c2608d4f14a1362e01c8141165643ea6b4d0a1014a13ec00585a70771013e26084fd227e013c0058a51234e146203dc53d098e01ea6aac7870f121b2462a46a78d4e3fca6a9c7890d92314a6a3c6c5213934ce29a8c049a0f05ac6814cf1830e1a947164cef8f7633963c387850652314a66ccb0311360fd4157828b0f8a0c5c3f04cd59d2a1aca59ec319167932f625f90f6997739dc04387831cda0ebc2804cb39746242c5fe4cab86c20d8c131928c97ab35bc5ea4c7f8f9a21ac2578d510a0a200400183d298f71d2c1c3404980ba01224d7c4b1095e26ba1e4c3c91375316600580aa981f1c041dd4c09851640a25c6c6610c612bfe24384930c0d2b760cd8abb898a131c00740cb81120b2c29e90bb01952a163dd87870f0a21e62d18e6c90b3451c28b47a185260afc7c18089211d1e3650184e28ef3197c0d590e48ed71b04415876b0922192c3868ff124311dae34c869b07023fc48d986630c6e05b44589137099a45422f9c74b1b1117163a585cb10b111b618c826f181e0d8222bc965202e25321d4c1730e9606ac32987030d2246e20f0c79f0f420512092ce790c6e068c0cd909908ae00ba064cf3f1e720454567405d81920ea44ba85c5024a2b74092805d0b8a2aec4b940d18d7e32f439c405d824a17145f480d100b905760d1863281a3) (ReplayFast.packedGroup 6 0xb2c29e801f01962f4c063813300f614c405588b9052e0ed473a8b4b058114c62608531178901ee06382cb0a7a2f4c099807b1b6202aa5aec03720a52c3e6aa83291432344a583c03100661baa298c2cb0a623e642fc8bd2959b370c18c8ca4956b0f947824aa782861cb2552cd990c4d1cfe89486548927124c58641d98ca6076439f4841908227ea52ac2951d01279e16489e6944f0f9432849198e3a35ea3b5c7bb19c9158612c81c6899b02842e6851a80b3133402c856112ce25344b98bd1126a13044b484c912da25dc2bc8319156a19c44b7839b030e3d9c7634561870a25ca266c4cd0c760164387876b126a24643dd8561144e35ea48cc26f129a13244b684c112d2016429889770af211b419d89190f6a324248cc4c112d213244b689770af2253418c870f0c7625e47178e8b17161a8c2d68bb68ed714c426084cb20d63a3c0f185dd8f761ed465344cd80b213346eb8970899b13341c289730ac21eec60b894d126a25c4137865f12de061c6a986f31c5e47dc1808b068ac31eec60b8385159a2dcc34444cd929a24d402c84c109921334265906b0e961dac4b9896912da25dc4b8857905d21774236896f067638bc32f8919149a15840b6810b05fd246632f8a4d197205b472d8c0c8ed73e7c4b845dd9f3e14c458b85cb0f6a29548088b0f017e1172288d08520d90ba64fe831919e2240a0f1c679229504964e0892b12ba2a8c4c340598a52049428885cd00b22ad460b900f0ed20b3c26084cb20d6452c48c4059824a17242e6803d0a5241ac3a580590cda19e433f81bb12321eec3b381e324490166294805902eb1efc2ef4059824a17242e682e90d1201640ba42e9824a17242e6803d0a22133426582e882eb05d426084c9095a1dac26484cd20d61d6c8968be1217231d2092c52902ea130426484cd099641ac25681250bba0b3c3b387bf0f761dac552851b1fe20fac2488a48954b02946d2813f17c117762ee81250a52133426586790cfe24643dd850f0a362f7c052491982ea329a2eec175024a14a426084cb20d62ad460b8769059e452c653427fa0d61d2c3ca82090db641b48428c66824b41ac2948aa50ed20b3c0de90890db613040ba89790e9600747768f4b182e2ad42668125099212b4207827f03da05e40b68aa70bba386c48c8976954f1d3c88b8560923347dc5538919170615e45ae897297072e544ab4aa792a60c645534b5d94222d744818919116e222c5c1896f12a21a946ad4aa58cbe19b426084ad154a25ba092c039024905560aa8ecd826a117204dc09b12612ede26484cd099641ac3a582091f0a1a6c8378ff1087a1c3412e8f290a351e7e356831b1d151dae8d891e30f3e1dac508890311fa222c5488b8312c6253c6bc8bfc9233249448c891d0af22c6a3cfc919126223c448e415588ba044c0aa476b8af2255c4e38b5f1301143e1f5848300723a5a0bac4cb02ea143c3da85291efe172c859904305b646022efc7631d9a1d9a287d11b0a1e1ed43d4450fa0d61d2c28785df007a1dac3d387630ece336c0f182ce8ed7177c3cf875ba0d643ac836432f8e0a43b20bac7b5065d04961f380a50a3501665db8059024a1eec363412580b2305c1c2817b14b61ebc3ae875b0ed63134835874d0a2a146414b8f5e80b3305c32f86c1070a148c26086d30e9a1ebc02c8f71009e33040bd812480b3197c1d68d4f00b2003c0ba80a50d3e1a6c01b8fac976f19e460b414189960034005852d07b2145428c8141176d29a60de8a689d030a5c89b8e809abf0e146af50c58aea424a6b4c5150a3235a40a090a109f9430e4b584b712d92a964a6893512d2246c5528966a0bf01840074de38f4e050c3d249bf936616c44df4d499a9226f2249c52d0cd60f7c6f184930a2540463da85cb0f4a192c28d411388ba00ac089905e8d9b19cc3664e938c26226c0b186449abb35744904da98f762a16542901104661bca5b9c7af182e14a433b8b728d8f1b1c6d441f3859206845ed81f3045a3a4a85dc529162d3a4e0d08e92a16f0f948a84cb1801a32c285ac27b0e7542ae6298f3897e30a5c03e82c294b72fc4360909314e2296c08c8124a15301f4007509b880245c2824c5cf21352b3667990f90a52172c7bf9049161e2b32853c2cb0a8637a23e9c26f06120d043e98fc2a14b41ac5a74da98d8229c43c28119005e08bc66a8da89baf19b446646c78d8e1e1451e84611bad426e2e8803ca12b14d4530508f9cc6123434d4d03841218c48378e631f090a6e0858be0816f40bc3a68d1d05360eb40074077816e02e40208076990706ac32b8d03234a320a393c7290e4e182409b85fe8c9b00340048cb90c9a18ca6e7d08b1b9d421e79282ab1e620abc14583171cf533660c3860b116a2c0c5e386231e4a0aac22783950e8e3362726ce4d0ee51b7e36f91750e31421601c90e087271f1c1c987e2a1070a4c17e507fa03a243a83dd01513c541be34d848d0d3d32d63808cb480a30144149803b040e0bdc12e874d20db132c26484598d361a8422c843c80a30a4c83682bd057e2c2417b82fd0276014401e506d852617741049039a0d61d322eec2f705fa414c09d8da5007a177438290390ebe146c24486a080a30144084808d01e2148c2e990a2a0d71334265800e9fa30c647e85069835e2eaa15bcf81056e13ec23084fc818f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1841498a410d863e040248e790d821ae4351807f214a038c4bc896d02ce05fe2d8896a82df18043af860482cf25cc4b886dd0c5a243c4898ac511b205965d1810d929224ec7d4893e820f041c0a78db281c702242d0853504e6288a03fc2930412066c63a919720a5018603080491cf21b0435c8e2f12f2022435185a10a6a07ec2808e35202625dc31790df06021dd42f888fd137e2a4403f80939e2225aa030c6c100921ae435181fb00c101f64ee89e51372275c4e28bf513350186717897912ee018403e89690af201fe4e0893f13021b74659407d90ea2692030ce0116850126360805d01261b1473c86b90d46479c0298061021a059c2618e1f191a31b41088265052e00f411b804912be27844f1898913aa26dc4cc892d202e1b741e5890311fa22545dc8a911f4622bc3238b39192636f40b28f6c80931b148f381670d82099473c809300fa012400780e300fe2adc3fb85e9066605fa024c6c523ce059c2618c6d052e00f413286b90d8239e4049805300c2387c646804900ba1a8c173816f03550b9e5998166835700740d582d316ad06ae0d591b0852f479c6e742658d8a024c0b3807d1f71084635189dd13b640544c342059c7a099463c4167821a014c02e80610d821ae404985491cf203d43518211040a059c4dc89bb136e26cc4bf87510dba23b447988eb16022b1446c8a911f7e2e7c70c8cfb0f2908164d4897d135626b410289a482cf1a8c35c86c11cf203d402e809300a6018408681670422152414b89e113c6262451889d4852f12bc3aa88ed11e623ac56288d911220a5c4c689e513b22e7c70c8b270fc622a444182ed1f7e16fc096850924d60b9a176cde71e1e0f3c173c63f17910a5e3aa88ed11d62a4456284af15c60a5c4c289d71c7a2e7c70c8a0f19f6316a14bc75511d612bc57188ed153e23cc46088d90dba2a645e684d70e321c6c09782450fda1fc444087e11042127413583cb1d2606da0b3c10d00a6017403086c10d72024c73c80f50d46059c108c9dd13be269c4ed89d3130e2abc3ba8773062216043f0875511d62a441a389b5049e33ec62d87ec82cf0184029816713aa2abc03086c113ae024c55e898482cf1b0402e80530126152473c80f50d46059c4d4897d135626b4102c7510dba23b472e8ac50ee638648b6416780a6017436080931cf203d435181671312262c4c687510dba23b447988eb16022b1446c88c115221dd45cf871b0c8e1e5410b8e3b1ba5059e35186b90d82152402e805302ce41ec35186b90d82152402e80531462059e4f289e11eca1d4472e88ed11e623ac5808a9f11b223045488fbf0c8e1e5471e83490b7a1fb475883cb1c85043602986c523ce017473c86c30d821ae426485c118da15b408387c1210102a60ca923080c31b0435c805d00a6024c3518061021a10e434880a9007a059c2648cc70e1646c48c881ab8ea623b4562845682cf00f40e081aa8153043434884390152018400680530d8a479c02e8e790d861b0435c814f0b8e422c26490e502d6059c52686350ca21004201860082cf19842558204821b018436086b900ba014c36291e7012639e4108810d02ce1a846b781ab0b8615bc083865b090608163e086048357003487241678e0202f401e410d840a1e02054c0610d8a479c73c84c318da02a47f985ce81531b148f384c318da0184006908b0d2a1a4401e81c1015213dc28f90e48153239c31783a902ed018636291e7012639e403084c31c3e31b403e800f01c601fc2b88ebd1c6a422c473887080fb130c21d83ad02cd018602986c523ce024c030800f1f7610ec17685ad0b822f54381807d05ce239c32a407d878225d44b583ed12d1018636291e709a231b473c80e30ada014c02e85710d2216b436086b901261b0c351810d1eb618ac03089e113c641344c4406180ba038c268875311da2b140d5829700fa2fc40308301015106ae22b91b0821b038c8f384d10ada171c2e085ad021902a62e385c10b5a3284054410d807a0174268874d07761c2c14b83c12322478c1f68cb680a71b148f380931cf21b04086800900161344071856d18da36242e085c70102197c60188710e9a33cc02985ef0666046a086c6c523ce043400784cf1f7610ec1768d890102197c20d8780821b024c02e8e790d8606ac086829503363df416583510a6202040448e7c8a63066c14a874d0cbe40fc61184c30bb631ac05380c7029e05120d5c6c523ce024c73c86c31ec6037c73e80810cbe0ea43a685690b9e1c0487f81aa821b1b148f38e79021a130c26480810cbe176c2b784390d22291c6068d010a6214fc0b5803d0c6a053c3b645db8b8e170c2b185cf807a43ac3c0410d8d8a479c2b8856d18da422c34885ad0b8200f42988081021a39f2298c00d03821de2086c0630126017436086a312f204348278960821b30fc076c8e512ed024e02e8979012639e407286c523ce043436085ad01da25da054c9b9012a02a444c89ab0a6e1fda086c10d1ede15c2086cbe1225a2922076c6a308761a547bd82ff05fa0cec39140939cf203940768ad300ba1b043628fab01260c043518977194225d2076ce7901ca2ae47bd86c523a603b400784bf022e134437a40eda3a63dbc21c8573021a03b4017842b001d093e2578ae281970e9c2ed40c7849e00f2055c6030c12173c255407b810e) (ReplayFast.packedGroup 6 0x182c4b4896712360e6c1e5850916ae21bc45e83f907f62fdc05787111ea92d5e1cd860b116a2a7c44d8c2122b647dc8628976969b182c29a853f1126225c45a8873118225a44b3839b07962fdc1fc87110c3d2d2e6418b43007600dc0e088710bb20dec68e4b439a1a320a591c5791de92a8e4bb891b12da25a449a8aa31732253257ac53f0d062c5a4aec95912ba1a9475389090fae0b5c4ae89330f86315a485cba312163d32570d1890f51141e25b85b30132141a022c5790089091e32282470c812b7e1a28d7695bb3bfc3bb44618056129c2308de08117022c7894ac78afe323a55ec4b713dd2ae63db86fd20921e9255bc75515263d32541c59d1879298e28c89eb93d641aa04fc3e507ce027a530c5bb1fcd04e653081390011298602b813901e129064b48fa912d928e63f086a70312189a518cb230dce3b7a515c57d0ee50a0601284510892115c69b828093cf0e6c3a18a8b1702061c0c481811a561f6c3f084510896139c1ff806f0029278e3a88ac71fc526263738a828b6f16dc1a287968543182c45a8ac511362b9c150877493030c6477444dd8c3613724abc4e51a1e3f42495c5431809249629a8a62922f1cd403d48e7a13a140246fc63315b6068c0cd82729173331c8d448a98056116c6f044038a6a13047b890131bc2116c20148a382d6069243ac01315aa2a3c6878fc2902b16e457047f787be13242e085148f471efc79747798ce229823b6c4c1202628aa3b2cd55197a424a3afc33b04c912162558039090a41e217ac18105ea0fd2340c681188d1c8e37990ab044a1a6a385c08f1ff51c1e32f88df11a91bd623e823d0fd91b7e88482c28c571aa40c28d5a8bdf10c401f452d8a5a2bbc00d8d59177e19ac1ef841d1d4a17ac87d40338962155c2aa8d1101ae00cc21345db833e314a2e8cadd19b917162e680a115e916fe2c1806d176914c63aa88ed158a160485f88888a5f3b048008a0e89af1aa418a81891bf513461a28c5a899f1b9494f4045953e011477344c7851601a415542f58e861d1c17a44579ae6188430f81810725111e29b84fb1f424ac2201c4ab090617245ff44018f5e1e9a1e7cabb0e990eee30586de876f2aec6c441e3801a078a1d4c00d22950e5e02e89788623132c297414f852a053a14dc29513cd039e265903c8193167c06440e18dfe1a62007c0e1001d036e06d800e8123039c007407980f2003a02fc05f001d015602a800e807f00fc007400b80160242078c00b01e103ce00580f28013002407840a58012029213fc943125226547e189d284cf24844928ee9125d089e49f8579127507ee73c906e83ef051c3004169896215dc1cb8bf8824b12c42bb844717f1029e04285a11699018602486c10d721a8c03080a7023e25dc4b9894d12f225c436e89fb11fa2a4464c896c823f1a8c35c86c11cf203d40248061015601f405389af0cf22c5c13281670a7e150c19d91f712ee1f0c3ba890311fa2424445883b106a210c3eb896512d20b7c16e836306c204940b4811f04ce09b40fb882f102a1fa40a68fdf16ee2542096c1791641029e05586790396018473c86c10d46185485d8979014e1d2c835815712ee25340fd8209025a41fc13f41fb929a47dc71787c30eea210448188fd121220ec54887d71dca0d8c1b0818d10323d72053c6c112ee01840558679119a029c0a082f300fa42ec4bc894d12ca25a45af891a814f02ac33c807d0d82233403086c30d46029c31a817912ee25343a682851081029e29483b700160dec82a8e210a3101f6055867900c239e414d807d119a148c0278d4f0b4236dc71a407d875202ac14d867900c201243628e790d821ae435185a10a6a07ec27d8227162e018c08a8ad300fa47dc4bc88e5014e0c4425b8954875302ac33c84c7098a003c0ca863509d22c5c05584c1095a0a6c02486b912f20c464b582e705db16c44b642e78c5a244444a9246853719e457d8a38852f018c7734273957607ea055c6c101561a8c35c8061035725cc4bb894d12f225c436e8f03126904b619d829b1c35044e06e8be0814f255c777898080b7016c05340e38aea1402055c0611cf21b0c35c87b501c63c542d0853511460b3c0a980aa81c7059c13287b5009239e436186b91e7a038c0a985431aae007c08980ab0b9641242e887a3022e095435080c518b210f2071c06102ce1ed473c80f50d821ae43518ecb0a5204b2030c6c51cf21b0435c86a300c2038c3a58293052a17140d581fb8b4236220d5c7b51e7a1e3c07a8caf025a2c5c33b81130b5a259c0fd81ab120504b63c78caf0f6a14fc0fd8903120a222c44a88d912d625c44b9896712d20f2c5bf85090b5a3efc09687a50db627fa0fdc9771cbe1dd20d5c895248625aa071c06102ce038a0bbc19b15b2338c8cb81c682cf1ed4132834d06962b7a071c0611cf21b0c35c80e30cee18ac83187610eba47840558111021e0b0a0a7c19b02ed038e0d5816701c601843a68a4100921b1473c86c30d821ae435187b5162e3cf429a84ab1962409c132909703f61a842ba87070f4605bc0a7803c84cb1ed43d487a704231c1c82441fb8f6a3cf484b89770d421b6c38387a303f600f40bc814f23c205ba0fdc1fb12ca0c243bd8903104a259c4b98fc3126907ee48e892b1bda245a0d5c0610a7e2c5a0b3c0610f6a1d92071c0c300c3)) (q (ReplayFast.packedGroup 6 0x447c20781e902ee07243dd80af017e3dc41bd87bb015e07ec08f91b083f71304179411f823e25920f4c0a11c6a130429490550a32173485041e587320ba44a141c98982028429481e520aa14642e681c921422a0a0f2cd2503ca13042948e4a83cb14a469280a103ca39944548e4883cb14a43b38d2502ee0284027866d059d05de26080a10a5205dc692876708060b242ce8689216e0726260852920aa14642e690a1192e0ee427e41778a521304050817720aa14642e685e3214238d20bbc7bb015e05dc65341ab9f0201420bbc52902ee039c884902c82ef14a426080a102ee44f427e84f71e26167484685290982404c84e80af0eba00748518039006e06ac34483eb033a00340e481e90e1a3cdc425869c8357130485b4177898202840578e4906f600b42ce845b1c6a46a40bb85c90b9a0fac3368283169e0d4412f41778a5213048098a5103ca3a1a050c52900162d1c1658ab1014213047cc8db1010e17e42f1859d1bea392487d40a1801614a45a387bb12e602bc05090a7148602040bb896512f249944bb9239121e2b144b483091dd225b20bbd0a70a5232b405782930e9a41ac0cd820902ee336c0fd870c8143002c05081ab156214a405782110e061c0432584cd007908465a7906b0412144467141ab801614a42ee8b4681db02bc65340a1801614a45a387bb015e329c0058ab10a522d1c33689650f7625cc057896f067238bc72f8361109e2b1468289768017002c05080ed0f7635ec0968167129a368c4b241678f76354a096c0af12f103b6050800b015e03b43368ca6823f23c44ae40ed801625cc4bb896f126a0ba44a640bf92ee25cc4e8896305d2252a050c0af0a5201640058c17119a028465380b781ce0bca050c97312ca46c40508ea70d4a21da050c9031076330a005c05912e614a40578cad0016305c3b180b7206e039c1f388bd023e02fc2ba85e3213a145c0508239007a17540cc81c10d46496c60689650db603b449a8e2f08da25da076c9330dae258205fcc17015e14a43b480e700b240dc1f38cad187a02fc031808525621734815803d0baa06640e086a3207e496c606828512ca1b6c07689331966258a08fc00b0a5232b405b80e700b21f646d68a4c817f14a428b80bf02dd02de60b8059015e047c05b81ab0d463752005c529195a25cc32f800b0f7602ac02c8167015e25342948977023e0c64179874d0be60eb41428575025a18da0b3c0af0cbe25dc02c81ab023e0bcc3a68369050a25343558081126a25b44b483190af23b24590807100d23632005c65f0a5232b400f8059015e059c28b85190b923fc459583eb001a08440058153047e28748e4811e847f1a8c56781aa8017197c05780c50c12045c005909d023e02ac8e442118956117c0168a1c82cf14a43b38059017e059c2d6845d0c0e120c82a4167929a02bc4b98529195a1d9c05d81670ed6016432f893512e225dc4bc86dd063218b45c58911121e1d34179857510762ee4562828506d230f44b48e11047d059e057811f92ca48dc4bc40c38afe1f92057c0c30f6a02bc58b867714e61de40b38265023e3cf483b821084bb1b846644211a0920ff401e40c3818608441a780c3015e1ed43d4825d107228a41fec0391d990d3e0618211069d0fc62bc8968869f030c132825d07fa02bc3da8b170ece2bd42008aa302ce0d3c167813507e2181c2d2859f082e0314005900723fa01543a6440182ce1ed457a8f2f12de10044bb43fd818612fc1fe472384ba30b225fc0c3015e1ed401c84a115fe3a5c05f876687fb43b409f826481871ed462080c282ab325c1f540c392de1ed405781550e4625dc02e896b0186246c25f89670ece0b2449a801321862c5c1a589651fea1a244b887a50e1e182c1e585ad1762141460c828f051a224c44b88b510e62e4c5c883fd0f8e11c4441849e8e471ed45428154897f1ed41a580af02aa1d9c1648f2f12de10045428976880325943af8d27061224243eb929c82ab3fd44b8896f08021ed40578b170f4e3fd41a5805d097e19fc48c81550b5a172c861860b12ce43344b541558f560b6c0aa44bf92de10043da80af0ece2c5c3d38ff506961a2416784bf00ba1ed41a5896d015e1d9c25684b1096e25ac2e58abf0a2a1e6c05d8b2b09fa25a225fc60b0d120e144bb89650fea20dc66144018f6a02bc3b38af5116610046f1913b007a0b3c3d285cb04aa2c5c02e86f30e46280425f8153022a182420b80c518b22dac35048b395ea02bc58b867d0f6a1e9c7fa896f00ba1e942e58973129a2a6c4a1893f127a2cdc30584b711652a6e3da834b12ca2d341748a9b13ad2d3613287b50f4a412412a8c6491671fd445988fd0c4227f48f547a78f6a47dc1a5c7a70f4a0d2c8244aa38f6a2a12057cff5015d22f65b784aa815f14a44b5816712ca1e3c2948535195e14fc2a187b5015e2d5c4378893117a2d3492385ad00ba25a44b3896d123625c41e585b30b5e142404b8aa3126a004c1fd838d1a422e72551c1cb0cf22a8a5a6c53f0a6a1ed45a64b57815e059c4b285350a7e1ed402e8ac512d225b452d8977169b33bc3634a5b8af22b5a363ca5b0d8d02be4b785290a6a14fc02e80af070a2d3454f896712d225b44bb839b1fb12d363c78caf112620e42d69246815f25c402e85290a8614fc29a878f195e059c4b987b5169a) (q (ReplayFast.packedGroup 6 0x1d5447b87d711e62b543f1881f0c2209bc6ef8367067a02cc68a4469958a0c3c24a83d10eee405c228805d138615fc4ed8e170fc6144419f833d13ea11a47ce86a5139a1fa441786a3108a2c0c1438a5f055234d46cd80630766398c45682e3094a266407086db0aa215344db849913aa387423f452d872e226a288cac5092a0f4402e901713b61a944e686a3108a4a5c0fa869b0d3e1c147318d34894b15d471a8f9c8943269c35289a2892b1254562830f0eee405c228870f16060a1c44d8c8b063e3d646f54495958a0c3c3bb901708a221145818287170e0aa4645821d09b2229422087e488e7182c4d844418a9e12f40ad8eb8882b2c0c1878287170e3d647a34397843a44941b840b5872e02d4562830f015e271c77489ac872f02d41cb439187222a9a1e8c0b50259099e01880d8816b2114562828713f60d045bc86a3252e2cb40fa844108e6185405a840104ce2694040860b07a22682133cac504ce0a1c2618b790aea2c0c187853517b9099e5628b7913f61a8c4228341252e07d4220847308022cb4133861516060a1c14f82d70b4610544554267888219fc84a40b596062b14187828709aa2ddc77480b50802020205acb03158a0c3c3b785a3016a099a239c4410e1e2b145bc884506822cb407c89fb08a20a1c6df8dea88832b145bc884506822cb407c89fb08a24a5c1438dbf16060c3c15480430fd21f8440e882f100e25cc4fe8c3702b606345bc80f906820a7c16b81cb1ad6377c6cd884d00621b9454880d90a9a1e6220ac60b07a3153c44d43718c321f221b7c3b30a6614042ba85f30c6d038e0718b78866b0dbc1b842ed8afe2b2a15acebf09c90a461d28ffd09f9089e3a88a870e4105ee1e8847308f215520b9c60f051a1fd20b7c285146505963e587e5101a001c1b68ebe81fb03f408080b8821b003424640c7845e045401740bd92e602f402987350a5a006c3358cf3077e14fc0b286db0ca60434247927706a21d3402d81c121fe031c19a85690ac610842fe8144821b25e40b286e30db602f402987350a5a19ac1f9897712d226bc4b5816f121e244c56288d912de1a945c7810c82df194c4b6855f0b6215e41518ccf1c9a070c21182070f01059605e80530e6a14b44bc897702de059402fc05f0f2505964878913158a23644b786a502c905be4bc8977091e25947179239121e245456287d71a0a0c242b24107a5561ba41a188be81b71abc5178d70817b014c65340ab879235244df85b10732271203fc7731c9a23f442b85570d4a1dcc47e8a911206222c3c987971cd61b8c09389f510f601fc2208395084d01fe7d284e5008635ca029c053017a0b3c148405f82fe25b2029c67702f6017c717807f033618cc351805312e625dc49a8e5f1f12290203fc67702f6017c7178965017a006c29f817301560a4479383bf12f249dc73f83db07be0f74846810702de0b0c03f81a3005e036c01e870308361a6c351896b12ee0bb4826416f857242a473c863280ff006c0b983bf00fd041e4bc8301056a16ac31a863321361a8c73c811102de16b42f8897680ff0b0c0d187dd005e3a7c2fb85fd0235017e33b80bd003614fc0b980ab12f2123c5a78f8100fe39fc85283db00aa017c0834173894a0ec42104107877e3e045258511118e0be401781c30676041c838811b0db61a4c2ba8b8d07121e54488888b22b625a2055c0ab0cee18cc31881a30336089c1d8802f074e42140b98f81001e2ba20b9c17b02e5089e0408e6316c905ce4b2808112f225dc4b981731286089c36e91d682e709bc9328c1c817b1ecc33b8415017a12841c881dd07ba1c0424a40bd882a1b1c33b80bd181a346c4bc9209091e41447318edd038502f620a867702f61b1c05e83db12e6151436d8703007a05442d4848f02e60bca2d4c97912ca46c418485a882e7134c02a8d1d013a101c06240bd9cfe195c68085d902e6193405e8fb68d8f19dc6f283df0b8a303a20ac67701560204319863111620ec41d3848c82f719dc0bd84151ada1b044588631211e1a7a0bdc67702f61b2c0bd86771ada1b043ee86311cc60ec41d3803b1e861232249c66b0982124a1dfc3bf22110ade26082b700a10996132869a8d3b06640174689898a13ec27b808514024362325c087067117e67b88c3d0176353a2f9c6a30ef517b631b83ad235117863dd86d30d8d17761498e670412285c569448d8d361a7c246843c8b530d045fe88f1122a24cc3eb8d088a230bdc72d905304b2194a266c1672411132e01d80370bc112fe04c809713ed0e8642f83a0890739846f343e7a0d6194432983e724b1117e2688a6b1f9d11761a281492269105e07d8a0e881f3d944eb44038a52132c82a85190b9a325a101cc232212295421d83e5040631ea200c6ef0d350ff6854905e863f0c7c70a8df2869f1d2c27b4339847e068c6c184fd057e0b061d69108847f0b0411f82c4800301d400085ec865b2ccc24742a38f1e3c442d886871c5d0a0e37185b51601099620d905b0e7508fe151910883f7315419685a918aa2b3c0d181fb058644241d6863683f731540d185a9159e13d431b41e994ca0aba0e4c02d0daa40c20bbd04915c1047e0cf81ec817f1304050852902ee072405f85e30b3a168452890fb1a32391c27e40bf82ee13040508f711c6a07a41bd83b9005640948e28d4f1c12) (ReplayFast.packedGroup 6 0x4742242c06f00890bbe24780490e0d059e4bb816705dd116e71c845b090913367a9836085df36a44a6416782ce25dc26685e1015e25941c2878710560bbc4bc4787815e25e41c282ef1a6517864bb84cd0bc2357c4b789690bc21e1c48d416782ce25da2f0c5e10f76150c52983850b1e1fcc42a91f9189e28040a986030c12170c25545e1870a25cc2f087bb1af6150c050892b1d1e294c0b380af12da25e43dd89651c5e368c499895504de1bcc78883011f1517863dd85431d1e1782266c9770f7614fc60286830fee294c1c280af099a25e23fbc9770f7614fc3b38c050d0621e416747d98b6e39ac4fa47cf97ca2efc335842e8f93012446f400f801e417a2f1c6ef20e9053e1678de881533494560801d0bc617242e681f3007a106c12681c1029e0b3c88580a88187030c040465380ba1bfc329865107ba0f6c22c817184a605c23dac3c116290f8e00683e3229d0df61be8630852b0a547e647b385260cb23d5c68500c613bc31b878b02f20c040f447a98fd220ca3d3c1871551038e18c82af1be6018c311838901c51e7618d8ff919411e6e184879a840b1b94102479b8d4a09bc780477f8dc627d2324cc0705e50b2661a8e551a6d07ce7b8877f187903161c080c483df078c0f78649003907be0d08679059207cc0f743e197d20e445d440c587c22d9204ec151013a03123cccd070c651e0e37a87e08ac7158c68a477f9b6e353a3bdd065037a06fc720803d014629421c1c3b3070642423b5cd8b1a9d192e29e82cb0c951b5636a84268ebf240429c8385168a090465d46fd810e31543c186fc8e6f2aec27f47358dba242a399c7b10ec91c362608dfe8dfb0b1c8a446fba35213ea325c0870c9639c455d46e1807600dc43846978efe1a5c50046dfa3ba1cca36bc3ad1ef51a1628084fd18aa1a1455d46d590f627d2369c3e519fd08fe04382c7034208fa365c61915751b1e7d88dea8c9b14d43bc422d8a2e3e4c68c411f845a047a30cc1bd18e108a60148b490452293a308c0891cf1102e044840b005d17f68778aba8be719cc6c945d995e225022d5cf81118d16a608288a48b47130c3d645658dc21e722b1c8210fe1154611c85168a8b14f4494447388e626ca243c6db090d120e4a18399128102ae1e485b10156270206dcb3f0b6215e43cb8e6b0b6e1f3443e80db143e379c2418893072a3a8206dc60b0b6215e41e680db084e39342aa86b110b6241c95b452da13a3e1c84f4513a13a38d2230c08125163c4c29a84610771122e350848b08b1101665a8404827304e428c43d390d60f4a03fc57909621a9403f4241a2121d2c29d8087048114461ef866f13d627e226cc5211be10cde50b8209066d121e3df806110921cdc2518e630d3110660538e7881bb19841ef8b0d0cae106431a816b090e41ac28940918412080404880dd086200ba24ac49512ed1296350900d0d35017e02f848f2471126631a837b14991256819896e88ff1604676446983f613fc1da83ad1cda1b7a220cafb228505de3db8ab90dfa1bec0bb440195f636421c5c00f005d0dde1bb901b03262aea1bbc08720360674888433f874a13da19ac3e5080509ce35c840084cf08946294241874a13f2093c001155903e607c857f0afa1fa207cc7770ee60c7435787e881b300bc84e8af2819f18c431983b5032a067c139802e8187149c3fb404d964a1b3c924403194fe1d5a000c0cf00620134581830f050e0aa44a5830b11d200045629017183e1dda026c1cb01862c0c562830f19161dda018cac5202e0c3c3bb84510f9e08740008845050e0d0494b8b2d02b603e43f488c9009a226c2a78030809b08747b940318f9e2b1480b821d061e1ddc22887e9105e1f2c4068845050e369c02680d90062049c12040c3850e1f3c562830f0eee405c22883971136087458182a909b222943e78ac5202e0874187877708a20cfc061421396062e1a0afd0c70d350006581830f186e099c4228ac5061e0f44067870f1c2e1ddc80b84510afe1fa4417815f01aa153c40e87cb0ffa05e410984d50d4a2c0c143829f05ae226c1b881cb071646444e88d8f05521d4c1bb833500c60004479836f10e637444ce426784261354562830f0eee405c2288e1716064682109c441158a033c38790170d4a385c1878777108a1f3c10989ad0716099c07c8eb902be056c770882c84cf2b1480b86a5061e1ddc2288e17108a0a1c3e587e9072e203440e882f113606340af804d04cd084e3e78ac5061e21145818287164e201c414815f04260aa2133c15b1409084e5628fe3061e1ddc80b8845050e1364034889b01b2049c94b8b2d04ce084a220cac5061e033c3878777202e114470b8b031dd215fc4d687e5071630dc19fcac5061e1ddc2bf901708a2211414384410a59033e4228b03158a0c3c14390170eee114452f82a9191608743e587e9101a20bc067815f00860cfc06c84159dd225a219fc031067e09066cd9296819f2c0c562830f0eee322c80b845114be087401388cb0fca135445280cf082a1aca067cac5061e1ddc5818c8b202e114452f821d0fd220bc42280cf02bf0c3c14382df1d7209046cd40cf958a405c5818a5f043a0c3c3bb8c8b050e114426a88a50a9e226c0af80cf061e2c0c5628469202e297c10e87771916211414384510f961ff43f4882f05521354000881d06e2)))) (q (q (ReplayFast.packedGroup 6 0x419a05bc579188902d63b78a2520c101462bc80590092029403080a100be3ba46698301169e014475b906a80c3017c02c80490ede1354057897900c202d42a182cb016e02042478ed312ca38bc05e84af12de259c72f89350d4a0e6c4f98a79040a160c2c085f1154a16ec0c28a0e817b26c43cd893c816f25ac4b68579009225bc4f98966816b018402f80490ede135405a896d135e02f205ac0af09aa123c71789650092018402f876f12f225bc4b3891b12d61cac72f8d0513e629e422f89090b0616043eb84cc80c302944b9405f814a25cc02c804900c2197c26a80a503de32c473f849902f2429c057897900be14a483580b7016a259202fc96b0092135402f82ef12d9017e25780af00b2018432f89790af2017c2d88f9b0526333a030c0af12f2012405284d5010225b40618973015e1354040896d0af2016402480a503de25e4030896524ca475a030c0610fed030e258896b0b620b9a05ac96712361f4c49a405f815e135402c8049196202940f78979096215e47cd805f0db630340e1825904a6319c055ce2f0125029602c84d5015e25e45b3808112da12c42bc80a50ef219c42948f9b090e017a052c0a5015602bc02c8b670a521354040896d0af21efc5298c4b009225e43b780b50d46050406280c312ca05fc6fe40c5805a2f2a061c2930962312c26a89791f02414c5848201144609ec03187391c561b6c4438a9100bd02ae02c87bf1896294c0558497094e030c0d584d500b22d9c040896d0f7e02ac25384970186034445b80c51f5223f44458a53189601244b28967096225bc48d893512e205cc6dc8b22818b01643df8a53189606ac06880590f7e294c5b3813311fa0312099c88b09aa02044b684b1009225944b3896f02e61ac4591891a818b01645b384d5010225b43df8a5318960312068c05916ce1354040896d0f7e294c6258903018b3ba418080511f19030e02c8b67015e1354040896d0f7e294c625804912f202d406280d1122239ac02f86e9137d02ae05280c300b22d9c3df84d5010225b45298c4b009202d435180aa818701645b380af0f7e1d8c26a808114a601244bc86db0e52030c02f80c51221030e06180390b9a181c09984652301030e01e85c91d2d029601b90c7006e00ec02c8b670f7e294c02480c30a520294835814f0b5a41540aa8516829f02bc02c8979029e2d3c667414f89aa02044b6857909620164487887f0aae2d3c16c8964814b00dc01d800d014a0fac3ad85188187030c02480590f7e294c26a8b67010202bc2658237006e25b462580b501a2050424b8e9681a302bc02c8b6700921354040896d0af225e4062890312223ba402f821f12de1abc068839b22b6223443983f91fca16dc23d8a0e828302bc02c8b6700921354040896d12f21d84062890312223ba4180896f0962034458f80db8c1625c2068c4b1132a036c4c840c592da15e425880491116137c4b7839b12cd030e26a805916ce02044b687bf14a6312c02480b50d46092c39c40b58af212c426a8fa91632240c45b888b09be25bc6ae8395073a0e6c033806d127205f44ca40ab8d36416c39e407f8b92102202cc04909aa01fc3df80590bbe14a412d896d0102199467b86ef16b60b3c06881d923ce10bc7dd911280b301fc4a68059009213547cf808112e225bc4b6860b096215e418c877712ce240c1cd905c80ff253402c804909aa02bc4bc897301860284055848f00fe25b2055c04900b2253406180a10a861dbc26a80af12f225940f280b5059a243c7698ccf010202aa061c4d512e6030c24791f712de246c352806f11c9030e024876f12da12c405ec5790929016605e8049018614a43bc80a1029e19e402c814112da15e403080c50c6625940bc8b1b129902f6061852909aa053c65f804903c619e402c80e7206e02f43278405014638220a7c049018614a43bc80a1029e012406185290ef2028402c80af12f24824062c5290ef202bc03082f3018a100a061c14112da15e4258804909aa02bc4bc81d5018625ac2d8924711262254562887f122217820eac3ef04b5071e2d88a9110ae2b8c3ec85571012035a0a0c04909aa0bba061c65f169502f632f8cf51a02075424c40498ede135405789790a7e071c467877900a602f40a0896d0102123c06189650092017c48780b51299012636d8cf50092075446a41418ede14fc05781c70ef2135405e80530e3a19dc2a4857904b6050423680af0a7e071c3bc84d500a61c743b780bd0cee15e44a689031076222c258891b00de255a236ca110ee60bcc351878684b7253448d85791302240c57e896a838f1e8c3b784d5015e14fc05e894d015e14fc0e3896503ca1a2c48d80af16be25e20f2c96511e225e20e3c0af12f213540e387a3091e25b44b9807f92d625bc2d8807e817b2bbc05e41c795ee1dbc05781e5194e1a0c29f83df01ce27ac17941c5838a071c2b0825b19c507963b784d5103a079433583df177a2c3432b82cf0e0217147c841e58ede135440e848f12da15e41f980af12f230ac4b98b7911fa2a4448288d9090609bc0f2846d139231841a28343174635f43f6871f0d56390a40ec53f015e2bbc57b80bc8fef42941048ad90d36096c0e347f3811a2b4a3c3cd0320d50bbe17780808e0f010c07b80d68bc31dcc3518bb285b3243c562877712220b5c16c92bf1bba) (ReplayFast.packedGroup 6 0x1ec4b789fd120620ec6c38d7312d6200c45b86a5031206043e384b9106a0a9405c814b08ad01fe0b383190016246c4b9896f13fa240c41d8d8711fa2a4445b86a5009225a4057897912ce02fc4b58d85099e06047d189f50f8e35cc1c7861e80f701840b3804912d214d47bb866d124a002c220801d019e01ec19a84c100fe1dec08f909d0a260edc054822c80f701843368167009225a429a8f77129a02bc4bc800b1236033c35189fb12121f5c22e88fd1522240c41d8441063224944b981cb12d6186436584cf1f4627d440c8d470c2a14d45ee83b709f60a24106806316d1018603e8167015e14d4796876f194e12cc030894c8017002c05b894c8017002c03e864b016a245c03d867d0ebe03b205ac07d0c9625bc04380b500161d7429e867f1da60a6c4b989711576182c7cc84fd0aea1bf41c48fa512ed02de05a800b0eba01f429e80b71da604ca05bc0b500161d7403e853d016e37a409940b7926a02d44b780b712ee0ba43df8972801701f429e800b0ed102de3dd80b580fa14f45a3894d11a624d43b18167026619944b9865f05d225ba03ec9690092059a029c39d072a22d466c8fef1411002e16689350596253429e8763125625dc005805d12f21efc4b982e912de02dc05a8964801724ac4bb853d059a24d4165894d0e8225cc174896f162e002c20c805280170b3449a82cb129a24ac4bb874112e60ba44b7853d12da04cc58b8979016e259403e8fa10016320c4b586e103860a8c3cc890f0d46407203ec53d213a34ec27a84ed00f906ae27d84f7010a0ed42cc419f8ede059a029cb1d00a5066649f805d1295061644f89031e1505f6389825d02430d84090836682b33f6c32187e502b23b820aac31d2369053e35581ea82831c4423887750fda0c6c3f040c5829a0d9a032c14114ca072c0a7806513920a7c45580c51ed6275a062c4510ea623b458188b5030e0c6435882a71be60abc144828b0c46040c73d87e5134a1fec0038075071e03144ca414f80ca15d44e48187029e38b4481817d160623b43ba875902a905f60c38df31d36395c0aac9d5070a275a0a7c3010632342c4eb40659392061c0e589d304de0194224813313aa1d4c47688f311ee22d45818ad50fae135c74681d302fa04140138863029e3a6c69b87450c1a0fdc26e839e829f072c0c384490ea623b458188f70fae22d426b88f315aa3a340be82e90d46384c4eb406593a609bc4e481cb030e15d40a78065107a2c0c46c8ad511da1c7c61a87531ac61a8c35284510d5227544eb87850f163ebc3d7830113b24914371834501fe283a032c14f13a609bc4e481870aea055439082c911ae0e2422688b70fa238b43108753020a0c543a2860f0c1a13744ea87e50556001c4d2806300ca15142804155830e072c2ba86a30d4a114435489d702aa235c4128e8d0f160c040becef902f905561378187039615d438f8c350d461144354815513aa1d4c4798ad51d1a358c5cd817da48a0abc77d80fb037220843f241558d461e143c58faf0f5e0c0412489d9248a0abc3718345082d053e42887d10ea605064ea813380c2059a062c533018a27240c3875311da22d45628b0301c5031609989d71c3e05042ce85a1213a14cc06283b3015a0a7c09389851a8208040cc848d15760a420a0c13313ae03141d980ad053e14cc7ba8501069e2aec6e48637204a05b408a8127028104ce2cf813282830bf44c24133818a0ecc29987ab1ee9043633983b30a6612a40528421033e006a062c6c1018a1a8c14f89d7021a018c77789850d4604346e48bcf0ea615d44768f75158a2aec3ba830115a5043629983b31f4e1402062c53b07660314068cacf010a1a12062c9d7017a14ec1d985010187021473c40bd8d463e9a052c673076614cc254909d080235d2045d0db1b8a176c6b640818a4245ba03ec9e905e501864b880bd00fa02943d180610a6a1efc3b380af12f20a7c0ba808b12da030c04085750bf1020618c8b7912ce25bc49a81870101030e03080a5053e14d40ba808b12da02f403e87a3015e25e418c896f126a259c4b590c30c1627c472b8107030e16c461486af01022de42bf87e10fda02841a28911159a22dc5e1828b1e321f12045c5350f7e1d8c0458c8d193502f603085351e5a0296057807d0ede329a03ec061014a19e403e80ce816f0f4472840a580c21934057897911e2259405a80a512e102d62d18f12814b02bc4bc80610c9a23c44b283190a6a25b405285750b3a168484e8b8b0b5a16c44b58bff211a3602052c97911e2259414f876f1f423dec4b989350dba3c0c35183cf0412043434d874f1cb502862db8d7d0fd90206305890311fa22dc41d8bb915223c641538a310b6e3d5a030c04912d1017e2d8860b14ba224442b850b25564acc7e78555079a1b5202cc1dd16b10146136879e8093016426a80610a5201244b680811eee080a024c0590092029403080a10a52017c3b780af12f212c42bc80511206241447e89091116209446c8a910fae02d44c989cb124e137c7158fdf071a019c03680b71eee27246308d7d0b6e133c7ed8a0e816f272c4c989412466004c7e18bab02b22c8c3e3879f1fb6207c3728d14816b01240528059015e25e42588579016a3ddc05b891f132e24e4352826f174630d471f86e50dc63f241ce849d1102220c3f687e3068a)) (q (ReplayFast.packedGroup 6 0x198431a80a9114641c41a98b1d07221cb405784210186006a057c13502761c8c4588b6f018e180c17e81e106a102a61d98abb033618d204cc1950cc6415a03fcabb09ee13ec1d7920680fb2aec37d4059803207b409881bd007a4ac404e400f8a6e003a00bc00b225d003e0058975002e14cc28f8935001e25c437f875911da02a42f38c7700fa198c32886cb0c3201643a6859705e21a8203ec0a90f6225dc5628017126a02644b986ff12de01f4682869b00fe2592054c017126a0f845d48be90cc6412403e9076813319a43db83e080ff05dc1048973157627f45a7894c80fb2b144b786ff00ba002c4ba86a300fa05dc1a589730f62179c4bb8c1518ee27f4650834d129a3e3c2ee80091ccd01f63518ac512ca01f403f8ea712ed01fe3d8859f1ed101f64b286ff00ba253400089770f623acc14e8ba920920954245400f801625d428f896b00ba25b4007897721d21ec46a986c10eca47dc4b7860b1579003e28f896b0a66259c1e5863b1236002c4ba801700ba430c49a896d0ea63d4447688f311d623dc04a8099158a2c0c43988c111221f5c749924714ce16b4027896f00fa253418c8b79000227ec2ba89650d4602a4007863702f2065403f81e8801f13a427983b5075a12341008209001e00ba054c6d702dd01f600589750a66259c00b89350342309c4b9807d1f1e44243ba83ad190101f60d0807d1cb218dc1c484f307f20fec90580b106021c5c3ba407d8d4639e465080891ce5013e3058b13048e3e52024c57d0309005e00b896f00921bc435c869b0f6e1e942f2915c8093005c4b7805d12da002c4ba89730a66259c02486a30d8239e44bb80f50ea223b447988eb158a236456a887311221dcc2be85370a3e246c4b580130a0e34fc5d181d10281012600b896f0a66259c0058975039614dc28f891b12d61d544798ad510e601244b8868d079618c41c48dd08093259c4b981cb00ba1bfc070869b1f8605c40bc865b0c6e0ed484640178a66002c00b81cb00921854347804f12e201f435190e880fb002c4ba875311da22d45e387331299013e02e86ff121a05c42524049802e25cc00589750c2a072c02e896d12ee1a943a888ed11e623ac56a8873112214dc299851f1236259c4b590c300262e4402489710dfe41a4486404991820f2c5338bed03b63a4c25f40178a3e14cc00b85371235005e4b3896b0e1e002c4ba805d12da1d5c47988eb0f6e21cc46088910a0e005c2d685af17d225c430583cb048e3d8200bc7b700ba430c4b592570a0a2ea40bb8be90782050c79e8a3a801704b40b3804f00fa01244b8800b0ede0ab429a87bf0ece3cbc0ba80171cfa11841588fd4802f01244b8804f0ede0ab43df8f2f0016246c03e80a90aea07cc4b58017126a25bc08389f112da430c2be857f167e117c50740a9809225c4027876f055a1efc797896700fa14d44b7878f002e24d4305800b123605d44f880a9098a2d3c4b28e2f1bfa475c72f8ad715ba1b9c4818909024622dc3eb8b93195502a60248971009e1dbc156800b00fa14d40ba87bf1e5e11844b680a90b5a16c428791528153005c49a804912e2013c4b781070ede0ab4005807d0a6a05d43df8f2f12ce1d9c1cc860b123630a46fe8965056e25ac86183cb08be142c4368f6080ff2aec701404f809e25340248132809f01f4027864d12e5013e0058017009201f4057807f12ce013c4b5897912e22fd44b68e950f91013e02480af12f2067c03e8971002e24d426080a90ce225cc36e804f169e48e472f8e2f04de3e2a027c0a90ce2012403e800b002e02bc03f84c10a4625e402787ad241102a603e800b002e2b04167807d0092002c00b807f01521dac6a78b7103e6399405a8b0502b902d684e807c81532b042608523009e30c427e407f803619dc46d853907660e0c20e82cf09820f648a84061859e238a024c061002e002c0b3804912d214d403f80a9098202fc32f8de920520b3a054c07f12ce059c0248969015e25e44b98017126a02a432f896f0d4a0ba44a680b509863c4c2c58e7d0f66412a05ac00b123625ac00b8935002609bc31d896d21862f044858a7908be244437288250ac502a6005891b12d602bc0b3804912d214d44bc8017126a09bc3b482cf015225b45e085b11222243c4898915104a225456288750fae3f0c78b83c312de38fc04b8f330d4a28aa054c00b002e059c02489690a6a1da416789351236004c3b780af04de3c4c73e838905620cb45478e5f1c5e214c1b0407f82ce01244b48535015e25e44b9800b002e006c49a83f30cd61f3c471896b059e2b0c1df896f08d62f0403dcb3312d901861c28977009224944b4401780c2002c48d8167015e01244bc89690a6a24947bb8973129a01ec4b789fd12121f5c22e807f092601840b3804912d214d47bb894d015e25e4005891b124a25cc03d896f13fa24243eb845d11fa2a444b584cf102a27d40b38061009225a449289730a6a3ddc4a6807b12de27f447e8a91015e25e44b5881502ce018402489690a6a3ddc4a683190016246c492897300f625bc4fe89031076361c6b9887b015e25e447e8a91099e25ac48487d708ba01fc1f98857112a22dc35281cb0fe21f7c00b80a9108201ac3128a5f05120e241c98bd7004a419c5f3896c8153059c030804912d214d47bb894d0632002c48d892512e6) (q (ReplayFast.packedGroup 6 0xe4c017445b883e12447cb4459a3662852225c39116510886110827520a510de15f82c303420b3220dcf7b007a094420d843688930d3c1fd44418cc61be40df82770caa1cec16d8630887b09e45a4443b875a18c221cc4c11a3d07be8358517168207ba21bc37505fd0efe1a5874c87070efc1c1803c886b0fec7418400886714ec579442f897a1f92216c579181504364dc82b707da26aa053c1711e0d017637f87b1227601745d440a5814a029c5928c00814b043405286cf0be5107628f851505e63e841c08409213908c65578ee8832318c431b867b116102a658580a8824b1d444768a9f08de3ac409285bc813b1c6c225871e80b33bac1ee80190952411413c80590462064439d92b1013a44a220cc1530726180220bc38507f5104e2608d6880971d1c0254091a01202420fdc5d103f50cb6384832c881300a46c040098a920022078c54901e103ce2a480f2880b152426944038a9210f2200c57112d90fee2b5896c87df15b44b643eba43625b21bac37512d90f8e920896c87c310d44b643d98b2625b21ebc56712d9037e06f896c81cb03944b640eb81d625b21e8c56912d90f0e2ca896c877f175c4b643b78b8e25b21d1c5c312d90e862e0896c872716444b643918b1e25b21c6c58d12d90e2e2c5896c870b10e44b643838ba625b21b8c43b12d90d4e219896c869f3dbc4b6434b899225b219fc4c312d900ce2bc803284f7131413d43358af23442197ca6f056d036629980d8848719d43a441fb83f6090a196c03b07c50c460168a4a85f71d4c15640818a060202053c53b014d032e33080ca85e31bdc66842ef8a6e3b62174c4c51d510b9e26084d885bf08741b8415d8d8a057216ec01712f10b6e1bd909a85b315bc4b6419f8ae625b2005c00b033d02be00580ae85a3002c16840ef801603ba16ac00b23d10b4e0058ece859f002c86942cd80160b52165c00b0f810b260058946858b002c16942b780162782158c00b13310ab600589b6854b002c2a342a3801626a212ac00b12bd05de005892c82c3002c34641438016275209bc00b0d1d04a60c99230809715542ac81290095043e1e6810f115d048e00589e11316273c67c8948821f091c37640178de23bc40bb80170de21edc16d897100bb01745f4814320922c2c12a8f070f020e0422c4017801625d437887b7188225ac37881610f6e0cec82391931e82005c02e896d024615d4152810f0a6625a42bc8976821f002c02e896d096e12a43db86090bfe378409b911d2092043c340907d05aa1a8c4b7875311da0a8c45a8fbd05890a9625487b70a8218242ff81532092326c83e40179882005a091c8c312ed02c60058974802f01744b6800b002e02b44b789751cbe430c4b2896712d6182c3ab8e9907962af447b82a51ea22a34091828f0fae16bc77c8800802f002c156896b12de25d472f89651236259c00b860b1d320f2c47988eb054a2af47a8812301622a3443988c102e616bc147804f17223482156c00b0e8e12dc4db89b912fe1d5c18488ed159621142a782de854b23ac4b3889116fe25aa151c8ed23ee33ac4b741618f6e1bc435c8699054601748ae84a31cc63bcc0b0803d069a2832151c6b923590a761c48ffe81231a6c04886988537447c8a74299a09231da148c4df09c201b473d428180161f0422d427d94aa1d3209cc20105ee0bec7bd91c914160e0409c427b8d3227b42188cc1005d096e1978eda84b33e043d0407f98aa01fa0bac1751a5d094e63e90528497061c74d87a7054e0404353424389fe11a41da862f2551083e1a08f5d06be20243f1820f1b6908e630683d6845b0e844fa42058e86186c5594203810e468a0f9c21d11da2c0c4758d4d0fc2451430581811a561fd2003c28b000d07be1888238831b1d4c47b87d711da2c0c01083171a9a01c40f4874705120a2c5598bb507360e3407f87c506ce205c137818c83db1d4c479887311da2c0c54f88b509ae0e6c4f391bd15662fe40348281140d07ae784836483b323ac54888f3118207620f2d23d00e2187484341e3972e3c94271844d072a1f84003828b1a9907867c083b50c6e066c15d873683bb147c81541d98dba20541e5917283ab02cc1d141c38296040c5b041b9805614dc04285010d120ee20cfc2c3057e0a540d08abb1fc101fe55d833f00fd06260c380e280fb2aec19f807c830b05c432d41758d124ac20b7c2770d46059e39c85eb0e7502461038201012200f42168437071504d635787e282672aec568807c826338f43f68b26825b182c518852e81ef0c0c1438851109e20ec42282a905ba37041218129008603dc3f7411f80420532076c71f0e36087422587e281a320c413840cf8c26001a064c58111121d54227877c818f23ac44888f311b235fc7df8c511cb9030e02e896c817f071456c8e66817326f402e89d0816f1d544758ae30a62283a05ac29921a102be4d58be3135102a6894907480c345541d9841300c214cc47340618cc22c7457d83b3082618d405488a320e213ac03083b3164a1c940428d7480c313ac57d83b30cc218d405488b10e9605e458e80b501a201846e480af05fe03248fb894d00c62aa48c840b58766104c57d86610c6a02a4451907104fa018c1a98abb0e962c7435180af016a39e412f811323ee46c4472894c816b198432940af89d613bc57d83b30826) (ReplayFast.packedGroup 6 0x12921b9c3a106d30e441b4835306e2436c017820301ca2b4a1b4ca4908910cf6360840907220ca4243835321b50c5e1d0839106960c5c1f7835301ca436c864433187362bac26784af09a248f4559803513ea1fb4353882f1ab62e046cd87451bb635ca194c3910f150c5e1d0839105f30d2c1fd42e9893a30ba105cc5308ca068c47c4203869e1182053c6ff0d3603842718e330cc6029a0ffc489229d001e144800681a7034c81a41fb867a389a0ecc181151506e618b86a68007000c1b98ce88357060425e417588621a620b5c3530802045626480eb218d03ce5fe824103b225fa023c16b1e222a644d940298162167c0148f390d4603cc79f805d14021b0450c811523ee1d4c476897112de182c27c838909fe12b444d4029816225e402380290a6e03cc2cf8175035647dc71781b90b3e37dc031808521920c046ce41ab83560cfc55d90cf0b622aac34341ab961e10cc34b90dc82eb03cc4a640479e8a02c401485370b3e03cc023850309821c3421c8085219228040ba8c4f0662089405582e90d3e41bc20184ab0742180462183ee8157383434f404792f2167c01485370156011c71781ab03730cfc85890ce835703cc2cf8dc5189e1b0417485371bee134c95881ff0d361b6c92740478d823714079804721b60ed40fd40ab92f21d4c4758a91005214dc2cf80ab1c5e333c2d68093067e383c1fd40ab8a6e167c0dc8689161e432450090db015605d42d8868715764ac46fb41758b3e14dc867902f02e902ae1a984d91f0a4ac2023c4f703560ed431490dc8053167c023853300521ef42548de10c12044468540298162011c29980f30b3e02ac6fc8063005247dc5aa89110406118c4b14203a3ee48e466785ad17ca35e46ce830312c907ee3d5894c815725e4079875511d607ec54880470a66167c055802909f634bc55d807f8b621a1a014cdc900520454194902500fd00a68648ad3005201fa0fdca91008e14cc2cf80f3067e13dc76283a51b9210041f783850b5a0edc01e923508aa3dec46340479e8a02c42cf83c3008e13046fc851f09ee07ec6e286c11f420ed408a802f044a1a7c837840283f7130427b80f303f604547fe83b905e6313a0fdc4c109ee1e2c7a7837b0825011e1e1859f008e37144bc83010d8203cc3aa88eb152223b442281fb23ee38bc91c8f110db62cd44bf41fb8eaa23dc3eb88eb11222a44476887f03f5011e1e1804712f21d5447b87d711d6224454888ed10fe02ac0fdc30121b6286421f820312e607ec4b5843f05ae12dc7a685b114c21b6c12484a70d0e21ec5f385ef0d31080e105816b15d6080a023c0f30eaa23ac4488a9111da21fc58183c30b3e1dbc8648d5512f2024c71780f509aa011c049833b12e631d455d84fb0bf6046c066896b096e3d342d88a610aae129c221889d0b11011e07a80631b922b4c902836901260cec4a6897305f20a1415482ab043625ac25b8f4d0b623c5c4f78a61094e25bc30787c70fc6011c22144639ac226321e1c0f30b3e0cfc3aa88eb15220f0c6e286c108aa25e466792390b5a1b6c1f7869b0216089419843c381e61d544758a91067e167c1e1845512f2333c2d683ef07f6372426643c38eaa23ac548833f0b3e1e24864846312f2333c2d683ef07860fea231c33f08d20394706913d07dd115619f859f21b6115451e8e691c0e100221ac23d0b790f1e04b8be68483277c1a0898684070d8410183628417248c78889308407052426e41fb8eb223ac4488283133a26ec1e385af190d05ae4ef8f11136903ce39980f302d639b42d38327016213a4717875911d62a44049897882d739b42d38327067e0d4c21a833f0b4e13fc26c846321ed03ce79f859f01e6082c1208087058605e410181fb0a7602c42928c330f164324280807d1a5e0cfc35186bb071205ac238815313a2272c4a0811b0e6a242c8b289c90db60bbc203865a8417167c10544eb88061a82105d0c9011203cc10584ff074a4542238ca890c4d082e3a584eb157503ce2cf8f3f1b8a1e2c3b284ef219202246fc8029005602c42768abb09f613fc84f85fb0bce383408d83fb169e1d644758a9101e600dc10588e10db632621f0c3e108e113be04385371cee13bc28044f3826600ba277c37f1e9d13b6006910921920224275c2c3057e064c16644e98982147c663813289c7038437f8a4689c32f6445c82c289bb052c7a94455867e13646e4840107de115489e44d9867e13ec27f85e708aa0fea269c02f18aa13ec08a878a87870f0c19f90c91b8a0424266ce0d09fd08ce3c2878904660fec62f83ee89970d4c34f44c981ca131466b8374898b0dc434c44c386a62d92235c34b08d504f62478353213210041fd813d0b9d125629590091e5641ac24a44b38a561252249c4930752339c1fd4195832a06f405a446d8a563904835846d0aa1121e90c8f85007a0d3c1db83fa88130e142048f85090d129e372877e891f1c0424744a5892e1a6224cc699035a125e1a9802e892b390442c4493867e10ec62484608923187c313860f043648fa1d4c3a9069d123e1c28698891b00bc07283ee8917291c30c88c5069e117c1fd448788be0d3c241c38508e30e8c1fd446fa0560214289446d8a56039a235c35307f511a6072840088930e4422444658aea3ad41c8446186ea0fba1f2c00d07ca41ac1c3445f871a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c37287ed03161d4c4768b0312d212bc0e781e50d4d04963f688810d4e04920c5c973078e13441c8801507e61d4447b87d711e623644768a9f116a1b9437187ed1102129c40c8e2f199e3abc7d7812588260e7409284710c3e183c0c5409d813a0c1a079c9f50fda1f8c353839d2075014e058876f12e608441e3820b00a626c44ac875511d62a447a680f313921d5447988c1115e23ac5488f3b11b223b45818a9f095e093c26789f50fe2001c4f78d4d0c2627fc3e384c7144211440f9405384160f1c1088973002a0fcc3a988ed11e623ac46c88c11522092c4aa88b50f261e5426782f5068a01a44d9847314ee28c47ca818700a62a02034c8b51606135c54f863b01e612c414189f50f9a1fc443583d504ae1d146b98d4d098e01a43f1861b0aee139212bc4b1153e22d444d8007072a1fac311854b20b1092e548801507e63d340798a911e7612bc54f824f099e00d43f687f1104622041ff8023247a12741ca8719185e185c44d8227000e2c444ad422782c606da105c2111556326410541b98ea623b458188b50fda092c7ca900303723bea108c97305ae00541f986dd0dc61b9410883c7044e26c44e484af01e61d542d888ed11d60fb443f8a910b6e3c4411cc7cd00060f4a113c75311d62a4437286e30dba089c4d98d79095e1d4426881cf11da1fb43538b0303c9089e37286e30dba0b5c1f980f30b6e129c43d896b044716dc3a88f110b6223b44758a9f10fe2244159421392764984746421192de25cc1e3820b002a0fcc0c686a314022aac07a86e50dc616dc3f684b10ea623b44798a9f11b206941ce857708e223ec272420b864e0e44225820b21921a4c072908284170c9c14983910896432436480e506d2231c64f83a3007907b61a589f88317089c61a826d0315078e1ca89f680af0f7c293851114d219bc2e68e4101ce298c0748f7b00ae095c76d82fe839f1d4447688b51606135c4758a91153e12bc37286e305ea134425387f10fda078c038806908ad06964408432831b0a4c1938b2918a605d61008252823f0a4c1938b4f042241ac1048e5a802b005405840f3872208e40f683b707463aec1d2803d0656039410388c70d420dc47bd40eda21243bc81c401592f2005471780f304261b0400a833b12e60cf408f8343068a00a44b489670ea623b44758a9f15221e4c2da87e713ea1fb440980ed04162ca2076c75311ee1f5c47988d902d225340c687e11ea603b418a81a4823f1b0436d8ce30d363aec62982eb1b8903ce10986c1002a0d0c1a0834512e600a43b7875511da23cc47588f710fe236456a8a9111221f5c0ba882b12fe25ec7d187e70fe200d440988211192073c7a683290602047c31d80f30396058208fc615130a198c49b826f1746345404e83670d6e004c08f41cf8d821b6c36e86990d3626148d98e330cb634b41118d6e82eb00a41a18341068a0cf40ba8c98834b0d9c0e781e882eb0cf4360833b0db61b7437184a719c61a640488ebb10f646cc4138c531a5a18c46e281a521b6198c21f8175136600fc5f34213802a25cc1b98e2f04260f1c3a888ed11e623ac54f88d911822a442818343068a25bc4b3839b08860e8411c879312e216f4305898886e70054717802912e600541a282130db6129c4b4896f12ce1d4c4768b03153e22d475d821106e62534218818d09ae1f8a109c343068a00a43a88213078e23ac47988d911da2a7c014843883db1c0c38083b903d910e621c8966888712c42188793247a16d43f68f530d4e1c6a21cc96f12d61cac1cd8fa3247a1fb41ffc6a713fd0f1e014896887730edc01e42138ea223ac44888ed116a1b8c3c884a70fda084c4b442b3886231fc1e38d50842725bc4b589670e560e6c453923d1b2e1a9c1dc401592e600a400a8a970d821b6c36e86990d3646cc696863102f2088c0b68c531b8a0ffc17582b3130a05843a981a111da084c6bc42b3a0722fbc15981a485d70bac81c43ff8d821b6c34d8699236634b41118c531b8a0c040b686dd0ea223ac47b8a910fae34243cb85ad06623c444d98bef12790cc636084c5074a0d3c1f183ee802b005454b43079c621c7a11cc39103da3aec1b441ed8e061c0401e80eb05b20d4c34890dc802b25cc014896903da25bc3a888eb15220cc44b388eb15223c2447b87d711e621cc47688b50a061b8c36e83650472219c432801484731c54389907304722e0200ac7db11d62a4447b87d711e621cc4768a9f116a07ac1cd87150e2609bc1ff8b811d1200540338d72860b12c43a988f70fae23b454f8431060e0c141b1857b01f62ed2219c6a7082510c62588d30882712747a9872086631b8c37287ed094e140c4b3875311ee1f5c47688b507363b442588169247a1f8c3538ee31ab507b6014897312d21d444758a9103da0f0c198896e878713444b543318ea223dc3eb88eb152223b442288b50dca1b8c253896707860cc44b241ed92de1d444758a910db6104c4b385b7023a13443b78ebb06d20e941d180f50656039401e81ed040e420c4aa44138ea223dc3eb88eb152223b454f88b50dca1b8c36d84a7082626447888ebb06d216b45724413873622743f6876f078612bc75788891e22229c0f686a70b0e25340318d5b087e166a1e1c39b0fda3b442588169247a3d4c3f18a390d4e0d843158490877335cc5c043a59402) (ReplayFast.packedGroup 6 0x2a44141857d044a089e3f084cf0b6e1fb2112c75311e62b5446c88ed116a086c13586270e42074c1fb8e0a84471bbc254866704c9084e0828621011e086c452406f91222a4425b8f111e9a298476a824916e90176058801500de01744a989a3135645644d3405d92de253402e819083931d5447988d911da2a7c47584af049e042c67e81ec80bb1d544768a9f16062b1445d81c90e8a1d0c307860d08fe0172037c06f016101c6190858300e23b22108c75111e621cc47689ef07ea0a2c108418b81ea2b1c1908c9b07420d2c56581150315084601387e1110a1f1424f838f078a0fe2095c75111e623044758a91146223b456288bb009e1d1c09581d90a5d04ae2dd8ae502562e9a037c06f12d101ae25c84bb00d507661908d9f159501ae01387e110c61f141cf81d8809f1d4447988c111d62a448008a3111da2b1445d8891160627bc1fa8a61051639bc2978509009e20040c3806a80df005c037420b8aea0fbc102c0e519360452037c06f12dd07ce1a583a10a4e12a402dc05b0c0101be037894d032207cc037875311da23cc47587d1158a230454888bb12e2182c7608a31257107ce4ec860b03931d4447682f50ea223b456288bb116a278c6b887e11a5627bc1458e7b04762a2a037c0b1002e25a44a6806f03e60724105875711da0814000852b015a1c3c0f283a1069619244b24205802a2c0c54f88b5139e266c71482f50409082e3778669111e30442364205802a25248f58e251a6e29646b28f191be6114410f8a0883e725bc0c8894d12f21d544768ac511761f440f488ea83db1d5447588911522298405b41e992d614c412792b883cb1d5402288ec839f0e841a58516839317143338d6722520f9a037c0b112d201bc4b7411187f60dc4101406f822225340c8806f123506be1b883e480df01bc3aa88ed153e2b145818ee711763f8c798834b0e9a0a145dd820513de12d46958a030fc2160427341a9874207b2088c0b112d225bc4a6819112361d544768ac51fc62c0c54f872b0221064600a897682230c64088418d86960e0c0b6418b8aea0fba0b6c41707de03ac01e4139848a352a034c9b50b62269c03490b107da2264124847b02562dd208cc953095e2552014c4b11939005609c80150052030c3d88ce514e2313c36081191e7242ac382822502d9057e06b855a819f348c067889a80bb282410282aa805302c402e8139002a1ec4061878f00521d5c47688f311823c348fb818b21f2310412d86db02be226c25684b11876268c3da89a483171d5c65788ed1136057e06d896e80bb017400a40ed8dfe03845ed869b02e23c1c8388381236603b47194139802a1ec443c41198d821e1453881190d361a641128c5c823f0a1c1818bf3170d04460378d870f1a07a206ec4b10af6402a00ac0150161024e1db815e802b0054049811102721b4435d87bd1ed629c43c2811f189e0374629416d8d3e100c1178cd482730054049813902221b440148f6b23ee29d44b789690f7225c209cc0150d761bbc34d811f8f7a2cec13386f282231ef41c8834b074208ca06ec22f20de1a7c66a840281271d5406e8979002a38bc4758a9101261ef41c88b3a81bb3dac00a408b8c0a016e71183ee80a703ac1db83ee802b02c400a805300b6022c06e8e2f12f225cc079ca9912e1037636085271b8e19841ef80dd0e0235b407380570762100c3ee408b80b6014c00a86c101e6063408f8c2504b6022c19e86c10a4e04446e28c7518a6169483581388223436c19583b1039200245f0408b8d8219ec634808a82173ac47184069956e26d202dc0b112f22aac03483511c5e014c36080152472333c36d85ad0d321a6c02d80470cc235b4651837d1e8600ec201405b8d821a6c34c839106520d4c1c282251cda00bc19881910222042c665816d028a35b402d840d08221062034c06912f1047e3608ebb0d36314c0c881a91b8901a6029833d05ae00541f9802912d225cc034896a81e7014c360818d002a19845c68d6d07620e9c86d808b1ef622c4129406989621d542d88bcd11da23ac1f6887f1522093c2688797099e08e2029c0530161015e1a583a10a29014e4bc8057002a014c01489730ea623ac5488e2f199e48e42d6896f15321d4c4758a9112e22bac4fc834b0b6e129c4b4830512c9015e4bc8053062e00544b983f300ae25bc014875311d62a4447688b5099e0a0c2db87ed11021fc441088f311822364932897112d2182c58884b101e6062c44d405792de00540298057023e0f7c4b980290ea623ac5488317099e0a0c2db87ed110227d440482d711e62b5446c88ed10fe2a7c28183f3035e1b6c3c9894d00d225a20d7c65b035e05c434d90ad0d421a8c07a84230826084c258839d0aee0ad20d2c14d1ff104961b28ff706c503ce3f680f3004a0692029c9790162014c092924e8317089c01182e8824b25bc0298015031643cc3a888eb152200a46d7875111da23ac1f984d10c5a16c42dc81e5094e20642dc86e50fda1e443a888f70fae23cc46c88ed153e22d475786a7039e04920f2c4af130e274c0b986e90c1627d444d887b051e39bc3e383950fd63c8427c418b80a600a40c589b5133e1d4c549897f06821b9437183c3094e0c14768418b9556134431d801507e600a40c585b11e223334735824112fa1b8c253887b0445062e01484d112e6)) (q (ReplayFast.packedGroup 6 0x544c540c58d6204d2047c1210189019619f838b07f500865628b7913f61144000887f160623ac47b87d1152222443eb8dc31e3613447e589f50fda21ec44e88a1101e1acc0108ff9043a16140a68c0917cd00fe01f896e80bb226c536810f000d013e1ec86bd02d500fe01f805d09aa013c061894d00ca03443a988ed116a2b145818191158e023c45d80f913f6208c35787e5030e06c44da851f01c606ac0c041878632061c54080e3054e14cc003838f132d06064b986a50541034600b804e80cb00544eb801700c9013e00a803f00ba135402781cb032203446158065011e04944ef408f8c161d4c4768ac5117622d435288ef05422b9c3ba808f0302041421785a881a3064402780d1031625e20d8c75311e62304476860b096e0fd444d8007079a2a3412381b683171c3c0e581258ea623ac54888f3118240044768ec10c1622d456280b311ee1f5c0c48f09068a3fb43d481248313182c5189001025a00d418e883303622b2a068c191007e2764556803f12b6017426a8ac5000222ec4fd8b79130a1a8c357857501a20cfc452805301ea431c24c40d1807e256c387805d025626cc28f8ac5117627ec3578ac70f96203407c88d10fca1f8c58183191eb2000443f88b50ea6038c47588f70fa2060454887d71b8612f456f83431136283c14580070b6a0342095c75501af08ec47540d18ea62c044758b071522035c3ec84250ab502ce358877504361882035c75311d62a4447988c111da01ac18982ec80d72b1454a860b14623b042978cfb1e39013e4a680b3007e017426a875311da23ac45a8ac51606224445d804f13b2252c30581871d862b9c18c8b7901c60a9c119851f0a661d1c45289bb133a299c108404f8166253401f875311da2b1445d88eb152223cc4608b0300ba13540278065073240047608945030e2de40b7824880cb45644e9404f807e1d4c4768ac5117623dc3eb88eb152223cc460800100ba0194027806b126e062c18c8adf025901ae28f8188809f3b043058a3120021c3c56288bb09aa03440c381890a6e3254096804f08ba248a027c60b025601ac02740d1958a22ec49e84d116f214bc3f680d102a906265818ac5116a0622032c94300ca2de20b7c75311d62a4405087e1025f0c7417641158e8e0a3c5308e6f0f9a27d4644887d0f8e10a41bc40b3802a00fc4eb860b13ca47ac4a4896100ba1d4c19788ed11e623ac47b88b516062b544608a910fae2a048008a31016627742078b1515322c44580836b025e3d5c0dc40b3802a275c4a491eb1502113c3058a3120021a8c4b084d50e1e05bc4c580b309a216dc4dc90cf07160e8408a83ee81671f3446586b5062a09a47fc8f2500ea02cc0e9416f82de0c2c694403f92de253411c803e84970a1c53e422788ce0a6201fc03f03e3005c4b9416f861a34e201fc015129a00fc0b789e522b227420b7c16f00ba07c41c58191067e25343a988ed158a00041134239a2b20642113c983041f014c09186a313f5047e00a898b23da047a0f8c03f129a1d4c14188ed11d62b145488191158e385c02c822682df00fc0c8915912990166355857d179d00fe11c8059002a27744a6831900ba00fc19f838b0ea623b456280010eea261c35180530247123c9094059824600fc02c819082bf38bc074c7550fa2370a02cc66900ba0cfc1c5816f00a644a402c824b02be326c02dca4708d1016602e833f0716014c894866900b214cc254805b074600f40df827701d22d8c16281f1080e44f20b7c66900ba25343e1820f0dde38bc8fb82570b5a0edc1d185f102de00f212bc38b067e0fec7068dee841f19a402c8533095238bc02d85ad076e0e8c2f8803d0d46443202dc38b067e016a012c015131647b4143830315562ff46668aeb01ee075c56f8363047a1bd44188271004200947728da1041d048e00a803f129a017409189cf1396407c00a89cf0d460e2c12581271305048e00a803f129a017426a812313ba25143a981870632395c4768acb0d621abc5818248824700fc4a68123203e01741c584d50d461ac4357824b0f8647dc56581d91149048e00a805d07160cfc4a6894923d61d4c09188ed04ae0cbc80284710e8a0c041c487a70496018c64d850101ca099608d85e907dd095e00a894d024601741c586a304971bbc24784c51e5640241dc8202849308cc452403f92de00fc11cc2dd13bd00fe3aa81910472253447688eb12e6017401f84c102bf147c33480e70dde2d6c4478c11223e39040518516807f000443f8ac50c76017401f806f92ce01bc4b5403f8cd222ec5638a91095214cc82289fb0c761abc3f487cb11a220340bf87931cd6333c4b58687160e1bac25b803f08ee057a122c9b50477224454884b70b623d345718a611cd62dd211cc23912dd01d6010818304d2345c1578367051605343fc8074847300544a6805d047227944a58e57002a27944a5875311da2b1445d88b51d862b1c3f28b03030e0c640718f59054e188c003838f0a66267211cc94d0472407c0c84239929a064435786b10ea623b447587d1158a2c0c43f800115222b1c3f187e1100e0c646e185b7068627d42da8b0108ee24d40c38bad054e1c1c3a3855a8467040c08282ae80b314cc254833f0cd2006402c8421075e492a117c775020a14348b68c34844b23bc352875311da2b143ba810511d6) (q (ReplayFast.packedGroup 6 0x1d40b740719ec2004c0d981d10c8d016e4d282cb1365013654f84851dcd0096058809f004a047400c804d00b606e40d58239050e1d4c47688eb160621146918a91170e092c13383471afa056c06a89f680b7013400c810d0c2a1c3c02d404d81a2057c4a7402580320434012821104aa25e40a18965050e0004187884f121e04d40388341199a16dc5fe82a31e222cf4566913506c23b8c156806302f203ec13086f50fc21ae428982350afa07d47224025803200940c581b9035603443a988ed11d62c0c4228a91068e35f408f85b71a8900ee59f83cd045900966428019004a013401d808592c6256c4a8808512a900ee01d8093015306ac0c08085030d024e093898512fe25ec042c7d51fd5013600c810d0c2a1c3c02689630372253c02dc3410ea6302c47688f71fda15f456287d70d8e3a9a026c03b003201340d580d104720a1c3a988ed11d62114548825701a635f41a38ccd0aa6035406787f0809b0064387805b024e013202dc7c3003238d403191f71c5e0aa476488371522210c667854d165a2592026c97d0eae0bac4764025821a185438780a5004a01344b181b9129e1f0c042404d804a04340528019007604640c08239216100ee17a818a804b043405284a90032149c01d89630372253c4a987c30af20d046fe802515b900ee0868527014a00ec02682d3031501360868965024e016a01dc10d014a006401d818b131a10b44d6403b821a149c00c803b009a016e33984a904720c0c57c81d706c609840a386010d72431c0b3404d8032043401d8001121e32a42938673095218040a98b2503de1754366802e8077043405280d112fa1f0c1184019803202c2012c5ad03ed006608680930cba00940548019076e03ac01d80cb00a6067c1c580f680770434254803b0726117c59282230cba09e4609403b80a60d3c35c81950445006600c80a90cba44a402680cb00b60e2c1c9845f01d22c9401d81b70079032e32e834f067e2db4065405b809a0074894865d00b600f416282ed037e2eba02dc65d09460e8c07783ef17d60394114802e809b44a432e84a900b6044c026405b85e206a2026c2ed00c2013401e86b90881013685e83a307c206f41014019815219740268019006e0edc075805b0196014c0cf80f787261162065c3a91685016e0a883b70cba12a42a080cb083218047bd8b2508be03dc6094019809a1974894801901d200ec01e81a900b60e4c22f8b25036f09d439c85f70e7506a6128834e80b744a432e803d015203bc02d865d164a09340b3403b8152197401d8b42822708a422f40f784560882077c3ef07f6039422c40e9a25202a432e83a901d200f40df84410e7e2c94719839308d103a632e84a3074603a421e845e81d3197424983ef01ca2c9200cc04d05da1504254865d1dd600641ee8421007a06fc22082770c5e03ba054c65d06962d4c0748ab50152014c1c986ef0d721262054c65d0152106a074c65d01d22d4c1a583a1035238dc01e80eb00a6067c1c9845f23662c9431c40e986960e2c28f87ad09ed0096012809f85aa062a012c025129902161a089550372254c2988755194223dc7f682b0804b024c31d870f013e03a40c080d1047200945558ccd17fa134457580f703ae098c865404d97d60cfc1c58537009a13ec69e8447010a1a7204fc093021a19741a5809f02be06dc0688303050e2e246ce81b100c60e2c28f84fa813f0d2c2959037013e073a049c0b104ca024c08682f3135a062c4b18319041626ec064875517c6328447b85750b061f5c35186150e1e10242438ea31bd60d4c1b8803d041a3ec41db802f0676044c101420b955a0d2c1d0818b12c62b141058b7885e72534086826503221ae475182f30ea90bfe387899f00421d52179c6b9081200f41db820511da1f445628dc316f20cec2ba8be1069e05b2010c02111d90996132897885ab0bd44b142658126099412a814305462594038c2110002243c427830f050e01c45af834117fa2b7c1b18aeb0dd2373208cc7c301d2254c4ad894f12aa04641a087551fda328447588f715221f5c1a38fb103d90996049810d0c2a1c3c0c887c304ca254c4a783410eaa3fb460588f719421604158c7d70d8d09960c880e98eaa23b4000896481270434074897905e6084416a810d014a0ac40a1825507160cfc4b28135050e0d040008b3d109e21bc48780631dae2b7c5fe84fb047a3b4429b83cb04ca024a074c10d01d2062c4b1875311da0004179898c81d3043407482f387160cfc02986b9218e131417942c9809a05dc22342658cea0e2c19f86b91bb205dc21d83b5048648141f1826509f503a6717894d01d206420bbc6751891024e35c82c9014a0ac41c5833f02ee37441c484ff0c6e3724458809307dd0bd6093898c85db09cc4588d4285d715e42588b7b00890ba60d8800112f90b2e54f8579170a0112086c03f0161005600a810c856f00542ae4281802a0a02057c015015d0ace00a8c148557005419b409b802a026a150c01520c10a2e00a91e484e3005472f426d802a0f22133c0150ffd095e00a88dc849300546534215802a085211cc01523d908ce00a82ca8423005415b41b9802a25820dbc015125d06c600a89aa835700544eb418b802a27920c3c0151335060600a89b8826b0054199410f802a1b6207cc015139d038e00a894881a3) (ReplayFast.packedGroup 6 0xfc000875311da2b144fd86a30072030c00c80078dfe03847958006807325e45568039002a00ec5628e170eaa23ac3e881e912d100e601c8001002a0c6401f875311da2b144fd86a312f2030c00c86ff1e564024516829a8073029c04c831900021d4c565809d11da15d41a58038802b01040008015007e01843a988ed158a02844fd404192f2029c04c831900021d4c565809d11da15d419f8039958a083a00ac03f0072010400a8978807347dc18c80a8802b029c01c8015013a25ca01cc03f00720002053c78f02bd028635180a6813b0c643a98acb11da23ac47b857f158a2a443eb8e1715be01d6267803680770c6400a89a7136a1d540648be3194223b447588f70fa2160c5818a91049e1f5c6e18adf25720d0c0504007853240240ff9192800302c40c8809d129a0c640008075018500060c88971013202744a68319007e1854061875100b22b2c47688f311ee15fc5628b0311b223043eb8e1713f61f8c3f280a5102200040038d23054e00ec1378d8d06ce04846c3814c80770e5c0ac40078e8a001c74886408003000401f8041013900064b8803b23ee253418c800101532b2c94a857500c638d201dc03b1299010626085cb0839000604e894d063200fc061875100b22b2c47688f311ee15fc5628b03000223fc46087d71c2e25fc05287e5096e22bc0039295054e033c031817900820dbc7a8897a813b02c44bc8099032225344b883190dba1d440288a99013a2c0456588ed11e60d0c2c08583158a2c0c46c88c10fca1f8c6e989fb103636543208c2f05be37ca04ec3190ea2014456588ed11e623ac47b8ac511822a443eb809d0d5627ea052c83f02fa03fc3f140a18f3a08743f68fd11f69027618c8adf099e1b740b7809d114a09bc0aa409d82de22940ec87450512190c5188f94813300544b94093806238fc04e40859576111a037c38d0d860d4c204848680bb231c00e405b86960e8422f846b091900ee00a8127130d00c63aa88f5100a23cc56a88ed158a016c009803101fa070c3bb403191d62a4440a8013006200ec3f188eb152223cc56a84a713ea1e5471d813880771d5447a88050b7600ea02dc6ad04d61dd410d8ce080631aac24d8bcf089a00c2026c475006500ee6d58ae480730d2c3a68f7b06e21b4a01bc28300b2283a012c6ad0e36085c3ba40218402117a00ec053090600f200ac017002900665628ee9004900564bc80b10042007400a863b00321c3c0c88037015a1c3c06a403781621d5406b8029055a06044aa8923133e15e45bd403584723c440c0402585d2254a010c10d002a018400e863b00321c3c16e80b10eaa01bc475401d8162043400a8019003a2534387875511da06440268968803b19745a980610982147c0738021006e17342598517003a0b14051809905d9008632e8b53007a38dc17640158162006408686150e1e009400a8039010a00d43aa8be311da15e402d8021135900e6054818a806b1854387803913b226ec4ce8319096e0f2c3ab8acb194223b447988eb0afa15fc5628b03118222445338b7f0b6600ec3f889f5006a1f8c468831f00b900ee123831f1bd500e63878039025626ca01cc4d50c2a1c3c010c3190eaa2f8c65088ed11e623ac47b80390afa15fc581887315221f5c6be8fcb0142217444087e10042127c10e8ff901de264201cc8ed11d623dc5628a910fae2b1c5bc89fb0b6e3f2c050857d101e06943f04015804a0064086861507e60294014801512c606e44ad895312aa15e42d88531216222241f68343068a00ea00ac0a5002a062c7e389ac802b02940148039035606040d885b121622cfc00a8b0106860d141e6863d0fe2001c8604039814a032c7e380a50c2a0bfa012c979003202bc01280390372256c4a889530af21d540b48acb11d60c6c54880f68073009400c8093032100964a6851f021a140c00c86150e1e00940c8875311da2b145818ac706322de44fd85750afa34bc6f5893500c6060c1574025804a147c05785cd0072064408686750a060c645f18ca10aea1a8c7d08d2f02ee28fc8e2851a815f06444a6810d014a0064049c31900eb08c44b4402592f2009400c809300ea06e44ad89510ea623b44758ac515223f2c05789531dd205a418d816e815f03a4086407592e2034c04980250032043403a8759030e038c47688f311d623dc54f8ad515221f5c7e585b70142203c07481b102d203743f0831504d2060c1b38ce1029901d6387875311da23cc4758ac5160621cc5488ac71afa03a4175893b00ea263c05783191f9616dc7b0857d1b0e27d41e28c3881d3147c26086b9218e03a48048513205609ec90240f79f9605ba074d0c70359034e4b880930032064408686150e1e034c074875511da23cc47588f7158a2c0c4398a910fae35f40268921131e02bc22e831913f63f2c2be87ed02de2174440879d043a127c077c1d5055d03a6086851f0632130433a8503159632842ba86a31f4234bc27b8c49240a0ed412140d3821a1c3c05680d301ab07944b440d389820b242ce85a10485027e0b789f5089e111440482b48127043400c809f03220434052809312d1032e7e389a4813f149c33984a90d722cbc863910d0d321cec01e848903be107a049c75311da2b147d486a3165e431c811407592760c643a98acb11da23ac47b857d16062a443eb8fcb0b6e)))) (q (q (ReplayFast.packedGroup 6 0x4032800d003e1a8c5ed875311ee1f5c71780e281971d4c47b87d711d62a447278937099e09bc71f80378b6e00da064c0010eea42741808295157613fc160800a8173442406540a3895e07b202bc001069642dc2958056810300041a583a1077e02041fd408b8d46020e076800080d702544c6898712f624dc48e803112fd005607086ff0d3600540b88e331e0d0196006801f0cba02e41398d6f0bc5003600680c8807f0004260851f0a4a38d414084f6801b007c00b870f001a18ec717875311d623dc54887d712f248e457585b716ea08f41388360802b00042608cc70d3619640b89132801b1d4c4768ac51592003406180950ea623b45628cd30aea23ac548801f00ca01ac045803f131a261c4be897f130646142868014807f1d4c4768ac5007e277c68289d0807f1d4c4768ac51d4e0c2401f89cb23e2176201fc6a5134e090401f406b800204dc1a5827c80cb003406180950ea623b45628cd30aea23ac54888b5003e072c041808b00d601944bc406ba08201aa045c001091e030c119833f01a212ac8dd8979199e16b404540838aea030c119834b07420fbc1fd8f490c0a17fc2958e2280d700643b98775020a261c4bd897d13062e7c1cd849080cb2a444b584d112e620540988968801b00040618095003e1c3c051875311da2b1403280d701ce1a8c64d877507260c04006874b00d625e416682a501ba3ecc2d6873080d700043a5839302a6020c08d82c307a22c24522400d8002030c04a870f01461d4c4768065003e2b1406b80e70d46326c3ba83511c5e0c041c986bf108a00344bc82cd01ba33142d6806a801b000464d839309062df40a980830236033406f800d06e2069c522838707f60b0c0fa83c10b5a0a1417282d081bf326c06f803d0dde0fa41f181c104be1cbc32a40e781ae007c05180950dde1a6434d8e330309035e000801f012a0194377834b01ae2df40d7915081af035c00040658ea623ac54880c324a60192051c01f0dde030c04a866905ba0d44051875511d62a4466785ad0915028e33486ef069619445138e371822447c1c180a307d6145c0a285f507dd037604a875711d6259454888f310e6007c31d8797160239ac4b3893512360d246dd8b7481af13148a84095803e035c04a80010186198437f815d194641c43288d6f07ba0f6c2754095812a38bc06e875511ee1f5c071c27125390376000801f01ae211c5ed40d7812a0322069c24513bd033e4d680cf12f9034619f802d07b204f2034c06913bd033e72789a6812b211c04a40cb9ce6328204ac01f012a088a05cca9d000102564238094814b15e41de40958952007c3338c1304f21bbc53d869a80733a9c4c6401f803e064201ac0191dd215e43b9821f09623f945da87cb004e1ff443e833500e5007e00f803501861d444768ac512ca296c4b4401f817200d406180cb019e1d4c47688f311d623dc56288c111221f5c00f897300b200e44b889651c32259c6058ea7061202940fd891b12d62ce464988af14ce184c25f40398002147c3b6401f800202e4067875311d622440658035018608fc0b0801f12ce00e44b584b712e22fb404a82ef204100e600080cb047e02e401c40cf8002032c1d98533019e3dd428086110bf9033e00083592139032e05c80c98ea623b4562896f12e61a9428e40c79816261a05ec1e5134d02e600b803481530f2c53380a8815f455c00040a98a0e01c2053c1e5124100d60c8897912e238bc01a89650c2a029a050cb31000100e600084c10a3e404c81080990072058204ec0c70215026600083b5005a1b0c04c85fd01b102660008adb0c6e06840b0408186e24422035c08d07dd00e600083b3010200e417340258dba009201cc0bd081500d601c806b035603440c580f90302182c3a988ed11e623ac45a8a911122333401a85ad00ca06c4145809921810196000833f071601941b883531172427a035c97900d627248f88a990eaa47c44c188ed11ee028456287d7013a4742053ca990ea6302c47688f701422b143eb809d9d4e3ec4729406b80d6261466f83090eaa3a6465088eb11ee02840628a910fae3d741b0406b8ea623ac548860b11e6230480088ed116a2b1405988f70fae2594035809d09a204b4050c3411fd90276184834115be3b4204cc1730c162304959828f14c21c2c1a381e302290186000853300f900e64b7897903222594717803912d200fe1848753181623b447588f71fda16045628a910fae2a546668bfd15be1e0c1b04039832225e401c875311d62a4404c8061007e25c204cc00124721b6c66785ad0982147c809838b09ee01942358e0d06e214b403e8c6f0556065c167406191da22d44758a9111e623044c2893713063b048008db902dd00e601c8190808300040ce8193213a13ca01fc06b12dd00e6260851f007200fc00c81cb0ea623b447588b5158a211402089d913a2182c059830915ae15d42bf857d09ee0e24311923f051a05cc0ad854f05c5010647b87d711d62a444768ac51fd100e60e58038807f072c01c80010982147c1c584f7071246ec1d0875311da23ac47b88b515221f5c01f89d9017240ec352806513be07cc706403f8a060c246668adf17fa0d041b0847d086900ee18e8aca80730adc4c2898d13061c3c0924019853e000600080b0802b3f9426781ec800325340c880150632) (q (ReplayFast.packedGroup 6 0x340708bcf0aea1d4c28088ed07122b143ba8301028e05e4238896e811f32843a888ed153e3ab44758891152212bc53084cf063602da029c03d0086014c3aa88ed10fe02ec014809f011e1aac3568acb00e6014c4b440bb80a61d5406180af0d5a25e402bc03d11da2a7c4758a91158a0084316896912d63bf42dd84af00ad02be0108972813f008405680bc80a7010c03c80af0019010e03c86a3001a0384021813d00a501e6010880a80af133c05b403d801a042403c8057007a027c0ad4079801a042403c81c5023204348354079807a003408480e11dee051201ec0ad001a008408486a3007a027c05e86ab00f21d4c476887f011e2b2c10f8969096201ca01bc75311d62a4401b40758b6e01d2047c021015a15e42be857f0ee2269c49d87530d5a09bc47b87cb0fae204c0474079801a0424351809f01c2010c029c0bf027e04e40aa8106807b14ac07080c3074208cc01e838d08be03c409c80cd0dbe03f482980bb03fa146c31b837b00f100f61a583a10a56038404283ef00a6180c2ff80e508a612040788139005e00f406080cd03f2046c11a410982a60454084815b87e22f3a0a9c109022a00842508579096202b405e86ab0d5a1d4c56588ed10fe01ca08ac00d02262f3c01080c304660d2c1d0800d0a5603842ba808500a6180c2ff815308a61204078802f007a07e417b91670222032e06580b48227030c07086a300b6080406f8252821300340708087026e1c34289859d022a03f45848113021204ec12d869a82b3130408c41018d46048a03dc0e100f501ce0568bb50202009c3f2887d0ff60cd403941558c6e46cc1d58f8500f1008600b8020800313840004151886e0002094c1290001051e7428000828b28dc000414383c20002099c133000104fe1aa800080fb01f4000400b8016000209ec23f000104e650d8000826f0ddc00041358bba0002098c339000104b6810800080f301e40004077a026000200cc01900ed04ae8418000824f2f6c000412184b2000208fc019247d046e5d0800082332d3c0004115960a0002089c3110001043656c800082174a4c00041099ef20002083d019000103fe8dd800081fb288c00040fb859e000207ccc4d000103de857800081e33e0400040ef9f060002076cae9000102260448000810f021c00040e9857a0002073c019031d038e15f800081c30a4c0004073803201ca06fc32300010376192800081af0aec00040d585720002066c1a30001032e0cb80008193066c00040bf83420002048c1930001010e16380008043064400680210e1e02b4067804301aa000432e8a9d0526021c5f58f810015010e00080cf001a0a4c01080910c2a1c3c02180af80020a4c05f409f800214ac0438db1098211bc1da8a3481030204000409180020b1c057404980021ae4751815d2169010e4b480190ea623b443f8ac5153e1f44056800d05ae12c42bc8fa91dd2087c7f28deb0092113c22284e51d7e010c5a8407f8ea623b45628fe511d62a442db8fa91dd2087c2588579153e21fc00682d7068625c46be809e804306444bc800100fe1d4c4758a9111e62304476870f015a003401083f115962f3c18086a3043e0324377809115d20cec8428f11092a07944cf40c9815a03240f289a2819302b40f2808b934a16dc0654021800200340458021159501fe000807f001a021c29b80c900020a4c84e8323160a05d2064d1bb0a022aec706837f1e9e3e12063c00107160cfc8dd407f81921c3c05680cf00fe031c06b83f1019a2f3a06bc75301a223b447988eb179e2304548896f1596087c2db831d025a25c203fc001019e1504043897900020034149875311d62a4403f909d0b421674191820105ee414c5ae82fd210a136c078840280ff0034030807f1a5d03462bc857d1276268c4d289f1020e05ba067c001001a02061028081071a117c7c0820121050086180820500420202045c08b00190206000829301010336351822281170004149857501030814040808a8043008484140cb863a04b2064c191014a1c3c05681e500020034149837712d1031e0f289ac814b003404ac00105264a4c102808108be022e1a78401003a0d4c2d5408587420be200ac00d002a0206000820501090056000875111d62a44006820505260d3c0409083118e2ba419d8aed06ae1e540cf813f0db60dc434a8015093102161048ad31f021af42654081800200341808f8115961af42ba816a80d726b44d18125134901962f68000806b13040ee401f8542267200ac3fd000100360c8800d003e00d406180150eaa23b4562808b014900565578014807302140004015800200e401a801f001a025405c80151cf21b1404480c88073000400f8035001a02543518bdb002900d603580650eaa23b45628039019e3ba49378001003e003403580650eaa23b45628039019e15e43b986a317b6031c3558ee9043e21fc065803480730254006806b00ca1d544758a9111da2b1411980cd0ee61dd401c8575060200040409239199e1b6c2d680d10d320b641fd8e7902120a541a740d180020d4c7a491b30c0a17fc1ac82e105490296052877280d7000400680cd0ea62f3c4768575158a1dd4180806b010b021c14a808480d702540668065003e003405c875311da2b145e78575007e3a9c03540b98002198c55081a120420eb404480b8819b) (ReplayFast.packedGroup 6 0x109c011857d038d007e0078005001a130428f8077038a009c2ba803f00c2032c06c401b800e003c04d8005003609b43a888ed11e622d454f8ac511b221cc00f8215095e3bf4014894b13a2276463989df1b723c7c04e8c348053001c04d80050ea223b454f8ac51dfa00a44e989431fa600c40e440298ea223b454f8ac51dfa23ac5488fcb00521434051401f801e1d4447688b5158a135400f89d113b231cc305877504262f3a00fc00f000a006c003809b04da1d444768ac511d62a4447988d9003e274c4a189c90d4a20540188b8e803f003c00280070136006c136875111d62a4400684d1067e23b4562838b003a081c11b8f1b0fda00a4760850d003e00ec3f040298ea223ac5488f1b11ee1f5c47988d91282272c630826f00a2024a00fc33f09aa23dc3eb88f5100a23ac54888f3118223b45628007013600340708ec10a1a0e64452818901ea052c7f6810306762d8417b801f01be036200dc00d01c20d2c02d83a10226037c1008bcf0aea094c0c6808514260442007c005000e003c00d80cf005201043a8801111da23ac49089a3134a24ec4cf8ec10056017a020c007000a26b44a589d113b224c44dd857911122e943a9860b073a0e54036806711da23cc4758f33116a2b5446088910c423cd47918a67018a27d200dc00f000a1d4c47688f311d62304548801b00562f3c565821f002226b404589a2805703447eb401b801a081402d80df040204aa007c70f001a001c002801b0ea623b447988eb158a2b5443988c115222244007800100720b3401385750afa010401586bd024101060198fcb02de14344d88feb132500f610c821d19c100ce003894b126226ec054899c805714cc254807d2012431c393845a8003038419f804f040a03c40958b090001003e006800501c2130428f80771936071401385751c6a13dc00780b504123a8c06b9052804f001400680e1179e2b2c351830118fa414c58480fa801f04cc03e802f040202aa002c0050186003c008c4b10af2003416b875115962fe4476831d06362a7c562887f1dce1dcc22780270f9621f44068ebf06da0132007c00f12d10016124800f0056072c006870f00d60254003875111da23cc460887f158a2a7c475800d05ae00a42bc8ee71dd200e40538fe50636137c3b98067089e05946f580270f9600147498e9d10fa20340198479002100ae0078007001a0b5c015809b042a1d4c47688eb153e2b1443f8a91007a15e42588ee71dd21dcc70285bf00ce0c6c639844f004e1f2c03f816510fa20345758005084e3afa01ec75311da2b1400680e1069600f43b98575031a081c1d08129022100f6089800c8057140c00781cb0e1e02943a988ed11e62a7c562887f118201ac2bc84b11dd21dcc10f80451dce38147f28067089e37ac14887e517f63a7430b839502c621a40bd864512e10046213804a801f00f406180210022072c00380170eaa23cc4758bcf11b222442be857f001e249c4e589c91362141c7e9856514ce283a007c75511da22d456280db01862f3c2bf857d0c4202cc08f81571576003c015403d849200840e5870f014a1d4c01e88ea80572f3c3a9857511da0a7427b40118abe07c4008402182b20032008c1cb002200840e5875311d600ac01ec03912f204944b74039936608ec4ec402b801a130408580e1007a00ac0208acb060200e2020c02b09821a8c2ba851f01b204cc92884f6807b00bc04485128073147c289804101d2003407080d5000100860e580a50023274c4e5812518e5001e0c88043000e056c0038043007a008400680e1010e04dc29b8753179e23b44798575158a2b5407f85010eea2aec1c48301028e00e40bc8b0908e204ac17b89cb246625048b2813b03a6002400882ee80a7089449d400780a6003435180af011e01e43a988ed158a21fc04f80830086003401e80530d4a001c25b86ad0d5626b41f880731dd1027e043800b005a033407e400b81c2002c84e8142800f1a8c4d880071375023e05786ad0086023c04f85b10eaa2c0447689690dca2b147f28036811f02bc3528043007a0034043875311d62a444b7896b0b623d3434386db15763aac888405781c21bfc80483ce8087030c4bc804300ae2f3c063875511da2b143ba80af11e623640478b9f020a23dc3eb88eb15220c6c3f18935174609bc37180bb094d023e082893b029e0c6c4524057815e015c06380430eaa23b447b87d7158a003402980ad0d461aac3568969011e06647f2826f00de048c3e580f1023a03ac40980ed029a306a047c0c70eaa02bc4b486ad11da2a7c4758a91158a027c77e808e80af030c05780b700ae25e205bc03d018e00843aa88ed11d62a4456280c3094231cc35286ad13623f94047c4cf0145015e05b80570086023c01e89b105f624f4477826f11da23cc47588f70b02160c56288d915221f5c2868ba3186a133c371814101774adc0f540b780ae010c063893b13461d545e788ed11e62b1446c822e80af010c06380c3007a008405689df134e25144da8751179e14c465088ed11d623dc2c1831b158a2a4412787d701461f2c95b84d104c63f72021c0c3008602bc02b8979011e027e01e896a80af031c4b44053813e25a402b80531f89015e0618979013e1d540578fd300ad027e029800d010e14dc04f8bcf0aea00e428083b501e1027e29b808700a6))) (q (ReplayFast.packedGroup 5 0x26944d68921133e3f2c78d800f0101002600180010d720284387875311ea20144758891152223cc460887315aa23b443f8ac50c2a00346008081025e00e40198d7d0b6e3f2c3f387fd0012003c49e8991002601c400c80150f2a0d6c6508777007a394a00ac753002a23ac5488fcb11ee1f5c4798ad511da2b1431f87911a963f041af816f0afa1dda00ac8eb152223cc56a87930f2e18fc1ae8d4a801f003416b8ab721623c5c25b85b10db6025c6e58ce88013001c4918feb123d000e4b480010d720284003800d059a071408684c10a3e01dc0988065019a00d2000c1910006000400780c2800700340008003002a030c07080570dfe0f3c1598ce3026a0d340044015802e0002008c0e100b9000600d8001002a007400889ad1346014c4d3401d8036001c00180150ea223b45628001001a0384166802119421dcc180801d069e1fcc071401d8aea0034070801d001a001c1f7816d07f60234795835301ee043a010c01b000e0b34001800d01c21a8c0808f2b091e03ac0108acb0602414c64f8ad304020d3c08880e3033e045c24b40218d4615d40118487069e0d4c0788ad28037000400a875111d62a4400d802112e60044650812f063601d44d6401b801a000c00d875111da2b14070834f004e32843b983010aea044400ecc9f2256007410388c707ae1a82013c00d0006006c1a780e10d460404795802315960c048298c9f0402117c08840238aea007200dc0e1012206f48684015800a0034070902d000200543aa88ed11d62f3c5628a910afe1dd44b9831b00ea25e200ac001000618ec3a888eb0abe034a002c07b001900060008005001f00444b44005802a0b72000c001001a0384001902d0e1e18ec16e875311d608ec4b54001801a02940004003801e000c0618005000e006c3a988ed11e623d445a8ac511b223044028021179e1dd42be857f0af2269c49089a3134a24ec18d83bb207630d40ed87e30fca2e3c1fb89f50ff6052400c40218022128200dc00f001a000c061800509aa1d4447688f3116a2b1456a801b179e1dd42be857f0602007c0bc896f000e0c6c3f2886114ae318c1f9827e803f038407d401b800a001c3a888f70fae23ac44888f311822b5400780030186008400d8927128227244e589b124663f4c02c850714ce38fc50787e5036a06cc40d80e71d19006e278800f802e000e007801b0006004410a40038036001c007809b000a1d4c47688f311d623dc45a887f11b222443eb801f04da141c001894b13a2276463989df04de36e45d1805904ba38fc3f140039122141c25b8a91001a0b5c0238f170b6232245718343012e1f640018ce910f6) (q (ReplayFast.packedGroup 4 0x89a004c0030002003400280e10e9a2aec06480570d86002473c40058322001400680030186000400380e10ea623b454f800b02a2018c77389688017000c3a988ed158a00140618301082900160018001000e00340708017000a05440448099025a39e401780cd0402003c11a81e7003d001607880dd0131000e0c889790002000c009863b001a0014005801100d209cc32e80a10dde05c46ec804905b61952008c75311d62a440978010801700043a98003000a001c4758a91001a0054166812f001e002c4b980119fa601d2005c00d0cba1ae4096808900150016003800d000a006416680f9001e0d3c037845f01e200bc0728010803306541a78118802b02e435181268027003400380e1207240b40ca82cd01f1000e4bc80030ea623ac5488001001a0384009874d002a05fc316401581c20d3c0868209038a06ec00a80f120a5004e00980030ea623ac54888f311b223b45628973025e133c4b88025006d004e001875311d62a44000800d069618b42d689730032004c19d80f280330d4c36184c31f0a067c2158374802b1b0c265401381e2038407682f701ca0732001c003000e1d4c4768ac5153e000400680e101023ba4180829702a1003e01680cd01dd002604480fc80071d4c4758891152223b443f80010006002435c8007001a) (ReplayFast.packedGroup 1 0x5880090006000400680e1000a1d34061800700261014005919301060cb4361805501e20542005c6ff01c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441297 : (runProg 6 (evenMask 217) (s2441297,get4 s2441297 0) p2441297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h113 h117 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441297 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1039 117),Z1826,(R u112 Z2483 112)⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1988 71),Z2692⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R Z2169 u122 122),(R u117 Z2844 117)⟩,⟨⟨Z854,Z4081,Z854,Z854⟩,(R u65 Z1679 65),Z2346,Z3199⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3501,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,Z1274,(R u112 Z2042 112),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,Z2251,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z886,Z4114,Z886,Z886⟩,(R Z1716 u2 2),(R u112 Z2368 112),Z3246⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u6 Z1912 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,(R Z1319 u122 122),(R u121 Z2093 121),(R u117 Z2784 117)⟩,⟨⟨(R u71 Z730 71),Z4041,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1538 32),(R u112 Z2267 112),Z2911⟩,⟨⟨Z937,Z4136,Z937,Z937⟩,Z1746,(R u112 Z2409 112),(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z417,Z3635,Z417,Z417⟩,Z1163,(R u70 Z1949 70),Z2676⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R Z1452 u61 61),(R (R Z2140 u44 44) u58 58),Z2813⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2311,Z3098⟩,⟨⟨Z990,Z4165,Z990,Z990⟩,Z1783,Z2434,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1048 117),Z1831,(R u112 Z2487 112)⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z2696⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1485 32),(R (R Z2194 u44 44) u59 59),Z2849⟩,⟨⟨Z863,Z4087,Z863,Z863⟩,Z1693,(R Z2355 u48 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R (R Z1876 u5 5) u53 53),Z2579⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3750,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2054 112),Z2766⟩,⟨⟨(R u7 Z701 7),Z4026,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,(R u112 Z2255 112),Z2891⟩,⟨⟨(R Z895 u66 66),Z4120,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1724,Z2374,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3596,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,Z1416,(R u121 Z2102 121),(R u117 Z2788 117)⟩,⟨⟨(R u32 Z745 32),Z4046,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1550,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4147,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1752,(R u112 Z2413 112),Z3320⟩⟩,⟨⟨⟨Z431,Z3645,Z431,Z431⟩,(R u32 Z1174 32),Z1958,Z2680⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,Z1457,Z2145,Z2824⟩,⟨⟨(R u1 Z811 1),(R (R Z4066 u27 27) u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1640,Z2320,(R (R Z3102 u122 122) u123 123)⟩,⟨Z998,(R Z1794 u67 67),(R u112 Z2468 112),Z3378⟩⟩⟩,⟨⟨⟨⟨Z141,Z3470,Z141,Z141⟩,(R u6 Z1063 6),Z1839,(R u57 Z2502 57)⟩,⟨⟨(R Z472 u66 66),Z3716,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1237 u27 27),(R u71 Z2003 71),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2207,Z2862⟩,⟨⟨Z872,Z4103,Z872,Z872⟩,Z1698,(R u112 Z2359 112),Z3231⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R u117 Z1884 117),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,Z1298,(R u57 Z2070 57),Z2771⟩,⟨⟨(R u71 Z714 71),Z4031,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1528 u96 96),Z2259,Z2899⟩,⟨⟨Z902,Z4125,Z902,Z902⟩,Z1731,Z2394,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,(R (R Z1423 u91 91) u96 96),(R u121 Z2109 121),Z2793⟩,⟨⟨(R u112 Z772 112),Z4051,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1582 u91 91) u96 96),Z2285,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4152,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1768 u3 3),(R u112 Z2418 112),Z3333⟩⟩,⟨⟨⟨Z440,Z3654,Z440,Z440⟩,(R Z1186 u8 8),(R u7 Z1968 7),Z2684⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,Z2154,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z830 65),(R (R Z4071 u27 27) u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),(R Z2327 u125 125),Z3178⟩,⟨Z1002,(R Z1798 u67 67),(R u112 Z2472 112),Z3385⟩⟩⟩,⟨⟨⟨⟨Z187,Z3489,Z187,Z187⟩,(R u6 Z1073 6),Z1846,Z2548⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,(R u121 Z1260 121),Z2017,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4016,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1494 32),(R Z2220 u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z878,Z4110,Z878,Z878⟩,Z1705,Z2363,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u117 Z1892 117),(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3780,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1309,(R u57 Z2078 57),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1533 u96 96),Z2263,Z2907⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4130,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1742 u66 66),Z2399,Z3301⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3623,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3829,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1434,Z2124,Z2805⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),(R Z2301 u61 61),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z982,Z4157,Z982,Z982⟩,Z1774,Z2422,Z3341⟩⟩,⟨⟨⟨Z450,Z3661,Z450,Z450⟩,Z1202,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1477 u125 125),Z2165,Z2839⟩,⟨⟨Z845,(R (R Z4076 u27 27) u91 91),Z845,Z845⟩,Z1661,Z2335,(R (R Z3182 u61 61) u64 64)⟩,⟨Z1032,(R (R Z1820 u44 44) u52 52),(R u112 Z2477 112),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z1827,(R u112 Z2484 112)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z1991 71),Z2693⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1482 32),Z2170,(R u117 Z2845 117)⟩,⟨⟨Z856,Z4083,Z856,Z856⟩,(R u65 Z1681 65),Z2348,Z3200⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3505,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z513,Z3743,Z513,Z513⟩,Z1275,(R u112 Z2045 112),Z2753⟩,⟨⟨(R u7 Z695 7),Z4022,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2252,Z2886⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,(R Z1718 u2 2),(R u112 Z2369 112),Z3257⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u6 Z1914 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z570,Z3810,Z570,Z570⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R u117 Z2785 117)⟩,⟨⟨(R u71 Z732 71),Z4042,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1543 32),(R u112 Z2268 112),(R u57 Z2926 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4137,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1748,(R u112 Z2410 112),Z3317⟩⟩,⟨⟨⟨Z421,Z3641,Z421,Z421⟩,(R u32 Z1168 32),(R u70 Z1950 70),Z2677⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2313,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z992,Z4166,Z992,Z992⟩,Z1784,(R u112 Z2464 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1833,(R u57 Z2490 57)⟩,⟨⟨(R Z468 u66 66),Z3710,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2697⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R (R Z2195 u44 44) u59 59),Z2850⟩,⟨⟨(R Z866 u2 2),Z4088,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1694,(R u112 Z2356 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1879,Z2580⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3752,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R (R Z1293 u28 28) u58 58),(R Z2060 u72 72),Z2767⟩,⟨⟨(R u7 Z703 7),Z4028,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,(R u112 Z2256 112),Z2896⟩,⟨⟨(R Z896 u66 66),Z4121,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1725,Z2380,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u6 Z1921 6),Z2626⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,Z1417,(R u121 Z2104 121),Z2790⟩,⟨⟨(R u32 Z751 32),Z4047,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1575,Z2278,(R u121 Z2944 121)⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,Z1754,(R u112 Z2414 112),Z3321⟩⟩,⟨⟨⟨Z433,Z3651,Z433,Z433⟩,Z1176,(R u7 Z1962 7),Z2681⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,Z1459,Z2147,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z821 65),(R (R Z4067 u27 27) u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),(R Z2323 u125 125),(R Z3103 u123 123)⟩,⟨Z999,(R Z1795 u67 67),(R u112 Z2469 112),Z3380⟩⟩⟩,⟨⟨⟨⟨Z161,Z3472,Z161,Z161⟩,(R u6 Z1067 6),Z1841,(R u57 Z2503 57)⟩,⟨⟨(R Z473 u66 66),Z3718,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1249 121),(R u71 Z2004 71),(R u117 Z2730 117)⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2214,Z2863⟩,⟨⟨Z873,Z4106,Z873,Z873⟩,Z1699,Z2360,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R u117 Z1886 117),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z538,Z3775,Z538,Z538⟩,Z1300,(R u57 Z2072 57),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z717 71),Z4032,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1529 u96 96),(R u112 Z2260 112),Z2902⟩,⟨⟨Z905,Z4126,Z905,Z905⟩,Z1733,Z2395,Z3295⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3617,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z596,Z3826,Z596,Z596⟩,(R (R Z1424 u91 91) u96 96),Z2112,Z2794⟩,⟨⟨(R u112 Z778 112),Z4052,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1583 u91 91) u96 96),Z2289,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z977 u28 28) u52 52),Z4154,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1769 u3 3),Z2419,Z3335⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3656,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1190,(R u7 Z1971 7),Z2685⟩,⟨⟨(R Z632 u69 69),Z3862,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1466,Z2158,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z832 65),(R (R Z4073 u27 27) u91 91),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1653 1),(R Z2328 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z1003,Z1799,(R u112 Z2473 112),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3491,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1847,Z2551⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3733,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1261 121),Z2023,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z682,(R (R Z4017 u27 27) u91 91),Z682,Z682⟩,(R u32 Z1496 32),(R Z2221 u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z880,Z4111,Z880,Z880⟩,Z1707,Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u117 Z1895 117),Z2594⟩,⟨⟨Z556,Z3784,Z556,Z556⟩,Z1312,(R u57 Z2080 57),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2264,Z2908⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,(R Z1743 u66 66),Z2401,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3627,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,Z1449,Z2126,Z2806⟩,⟨⟨(R u1 Z798 1),Z4057,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),(R Z2302 u61 61),Z3095⟩,⟨⟨Z986,Z4162,Z986,Z986⟩,Z1775,Z2424,Z3351⟩⟩,⟨⟨⟨Z451,Z3663,Z451,Z451⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1977 7),Z2689⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),(R Z2166 u122 122),Z2840⟩,⟨⟨Z847,Z4078,Z847,Z847⟩,(R u65 Z1670 65),Z2336,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u117 Z1034 117),(R (R Z1823 u44 44) u52 52),(R u112 Z2480 112),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u117 Z1043 117),Z1828,(R u112 Z2485 112)⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,Z1216,(R u71 Z1993 71),Z2694⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1483 32),(R (R Z2191 u44 44) u59 59),(R u117 Z2846 117)⟩,⟨⟨Z858,Z4084,Z858,Z858⟩,(R u65 Z1684 65),(R Z2351 u48 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1863,(R Z2566 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3746,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1277,(R u112 Z2048 112),Z2764⟩,⟨⟨(R u7 Z697 7),Z4023,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2253,Z2888⟩,⟨⟨(R Z892 u66 66),Z4117,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1721,(R u112 Z2371 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u6 Z1915 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R u117 Z2786 117)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,(R u32 Z1544 32),Z2269,(R u57 Z2927 57)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4138,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1749,(R u112 Z2411 112),Z3318⟩⟩,⟨⟨⟨Z424,Z3642,Z424,Z424⟩,Z1170,(R u70 Z1951 70),Z2678⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,(R Z1454 u61 61),(R Z2142 u58 58),Z2815⟩,⟨⟨(R u1 Z808 1),(R (R Z4063 u27 27) u91 91),(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2315,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z994,Z4167,Z994,Z994⟩,Z1786,(R u112 Z2466 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,Z1837,(R u57 Z2496 57)⟩,⟨⟨(R Z469 u66 66),Z3712,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2698⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R Z2196 u59 59),Z2857⟩,⟨⟨(R Z868 u2 2),Z4089,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1695,(R u112 Z2357 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u117 Z1881 117),Z2583⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,(R Z1294 u58 58),Z2064,Z2768⟩,⟨⟨(R u7 Z704 7),Z4029,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,Z2257,Z2897⟩,⟨⟨(R Z897 u66 66),Z4122,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1727,Z2382,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2627⟩,⟨⟨Z580,Z3818,Z580,Z580⟩,Z1421,(R u121 Z2106 121),Z2791⟩,⟨⟨(R (R Z761 u8 8) u48 48),(R (R Z4048 u27 27) u91 91),(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1576,Z2280,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z952,Z4150,Z952,Z952⟩,Z1760,(R u112 Z2415 112),Z3328⟩⟩,⟨⟨⟨Z434,Z3652,Z434,Z434⟩,(R u32 Z1178 32),(R u7 Z1965 7),Z2682⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,Z1460,Z2148,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z824 65),(R (R Z4068 u27 27) u91 91),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),(R Z2325 u125 125),(R Z3104 u122 122)⟩,⟨Z1000,(R Z1796 u67 67),(R u112 Z2470 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3473,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1842,Z2541⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,(R u121 Z1251 121),Z2005,(R u117 Z2736 117)⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),(R Z2217 u123 123),Z2869⟩,⟨⟨Z875,Z4107,Z875,Z875⟩,Z1701,Z2361,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3553,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,Z1889,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3776,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1306,(R u57 Z2074 57),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z720 71),(R (R Z4033 u27 27) u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1530 u96 96),(R u112 Z2261 112),Z2904⟩,⟨⟨Z911,Z4128,Z911,Z911⟩,Z1736,Z2396,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3619,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,(R (R Z1426 u91 91) u96 96),Z2117,Z2796⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4053,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1584 u96 96),(R Z2297 u61 61),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z4155,Z979,Z979⟩,(R Z1771 u3 3),Z2420,Z3337⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3658,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1193,(R u7 Z1973 7),Z2686⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1468,Z2161,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z835 65),(R (R Z4074 u27 27) u91 91),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),Z2329,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1004,Z1800,(R u112 Z2474 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3495,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1849,Z2560⟩,⟨⟨Z501,Z3735,Z501,Z501⟩,(R Z1263 u91 91),(R (R Z2033 u8 8) u48 48),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,(R u32 Z1497 32),(R Z2222 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,Z1710,(R u112 Z2366 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3568,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2606⟩,⟨⟨Z557,Z3786,Z557,Z557⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R u117 Z2782 117)⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1536 32),Z2265,Z2909⟩,⟨⟨Z928,Z4133,Z928,Z928⟩,(R Z1744 u66 66),(R Z2404 u48 48),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),(R u70 Z1946 70),Z2674⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,(R Z1450 u61 61),Z2135,Z2811⟩,⟨⟨(R u1 Z800 1),Z4059,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1595 32),Z2304,Z3096⟩,⟨⟨Z988,Z4163,Z988,Z988⟩,Z1778,Z2425,Z3352⟩⟩,⟨⟨⟨Z453,Z3670,Z453,Z453⟩,(R Z1212 u72 72),(R u7 Z1978 7),Z2690⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2841⟩,⟨⟨Z849,Z4079,Z849,Z849⟩,(R u65 Z1673 65),Z2337,(R (R Z3184 u58 58) u64 64)⟩,⟨Z1035,(R (R Z1824 u44 44) u52 52),(R u112 Z2481 112),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3441,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u117 Z1045 117),Z1829,(R u112 Z2486 112)⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,(R u57 Z1223 57),(R u71 Z1994 71),Z2695⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1484 32),(R (R Z2193 u44 44) u59 59),(R u117 Z2847 117)⟩,⟨⟨Z860,Z4086,Z860,Z860⟩,(R Z1687 u113 113),(R Z2353 u48 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3512,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1093 70),(R (R Z1875 u5 5) u53 53),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3749,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R Z1291 u28 28) u58 58),(R u112 Z2051 112),Z2765⟩,⟨⟨(R u7 Z700 7),Z4025,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,(R u112 Z2254 112),Z2890⟩,⟨⟨(R Z894 u66 66),Z4119,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1722,Z2372,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3593,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u6 Z1918 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z577,Z3813,Z577,Z577⟩,Z1415,(R u121 Z2100 121),(R u117 Z2787 117)⟩,⟨⟨Z739,Z4045,Z739,Z739⟩,Z1549,Z2273,(R u57 Z2928 57)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4139,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1751,(R u112 Z2412 112),Z3319⟩⟩,⟨⟨⟨Z425,Z3644,Z425,Z425⟩,(R u32 Z1172 32),Z1952,Z2679⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,Z1455,(R (R Z2143 u44 44) u58 58),Z2823⟩,⟨⟨(R u1 Z809 1),(R (R Z4065 u27 27) u91 91),(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2317,(R (R Z3101 u122 122) u123 123)⟩,⟨Z995,Z1789,(R u112 Z2467 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3469,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),Z1838,(R u57 Z2497 57)⟩,⟨⟨(R Z471 u66 66),Z3713,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2699⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2197,Z2859⟩,⟨⟨(R Z870 u2 2),Z4102,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1696,(R u112 Z2358 112),Z3211⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3524,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1100 70),Z1883,Z2586⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2067 57),Z2770⟩,⟨⟨(R u7 Z706 7),Z4030,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2258,Z2898⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,Z1730,Z2393,Z3291⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2639⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R (R Z1422 u91 91) u96 96),(R u121 Z2107 121),Z2792⟩,⟨⟨(R u112 Z769 112),Z4049,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1581 u91 91) u96 96),Z2283,Z3052⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4151,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1763,(R u112 Z2416 112),Z3331⟩⟩,⟨⟨⟨Z437,Z3653,Z437,Z437⟩,(R u32 Z1181 32),(R u7 Z1967 7),Z2683⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2150,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z826 65),(R (R Z4070 u27 27) u91 91),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1649 1),(R Z2326 u125 125),Z3158⟩,⟨Z1001,(R Z1797 u67 67),(R u112 Z2471 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3488,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1844,Z2547⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,(R u121 Z1252 121),Z2011,(R u117 Z2742 117)⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),(R Z2219 u123 123),Z2875⟩,⟨⟨Z876,Z4109,Z876,Z876⟩,Z1704,Z2362,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u117 Z1890 117),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3778,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1307,(R u57 Z2076 57),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1531 u96 96),(R u112 Z2262 112),Z2906⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4129,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1741 u66 66),Z2398,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3828,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1428,Z2122,Z2797⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,(R (R Z1585 u91 91) u96 96),(R Z2299 u61 61),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z981,Z4156,Z981,Z981⟩,(R Z1772 u3 3),Z2421,Z3339⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3660,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1196,(R u7 Z1974 7),Z2687⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),(R Z2164 u122 122),Z2838⟩,⟨⟨(R Z840 u113 113),(R (R Z4075 u27 27) u91 91),(R Z840 u113 113),(R Z840 u113 113)⟩,(R u1 Z1656 1),Z2334,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R Z1027 u5 5) u53 53),Z1812,(R u112 Z2475 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3500,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z504,Z3737,Z504,Z504⟩,Z1269,(R (R Z2035 u8 8) u48 48),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4020,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,(R u112 Z2250 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z884,Z4113,Z884,Z884⟩,(R Z1715 u2 2),(R u112 Z2367 112),Z3245⟩⟩,⟨⟨⟨Z368,Z3569,Z368,Z368⟩,(R u7 Z1122 7),Z1905,Z2613⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,(R Z1318 u122 122),(R u57 Z2083 57),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R u112 Z2266 112),Z2910⟩,⟨⟨Z931,Z4134,Z931,Z931⟩,(R Z1745 u66 66),(R Z2406 u48 48),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3633,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1158,(R u70 Z1947 70),Z2675⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,(R Z1451 u61 61),(R (R Z2138 u44 44) u58 58),Z2812⟩,⟨⟨(R u1 Z802 1),Z4060,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),Z2307,Z3097⟩,⟨⟨Z989,Z4164,Z989,Z989⟩,Z1780,Z2427,Z3353⟩⟩,⟨⟨⟨Z454,Z3683,Z454,Z454⟩,(R (R Z1213 u72 72) u96 96),Z1979,Z2691⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1480 u125 125),(R Z2168 u122 122),(R u117 Z2843 117)⟩,⟨⟨Z852,Z4080,Z852,Z852⟩,(R u65 Z1675 65),Z2339,Z3198⟩,⟨(R u117 Z1037 117),(R (R Z1825 u44 44) u52 52),(R u112 Z2482 112),Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441297 ok2441297)

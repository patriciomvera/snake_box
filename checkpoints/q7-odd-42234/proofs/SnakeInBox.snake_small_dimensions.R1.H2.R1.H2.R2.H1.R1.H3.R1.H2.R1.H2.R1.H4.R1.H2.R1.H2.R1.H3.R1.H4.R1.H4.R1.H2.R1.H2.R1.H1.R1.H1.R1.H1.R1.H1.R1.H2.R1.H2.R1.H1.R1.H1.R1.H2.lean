import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 16108044400) (lf 3825639465) (lf 3825639465)) (lf 101553901350691461298487312) (lf 132507057873101)) (node (node (lf 14832345237) (lf 3506559) (lf 14832345237) (lf 14832345237)) (lf 95509714830349899919622172) (lf 9150593986187843240136) (lf 141303419314353)) (node (node (lf 15436415143) (lf 1015825) (lf 15436415143) (lf 15436415143)) (lf 1859781) (lf 140202833862875) (lf 1157561459784024256))) (node (node (node (lf 92369178460297) (lf 3506487) (lf 92369178460297) (lf 92369178460297)) (node (lf 91880723694654925561987088) (lf 15705112648) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 18143619751945) (lf 3424613) (lf 18143619751945) (lf 18143619751945)) (lf 66524816023593) (lf 186923151433796) (lf 69826572574767)) (node (node (lf 53330676293661) (lf 15435874309) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 1810525) (lf 141303956185305)) (node (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (lf 14295867589) (lf 53332555735073) (lf 3178761))) (node (node (node (lf 13825851536) (lf 3178821) (lf 13825851536) (lf 13825851536)) (node (lf 8855301943827497287824) (lf 125358687682646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 3309935) (lf 101715631349897) (lf 101715631349897)) (lf 1116994424494424216) (lf 188022797295686) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 1916935) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 123709890978005) (lf 1702429936700833850)) (node (node (lf 102266259734699) (lf 136350717116456) (lf 102266259734699) (lf 102266259734699)) (lf 13893181639) (lf 141302345474257) (lf 3522835))) (node (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 123709622509769) (lf 1657386792662171728)) (node (node (lf 125355869667493) (lf 14228267092) (lf 125355869667493) (lf 125355869667493)) (lf 141300197744825) (lf 53332690034719) (lf 140754602934462)) (node (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154308) (lf 59930162274341) (lf 3244321)))) (node (node (node (node (lf 303109) (lf 3309873) (lf 303109) (lf 303109)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 3277151) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 16107143280) (lf 4362543129) (lf 4362543129)) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 1794139) (lf 8892402629997261095088)) (node (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 124258371551428) (lf 122610245099727) (lf 3219847))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (lf 7315529805) (lf 132506789404873)) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115288703129) (lf 121510599237829) (lf 13503521126143398363182)) (node (node (lf 106113677893785) (lf 1015813) (lf 106113677893785) (lf 106113677893785)) (lf 4362592287) (lf 53332555816989) (lf 140754200363224)) (node (node (lf 128105521225897) (lf 98967321215016) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 1585320401457250336) (lf 3178765))) (node (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228341803) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 55528894275619) (lf 10200743953) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 121510733455517) (lf 68726792364093)) (node (node (lf 3288703019) (lf 105565196386356) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 8302034753247350751392) (lf 3277077))) (node (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 15033401440) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 1941613)) (node (node (lf 6241394717) (lf 3375485) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 119311441666201) (lf 141303419363565)) (node (node (lf 25841275035683) (lf 14630920282) (lf 25841275035683) (lf 25841275035683)) (lf 141300197728433) (lf 69825498701903) (lf 141304358969569)) (node (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 1603340847750348836) (lf 3178789)))) (node (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 12885917760) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 5838725143) (lf 3408225) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 17046683772) (lf 8120639513) (lf 8120639513)) (lf 132506252353741) (lf 1080994218401956012)) (node (node (lf 6375596055) (lf 12482723845) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 122610379350171) (lf 1859763)) (node (node (lf 10920724719606218145828) (lf 109961363914776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 1008928926708973774) (lf 3326211))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 132504104607919) (lf 126458065109076) (lf 132504104607919) (lf 132504104607919)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 88520954929289) (lf 3506535) (lf 88520954929289) (lf 88520954929289)) (lf 136901614280857) (lf 120960776315076) (lf 140203907735787)) (node (node (lf 864779649611399312) (lf 12080021511) (lf 864779649611399312) (lf 864779649611399312)) (lf 4228341807) (lf 68725987057749) (lf 1153058409375531192)) (node (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 123710025179345) (lf 3293453))) (node (node (node (lf 1450129) (lf 3408201) (lf 1450129) (lf 1450129)) (node (lf 1387141674337476644) (lf 125358956118106) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7449731143) (lf 9150666052578913616040)) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 122060287959190) (lf 9372026984762365821102)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779568176) (lf 1008927827197329564) (lf 8523604031)) (node (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 15503909063) (lf 9445746396616225063072) (lf 3424537))) (node (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (node (lf 1396149973103722518) (lf 131956697071716) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 10805813403) (lf 3473789) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 123709622493337) (lf 132507192074417)) (node (node (lf 56628003282983) (lf 15302008932) (lf 56628003282983) (lf 56628003282983)) (lf 7121298999747529801888) (lf 52232909938719) (lf 141304358772929)) (node (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 119310502125705) (lf 130307766132901) (lf 3162407)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 119860189937736) (lf 35737416605737) (lf 35737416605737)) (lf 14698537163) (lf 1044962122311188646)) (node (node (lf 1753239) (lf 3514795) (lf 1753239) (lf 1753239)) (lf 31339638497305) (lf 8855446076609906966672) (lf 69826572574823)) (node (node (lf 53328528793625) (lf 14362001413) (lf 53328528793625) (lf 53328528793625)) (lf 851282596235411612) (lf 122060556427418) (lf 25233924152)) (node (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (lf 11953940565911115702276) (lf 1843297) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132504104607913) (lf 14228095060) (lf 132504104607913) (lf 132504104607913)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 119307817394325) (lf 3342701) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (lf 96114251527134608856825886) (lf 68725718556749) (lf 1024059)) (node (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 123710025113761) (lf 3244303))) (node (node (node (lf 1234000593027235859) (lf 3539273) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709622509781) (lf 62129856946257)) (node (node (lf 125905692598437) (lf 12886089792) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 1826911) (lf 141304358756543)) (node (node (lf 11611234469) (lf 15704948788) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 15772475619) (lf 3195163))) (node (node (node (lf 98966516727957) (lf 3490135) (lf 98966516727957) (lf 98966516727957)) (node (lf 1396149973103722518) (lf 15705358438) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 62128917192781) (lf 13429734148748914294828)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 68723839311901) (lf 136904298930377) (lf 132507057856689)) (node (node (lf 6912598055) (lf 1917073) (lf 6912598055) (lf 6912598055)) (lf 9445602264933327044768) (lf 105785658228184424664121374) (lf 141303419248833)) (node (node (lf 7449600047) (lf 12483264570) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 1044961022799544484) (lf 3408169))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3309867) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 196819964190790)) (node (node (lf 1677910035) (lf 3342685) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 16644915320) (lf 3825639449) (lf 3825639449)) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (lf 95509714816837451367415836) (lf 8265118743802991411352) (lf 132506789224625)) (node (node (lf 126455515512999) (lf 1187964) (lf 126455515512999) (lf 126455515512999)) (lf 1663175) (lf 123710025162959) (lf 3162371))) (node (node (node (lf 109961364504713) (lf 3522871) (lf 109961364504713) (lf 109961364504713)) (node (lf 91882494582086001678942224) (lf 131954818023496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1679437) (lf 128108608659657)) (node (node (lf 31338296188937) (lf 3457381) (lf 31338296188937) (lf 31338296188937)) (lf 66524816023577) (lf 186923151433748) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 1916933) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 53332555817045) (lf 141303956185273)) (node (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 15369609413) (lf 1585320401457348688) (lf 3211529))) (node (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 126458199326806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906611405) (lf 132506789159081)) (node (node (lf 119309428072601) (lf 3342703) (lf 119309428072601) (lf 119309428072601)) (lf 1116998273120665752) (lf 188022797295638) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 105565935583406) (lf 123709890977997) (lf 8389501021)) (node (node (lf 128654538801323) (lf 11275305000) (lf 128654538801323) (lf 128654538801323)) (lf 14430052551) (lf 141302345474209) (lf 3178773))) (node (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 15705309280) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 846779546229620890) (lf 136904298930391) (lf 1657386792662171696)) (node (node (lf 125356406538405) (lf 14362001425) (lf 125356406538405) (lf 125356406538405)) (lf 106115691323553) (lf 53332690001999) (lf 1153061708313116862)) (node (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 1477220814650114056) (lf 195720318328900) (lf 3277089)))) (node (node (node (node (lf 565253) (lf 3326257) (lf 565253) (lf 565253)) (node (lf 16040452263) (lf 15705047104) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 139654083887216) (lf 8120705081) (lf 8120705081)) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 6376104027) (lf 9445818464107209818288)) (node (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 1417361) (lf 3211583) (lf 1417361) (lf 1417361)) (node (lf 132503030849709) (lf 119860995244116) (lf 132503030849709) (lf 132503030849709)) (lf 6241755205) (lf 132506789404841)) (node (node (lf 10330428900450345582600) (lf 3408231) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136902151184565) (lf 121510599237781) (lf 13503584177088541343790)) (node (node (lf 123705863938201) (lf 17046683653) (lf 123705863938201) (lf 123705863938201)) (lf 8523358271) (lf 51133398294605) (lf 140754200363192)) (node (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 1585320401323032608) (lf 3195149))) (node (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (node (lf 33538930286629) (lf 14362312790) (lf 33538930286629) (lf 33538930286629)) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 10201735192) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260913) (lf 123709890928845) (lf 1711436585126035516)) (node (node (lf 3288703013) (lf 109963242962996) (lf 3288703013) (lf 3288703013)) (lf 127008023060679) (lf 9445746397716005191840) (lf 3227927))) (node (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 139653010145376) (lf 846776247694688404) (lf 846776247694688404)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 4093878293) (lf 3391869) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 136903762043033) (lf 132507192107217)) (node (node (lf 2751782947) (lf 15033171985) (lf 2751782947) (lf 2751782947)) (lf 141300197728417) (lf 69825498701855) (lf 141304358969537)) (node (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 1603340847750348836) (lf 3195173)))) (node (node (node (node (lf 581639) (lf 3473717) (lf 581639) (lf 581639)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (lf 14698520779) (lf 131407143297191)) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953542185) (lf 132506252353737) (lf 1067481769849749676)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 864795044787683500) (lf 121510733373595) (lf 1851570)) (node (node (lf 10920724715757726105608) (lf 116558433779736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 1144037465621479638) (lf 3350935))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 106114751766697) (lf 15705210964) (lf 106114751766697) (lf 106114751766697)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 119309428007063) (lf 3539303) (lf 119309428007063) (lf 119309428007063)) (lf 106115288604825) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 1008894837687255184) (lf 12482723847) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341791) (lf 53332555767837) (lf 1153058409375531192)) (node (node (lf 8560118009301034123400) (lf 117659019165736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 141302345490649) (lf 3326221))) (node (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (node (lf 1387141674337476628) (lf 126458467762266) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648923) (lf 118761685827734) (lf 9372026984762097385646)) (node (node (lf 88253503491431971867082756) (lf 12482723857) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779568160) (lf 1008927827197264028) (lf 1720444884026638398)) (node (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 15504023779) (lf 3473689))) (node (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 170428463513638) (lf 136354743648356) (lf 170428463513638) (lf 170428463513638)) (lf 62127843434569) (lf 68727060930605)) (node (node (lf 10537361557) (lf 3506557) (lf 10537361557) (lf 10537361557)) (lf 35738221977629) (lf 136903762026697) (lf 141303419363505)) (node (node (lf 6912548903) (lf 15435874321) (lf 6912548903) (lf 6912548903)) (lf 9445602264933595545776) (lf 69825364418639) (lf 141303956250849)) (node (node (lf 7449485359) (lf 15704997946) (lf 7449485359) (lf 7449485359)) (lf 128106595147913) (lf 128108474179749) (lf 3309863)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672361) (lf 123158724870216) (lf 62125695672361) (lf 62125695672361)) (lf 15772278987) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3539297) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 8855446076609906933904) (lf 62129856897103)) (node (node (lf 53330676293663) (lf 14630469637) (lf 53330676293663) (lf 53330676293663)) (lf 864795044384964764) (lf 999920078253801626) (lf 25233924152)) (node (node (lf 101716168335525) (lf 125354526933016) (lf 101716168335525) (lf 101716168335525)) (lf 13758963909) (lf 53332690051153) (lf 3514795))) (node (node (node (lf 1433745) (lf 3506497) (lf 1433745) (lf 1433745)) (node (lf 7084346957107568115856) (lf 139652204838996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 101715094446217) (lf 3162479) (lf 101715094446217) (lf 101715094446217)) (lf 864792845361676440) (lf 990910679573102740) (lf 132507192058031)) (node (node (lf 1306066984232058915) (lf 14362001415) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405487) (lf 68725718556701) (lf 1040475)) (node (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 12027664488512367419398) (lf 141302345490593) (lf 3260687))) (node (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 14630748250) (lf 101716973740197) (lf 101716973740197)) (lf 14966989007) (lf 131407411962027)) (node (node (lf 12483526811) (lf 3449251) (lf 12483526811) (lf 12483526811)) (lf 102816351084699) (lf 119311441764553) (lf 62129856946225)) (node (node (lf 125906229469349) (lf 13422362641) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 53332690034775) (lf 140203773386943)) (node (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 1892579) (lf 3277083))) (node (node (node (lf 116558702772373) (lf 3539287) (lf 116558702772373) (lf 116558702772373)) (node (lf 170428463366166) (lf 131956831289446) (lf 170428463366166) (lf 170428463366166)) (lf 62128917192777) (lf 13429788193594314162220)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 123709622395033) (lf 141303419347121)) (node (node (lf 88859811084653856798556166) (lf 16107044881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602263833815416992) (lf 105785658223678075989245982) (lf 1157564758855909600)) (node (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 119310502109321) (lf 1062975421309026468) (lf 3424553))))) (node (node (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 196819964190758)) (node (node (lf 47830433718291) (lf 3162463) (lf 47830433718291) (lf 47830433718291)) (node (lf 8120639541) (lf 1917052) (lf 8120639541) (lf 8120639541)) (lf 132505178595533) (lf 130307900350669)) (node (node (lf 8117414157133615939732) (lf 57349) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 9150593986187843240088) (lf 9445818464107210014928)) (node (node (lf 15436464295) (lf 17046683665) (lf 15436464295) (lf 15436464295)) (lf 1859783) (lf 140202833862871) (lf 3187075))) (node (node (node (lf 109962438246537) (lf 3391803) (lf 109962438246537) (lf 109962438246537)) (node (lf 91882494649641645491191824) (lf 13422788680) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 10330428900450345598996) (lf 3506533) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 186922681532436) (lf 69826438291503)) (node (node (lf 87045020344130017658339344) (lf 16107044869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 53332555817037) (lf 141303956054201)) (node (node (lf 128105521160357) (lf 10201563160) (lf 128105521160357) (lf 128105521160357)) (lf 15369674949) (lf 1585320401457348640) (lf 3227913))) (node (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 12550840499) (lf 15705227350) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 188022327394326) (lf 131407411994799)) (node (node (lf 29140078338083) (lf 1015815) (lf 29140078338083) (lf 29140078338083)) (lf 139650863194286) (lf 123709890977949) (lf 8389500989)) (node (node (lf 128655344107691) (lf 139649252048936) (lf 128655344107691) (lf 128655344107691)) (lf 15503794375) (lf 123709622460577) (lf 3195157))) (node (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571364) (lf 131956428636256) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 3195259) (lf 2214830101) (lf 2214830101)) (lf 855786745484361882) (lf 123709622509721) (lf 1657386792661942320)) (node (node (lf 125356406571173) (lf 14362484822) (lf 125356406571173) (lf 125356406571173)) (lf 141300197744817) (lf 69825498701911) (lf 140203706269886)) (node (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154248) (lf 195720318328868) (lf 3359011)))) (node (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 131954281152576) (lf 16040583343) (lf 16040583343)) (lf 181424653697099) (lf 131407277777095)) (node (node (lf 2080563219) (lf 3342687) (lf 2080563219) (lf 2080563219)) (node (lf 3825541145) (lf 16644014200) (lf 3825541145) (lf 3825541145)) (lf 123709085556937) (lf 1080994218402152652)) (node (node (lf 2080595991) (lf 11274616837) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 12765570287955624935450) (lf 9445818464106941382832)) (node (node (lf 26940786663433) (lf 102264782405656) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 140202699612367) (lf 3252619))) (node (node (node (lf 1679505) (lf 3277119) (lf 1679505) (lf 1679505)) (node (lf 106114751783081) (lf 123159530176596) (lf 106114751783081) (lf 106114751783081)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (lf 101716973658265) (lf 119311307415701) (lf 13503584176538181550126)) (node (node (lf 123708011454621) (lf 1187847) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 68725718605909) (lf 140754200232120)) (node (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 123710025212121) (lf 3244301))) (node (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559987) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 11275477032) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 123709890928797) (lf 2089087)) (node (node (lf 4094042157) (lf 116560312827956) (lf 4094042157) (lf 4094042157)) (lf 14430101703) (lf 9445746397716005126304) (lf 3375385))) (node (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 62129722662989)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 123709622493385) (lf 141303419363561)) (node (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 106115288670369) (lf 52232909938767) (lf 141304358904033)) (node (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 128108474425541) (lf 3227941)))) (node (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 116561655005256) (lf 62125695688745) (lf 62125695688745)) (lf 15772262603) (lf 1071984270166999238)) (node (node (lf 1245335) (lf 3473761) (lf 1245335) (lf 1245335)) (lf 35737953542169) (lf 8265082710607389065360) (lf 1080994217999302828)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 864795044787683484) (lf 122610245001371) (lf 2039929)) (node (node (lf 10920724719606218145800) (lf 117657945423896) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953868503918762827780) (lf 1144037465621479630) (lf 3416479))) (node (node (node (lf 112161730035856) (lf 3408193) (lf 112161730035856) (lf 112161730035856)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 14832738507) (lf 132506789388489)) (node (node (lf 88520954912905) (lf 3178861) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 120960776315028) (lf 132507192090799)) (node (node (lf 1008911880453062800) (lf 12885426183) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 8523341883) (lf 68725987057741) (lf 1040509)) (node (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 123710025179297) (lf 3162383))) (node (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 15705260122) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 100949364644900102929465414) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 3375481) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276715) (lf 999917878962077846) (lf 9372022478413690945710)) (node (node (lf 88255274378863047984037892) (lf 12483436602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779502624) (lf 995415378645057692) (lf 141304358887647)) (node (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 1035945575865450695) (lf 15772459235) (lf 3490073))) (node (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 170428463513622) (lf 15301836900) (lf 170428463513622) (lf 170428463513622)) (lf 62128917192783) (lf 68726792429645)) (node (node (lf 12684861595) (lf 3539325) (lf 12684861595) (lf 12684861595)) (lf 68723839311925) (lf 119311307448473) (lf 141303419347177)) (node (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545760) (lf 69825364418591) (lf 141303956250817)) (node (node (lf 4228243495) (lf 131953878499386) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 1062977070778040516) (lf 3326247)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446957) (lf 125357748158536) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 1744981) (lf 62129856897071)) (node (node (lf 35736342732825) (lf 15033171973) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 120960977551514) (lf 25233924152)) (node (node (lf 128104447402149) (lf 126454038577176) (lf 128104447402149) (lf 128104447402149)) (lf 14295834821) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 119307280490633) (lf 3211631) (lf 119307280490633) (lf 119307280490633)) (lf 1116998273120764072) (lf 1761367) (lf 140203907735759)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 1040443)) (node (node (lf 129205167038635) (lf 15704850472) (lf 129205167038635) (lf 129205167038635)) (lf 12027736546106405347334) (lf 123709890961617) (lf 3293455))) (node (node (node (lf 29138736029715) (lf 3440975) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 139652607492186) (lf 101716973740181) (lf 101716973740181)) (lf 16040730831) (lf 129207851638955)) (node (node (lf 14631010459) (lf 3473785) (lf 14631010459) (lf 14631010459)) (lf 855787295844221098) (lf 136903762043093) (lf 62129856716849)) (node (node (lf 125906229502117) (lf 13422960712) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 53332690034767) (lf 140754603065566)) (node (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 44535120453641) (lf 1925347) (lf 3178785))) (node (node (node (lf 116560313385109) (lf 3391835) (lf 116560313385109) (lf 116560313385109)) (node (lf 1515577) (lf 15436054630) (lf 1515577) (lf 1515577)) (lf 101553310987325458780586000) (lf 13429788191944442740780)) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 136904298930329) (lf 132507057660081)) (node (node (lf 127005338443943) (lf 16107315312) (lf 127005338443943) (lf 127005338443943)) (lf 1630405) (lf 123710025195735) (lf 1157564758855909568)) (node (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (lf 128107668971721) (lf 1062977070777794724) (lf 3457321))))) (node (node (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 196819494158374)) (node (node (lf 2080579607) (lf 3211615) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 17047568510) (lf 4362543145) (lf 4362543145)) (lf 123709085573321) (lf 130307900350637)) (node (node (lf 2214846487) (lf 139269) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 9150593986187843141784) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 1859787) (lf 140202833862863) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3178813) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318524526761) (lf 139651399532616) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 136905372803303)) (node (node (lf 10330428896601853558792) (lf 3539301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288703145) (lf 1531274456545656852) (lf 13503584177088541540398)) (node (node (lf 87046200935750735069642768) (lf 16643981317) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362592303) (lf 68725987057755) (lf 136904835801273)) (node (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (lf 117111747322053) (lf 12986944728738600452128) (lf 3326217))) (node (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 12483723443) (lf 131955757547606) (lf 12483723443) (lf 12483723443)) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228358203) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 55528357404707) (lf 17046683655) (lf 55528357404707) (lf 55528357404707)) (lf 139650796044462) (lf 121510733455565) (lf 8389369917)) (node (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 9445746397716005191888) (lf 3227925))) (node (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163571348) (lf 136354475212896) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 136903762043081) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 53332690001951) (lf 141304358969585)) (node (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 1477224663142137864) (lf 195719848296484) (lf 3522851)))) (node (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893214411) (lf 131407277777063)) (node (node (lf 5838659603) (lf 3375457) (lf 5838659603) (lf 5838659603)) (node (lf 8120639529) (lf 139654620758136) (lf 8120639529) (lf 8120639529)) (lf 132505178579145) (lf 1080994218402152620)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 122610379350219) (lf 9445818463007429755056)) (node (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 140202699579599) (lf 3293443))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (node (lf 132503030849705) (lf 125358553464916) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 136904835915945)) (node (node (lf 84122774184073) (lf 3457383) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280873) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 123708011454617) (lf 10200743943) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 53332555767885) (lf 136904768684216)) (node (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964864197) (lf 141302345490653) (lf 3260685))) (node (node (node (lf 1319057) (lf 3375433) (lf 1319057) (lf 1319057)) (node (lf 33538661720085) (lf 123159932829786) (lf 33538661720085) (lf 33538661720085)) (lf 6375989319) (lf 9150666052579047833768)) (node (node (lf 7969822190145161560200) (lf 3506545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 35738222010417) (lf 1008927827197329612) (lf 8523735135)) (node (node (lf 7315267629) (lf 117659824472116) (lf 7315267629) (lf 7315267629)) (lf 15503843527) (lf 9445746397715736690848) (lf 3408153))) (node (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228177943) (lf 15705342052) (lf 4228177943) (lf 4228177943)) (lf 53331750412365) (lf 62129722662957)) (node (node (lf 6241624093) (lf 3441021) (lf 6241624093) (lf 6241624093)) (lf 68723570860085) (lf 136904298930389) (lf 132507192074449)) (node (node (lf 3154452519) (lf 15301640209) (lf 3154452519) (lf 3154452519)) (lf 141300197630113) (lf 69825364451415) (lf 141304358904001)) (node (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 130307766132933) (lf 3326245)))) (node (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 117661166649416) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 14362542231) (lf 3490145) (lf 14362542231) (lf 14362542231)) (lf 66524816023605) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 35736342749209) (lf 14227767301) (lf 35736342749209) (lf 35736342749209)) (lf 864795044787617948) (lf 122060556427466) (lf 3080313)) (node (node (lf 10920724719606218129416) (lf 119856968712216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953940561512800755716) (lf 1144037465621446862) (lf 3449251))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 136353669906516) (lf 132504104607917) (lf 132504104607917)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 101715631349909) (lf 3309933) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 118761551593620) (lf 140203907735783)) (node (node (lf 1008911880453030032) (lf 13422362631) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8523341871) (lf 68725987057693) (lf 1024091)) (node (node (lf 1342104577880981547) (lf 123156577386536) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630687899719) (lf 141302345490641) (lf 3211535))) (node (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (node (lf 1387141674136010772) (lf 131956025983066) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448523) (lf 130307900334251)) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911276699) (lf 122060220711062) (lf 1974385)) (node (node (lf 99517413531813) (lf 12885426193) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 1008927826794610844) (lf 141304358887615)) (node (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 1876195) (lf 3522841))) (node (node (node (lf 117110136348821) (lf 3473751) (lf 117110136348821) (lf 117110136348821)) (node (lf 170428060712982) (lf 139653278580836) (lf 170428060712982) (lf 170428060712982)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (lf 68723839311917) (lf 136903762026649) (lf 132507057856721)) (node (node (lf 6912532515) (lf 1916945) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595480224) (lf 105784551419033653416149022) (lf 141303956119745)) (node (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 1062977070778040484) (lf 3375401)))) (node (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446953) (lf 126457259802696) (lf 62126769446953) (lf 62126769446953)) (lf 15772377291) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 3391845) (lf 18143619768329) (lf 18143619768329)) (lf 35737953443865) (lf 51132995510293) (lf 69826572574799)) (node (node (lf 53328528777241) (lf 15301640197) (lf 53328528777241) (lf 53328528777241)) (lf 4362592315) (lf 122060489179290) (lf 25233924152)) (node (node (lf 128105521160359) (lf 15704719384) (lf 128105521160359) (lf 128105521160359)) (lf 15369576645) (lf 53332689952801) (lf 3383707))) (node (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 123159664394326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738501) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 3285391) (lf 119309428007061) (lf 119309428007061)) (lf 1116998273120764056) (lf 52232641372183) (lf 140203907735727)) (node (node (lf 24741763391523) (lf 15033171975) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117039) (lf 105181121531399715726917660) (lf 745531)) (node (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 12027736550504854511622) (lf 141302345474265) (lf 3326223))) (node (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 125359358771296) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 14631256219) (lf 3506553) (lf 14631256219) (lf 14631256219)) (lf 855787295844221082) (lf 119311441764505) (lf 62129722499121)) (node (node (lf 98967590600869) (lf 14227767313) (lf 98967590600869) (lf 98967590600869)) (lf 106115691389089) (lf 69825498701915) (lf 140754603065534)) (node (node (lf 11879686309) (lf 12080611380) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 1876069) (lf 3211553))) (node (node (node (lf 116560313417877) (lf 3195229) (lf 116560313417877) (lf 116560313417877)) (node (lf 4362543157) (lf 139653412798566) (lf 4362543157) (lf 4362543157)) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 95507501207548606221221916) (lf 136903761928345) (lf 141303419314385)) (node (node (lf 11678318759) (lf 16644186232) (lf 11678318759) (lf 11678318759)) (lf 1663173) (lf 123710025195727) (lf 1157564758318907584)) (node (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 1892455) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd62ee871296431c6c0058007000a235c46f87950f36219c3ea84a50156245c0918b4f12392456257826a8f1b246442a811512422dbc4928b35122a1e3448682a704720de419f8b748f1b21545908b8102de1e325b7cbb716de2df25bcc2a716f122164718884976f002c0028c0696df002c00283b107962dba5d2c00b000e2e925c1c245060a09925a0c17317011efe446879380721e4c3df47fd81161ff259fc6dd0b512c7e23d85a8920b22a447c884e8ffb020448c8bff0ffa24742718b8312561cec5e7891a8ffb2cfc0058007000a1ff426e84e7122e245425288670f2a1f3c0558123163e244a3fecb3f000e00145a080ab0246244c48287fd10252d063e987fd8f321ff259fcb3f12262edc5a0891c976f002c0038005024602ac3e787d10f2a1e5c4338893094a245c26e8b1109a615642d2852106fa12c25d3cbdf094d2cf643388ed11212c7e5c7886710da1e543cd8815167a21443fc800b001200145df819307ce243423d8bb68ffb1ca426983b1001600143fe885507c6245458f8ba6980f11ec1f34c058ab216a2601c689006920063ce8800980319fc38447fb91b61fea5ffc00b0012001c13e828d05060a24486890f12262cfc5e9872b09ba139c31d8917122a247c5fecb5d162d2fee2b4875297f3002c00485e697ef0eac2fa4bf58d121c3a550caa110212fce550886897e31a643014bef876e181a5f6c6990c092fae5e687f897d3163c5f3c6cb0eb92f961e5861497c72f443e74be1841201025efc8690b562f763cb889297b7189c3944bd98762180a5ebcbd110692f563cd88df0e35209e4138300974f00240028645174d2f4e155872c97a323b44074b3d8012001c59e4bbf801600145df83e708f624925e7c57d09a124160048007120a1cb258fc4e7163d2f36476889e979709cc55b87f69793237c5e3c8990fa92f1631f87289783206447c8832963f1ca458f8bc097871e5c46c4bbf8c4e19045df8920978324843228bbf82e624325dec64516a52eee12282de8fb3239c3ec4bb98cd617925dbc64112492ed620f851c97671af4245870a976323745d7caf30c092eb63cc87fc975716245d4c41d0a3d2e9e0c9890c974b14c42534ba38c5e2e8615a872a973f203c3ca87f903252e7635b875e9737235c5ccc8ed11d52e5e2718b958eee1ca25c9c4dd0e5d2e4626e872c9707138c5c14b8f8016001c2524b7f90321e7c5bf4b8d85561caa5c5c4e70e512e2655b880c970f0cf45564b8589b22e0e2c284d0970300240028b339666064a5bfc7f703252df6593891496f709cc59dcb3b10312de611c837a96eb24245ba8b778b1e01025bac90909ae0f4c0204b73964a09425b8c41f0a3d2dbe1f1891496db150428c48178f3a205a5b5c2b5047206ca5b4c4e316452d9e4338b658f2a2d8e46b871a96c31c7446b88ed101e09525afc79b10d92d7625288a3914623344354b3f8ed62cfa5adc86d16b3226440a4b5790a22d56476886696a70abc3974b5195da204a5a7c4d909a216142be892b0e76246a47bc8f911ed2d363018b4b963223525a4c00b0012179c57d871c968f23645a2c8db11912d0e2c584d696831da459fc92b0e6a24a259ec9050e552cee3cf8b3991aa1c7259bc009000e095259ac3cb164d2cce59987fc920f0eac204490585560954487484b8c421ca23c6c9070016001448280390f721e34425871f077e237c1f188578f36215a599c79911ba1c72598c4f30e512cbe1dc84c108a6180a596c2ab0eea1caa595c7b91653234c425456d8ada0ee42604b2789b6134a592c71d15f32be44074b21801600145904b238ee61ca2590c3e308920f9a58fc3cb09ce134a58ec2ef04a12c6e140817304aa181c4068b1991f222a258bc3910bcd2c563b484fd0e592c4e3388673004d2c4626e84d0961f17e42fb84410d1600d2584c46716112c36366846700812c2e3578666961308340204b078ece1d72582c43703ba00d2561cac314c52c0e21b851c960318140c888a911f21fda57fc2d30a312bf60dc82e095f7227c57cc8ed11ad2bde048808f154d2bd640f8af3919a22ba578c05b09452b0e5618a6895bf016c12a4ac395be2b0c0df896d0e6e293c20e804095df23742f18aed8f32228a575c08b04e92ba61c884a095cf05cc1394ae5811601a426184a315ab2b544384adf95962b7c56181bf037a25b45348737149e036456e8ac10bba00d428b8ae38886197a56fcadf0a3e2b2232bc6570e252b7e56181bf15be2b22570c2d50e252b7e4b68acb15bb16340204adb8f2a203c1294ad98bb21c4a56bc06309452b3e1db8391159e128456ac79f10c92b4e2fd85f50c76057a568c79f159f21c42604ab98006054455c4acd8cc2199c0f4843700692b0e2ee8ac912da107c3338a690e6a2b0a565cac514d52b265278ac78e6e29a2562c73514d12b0e5358ac18d921b1c02047b78f6e2afe01387898f121eaa3c1c78300052af62ee841f0cc92aee0018ab9804e1e0c47187a8956f23e440c4ab58f6a238c42f4ab39152180a558c41d155f163428b4aad848a0c1416f4aab87822aa620c8388954f05dc0bc8aa5800600e43c388e70f6d2a8e3db803895431e5c4774a9f87020dfc32f4a9d80ea12da54dc28b0e352a6603a8268952f2a5454b828f0516056c4d64a9784fa099454ac28505162722549c0f301b5) (q (ReplayFast.packedGroup 6 0x25f46528559009e0134015873712f225a42c0896d19da32e44ae894b09ea34843a582e705ea254403a8245019e12dc13582ad07560582690c4f500a6013401586690cd625c42ea83ab096e17ec20480750c7a057a32bc9831a2633fc290803d007600ac32b85af0eb21d543b3876f0b2225fc4ac850f0a220a2c38d88d70f2a23ac690873912aa091417287131a5717740e14d2193062564015802912a20c6c17a8b658e961ce4334897912aa197c38882de8caf148467f89651a262d944ac898300a60144695897f1a361c2c38b88d70f2a23ac69082e705ea0bb439b895112aa25e44b482450a22195c1714d2b9a3634aa696c921111d34ae02980510e1a189c320863f12ea25344ae8173050e0edc3af8607063a34a64578799103e09ca5b2c98316ca349e19e8d258e7225525b2c98300a2013c1bc837704fa0b9c69088e916ca1e7c4bf8819056a0adc3af894d12961adc04589751a4705cc13b4d2180a6014468e874a96cb09f45b24d1f9a361d7a68ec6690e16346e35889789a3325b4676895c96cb2d944754d1791f2231268ac6d30cbd33fe67f8d139306344639a89869a1f013c026827d050a0a444a8894b09be343603a80ce9a172e644484d098c5e2532683c4af0801341618e82729a070c743af4c978762325a67dc05b19f51e6e3cd88969a031a5c3af4cff805200b42c2858b0aa533f615e8075058533ee1c584b699f3053c2f24cf789d62dba67ac32b0ea533ce313870c99e319a42f14cef8c062c644324b2b965600e2676ccdf19d72f7438b4ce980a601341e5862d09ce101a673c4e70e5d3396034825499c719144a68ce182e6181266fc47b0b45207646d881c99bb23f4456c8db1159336e0a7825116a22c5a66cc2850e35335e0348caa99ab176432f4cd385461c6a652cca5005a00a42ab857d0aa9329601e8cd3194a165a669c02d0052155c2c0855499a303942d24ccf82ee1812666c3b7199711ec26088710f3e223c2d1479b99021e6c4674cc987622b42663c02b02bd331643c88991041304625088679822219a661c5dd12f132962d68ca49983329c4a54cbf85221c6a652c96112ca32944bf80990ab2148465f894b0522328438d4cbf809e013406680c704fa016c6554cb98546048c38d85a517bb2f7446c4ca5805a00a465285af0aad3296652872c996f1cd44c14ca5813225944b085590a42013c026827d196e16bc65c8951194a252c06382b900b62534394896112ca32fc4b8814f187f095461f8814997f18e4310895d12ea0edc492c925094532966528cb984fa0ac415782ab129625344ac808b098621c443b879f0f321fdc43288af0e5232e44ae8017197a2ba44b84cbd8c4218cc4ba897d02e632ee10f81949973014c026862d12ea05cc250860707160ec42004cb7805a00a42ab4cb58116048c2618cb390e21e7c44785a49963248446a4ca199422352657c79f10e232b62ac8ca699572d9c2514ca98cca25e2653c08b09852f565ea8878994b2b944a84ca390ca32860458c9f8f3e21c42614c9d811601a42618c95992a094a64dc21f0dc532662c085cc992f1a5c3014c9592422032649c3b1080532462ac8c8f8d2e1d72646c2af0e55322e08c85a89913305c2f24c8795f6179241ec123163d1e763ce883c990b25b4641c47b0dc1320623d86e698ff09f438d4c7d83120d4263dc38f0bc5062e0c580a698f3022c63bc31f04e931d6290838b097131ce0b9860698e300a403d826c98df206447c87cc98db24b4484804300be019c55d4b45968a1f42635c4e709ba25741c8896098d313141ed80a698cf047403280a48f0f239c3c34c658d2e1b74602876498c704843dbc7b70071318604584c498bf014c028802d00561adc349870898bb07440e5835898b7022c13b4c59876e11ec37088c5156723e45594c5782360ca41ab4c55855e06d2629c0690949314614b8c4f85d209423d4c7a9004d31362ac85cc9897053c58b4c49867a0dda623c069094531161c885e28f0b2d742f147838f0a1e0a621c3b70981310638b806911be30fe5af84a2987b01a41294c3b872230e62f188a309410c565a885e486270c54017831297eb12445fa4c37887a10e42fa4bff87a62ffa61ac3d118671854618c6190d7605fa617c6bb0e1930b6015802d00a61a4c3874c2b8ba617e2614ca4d09ba28ea613c46308ae1c32612c6bd09121c32611c2b3025e0332610c4fb0b9d307e1e48614983b2b544074c1b89ea2a72599c1731665306614b871a982f2bec38b4c15846606d2609cc0f10cd30463ca88910b49303e3ca88d71535303625288670f2a302e46b871698132f0c38b4855919a2152603c8dd0e2d2ffe35c861497bf091456c4bbf8ab616925dbc3b10c392e065aa88d696df0ac43964b4f85621caa5a0c27d0e592c863588b0695ab23b43fc492791b621d2492cad50981248647c8870923f0794134491d843e065a48ccb1911391e36045878c905b1eec45f882c921b0edc30147fd8baa1c4a3c6c7fd124e0a443fe89270e3602043fe8927000e001446f879b0faa02ac083871b12322c84489800b0012001c00288d711ba237c3ca87990f36203c43388550faa095425280ab121e245c5a7891d170224ac48689210f1a2dbc3b78924921b2d045a4890d123e0a9c0ad8b8312221ce44944b818e7a24444918b7d848a) (ReplayFast.packedGroup 6 0x1d7419e87809177238c45d4dab82960bc41284da98942228c2f34da79ae61302694cd290c1136961c883e116ae12826d1c66f0bc936862b28cf49b3f1a6467a4d9d8ece1ca26cdc21f0dcd35964c18735130e35946cd465780a601341d883b70cad366e4c18d3b03121cd439c898712aa25e43b08cc30e260b5c5b84d998e1e365e33f89789143236c1c588a10bc5300602980510d5e3002483c4f3120d36565f984a090d3236c4344d9385b61c4a6c4c8db11411f4646d87d09a1f3624687897f12ca00a401684dd09c6155a6c4c9831af236246924d918ed61cb26c4cd3b0312259426683830a3e0b5c6c48d109b1f02542684d8d8eea2f4a6c5c7691a2135fe46d88529a1f25946878d12904720fc4114b4d85162d3438d4d278baa17d2687cd0f12fa346c0c489831aca1d72687cd3b1afe15044b68d0f09b6257423d898309be252c290871711b2236c44985ab024625646898d271b12349232ec65d05c936260c485ad0ec1361e01480da9aff25846878029005a260c2ab84e109ca25746bf894a9b0b0f446c1c09509ad3606360875c9aff34ec0c480290a421c5c46b897911da227c6be89710baa31044a88713048a036c5b84d7d8cd63112687c1891a1e25d41e884cc9a630e442534d0f9afa02044c18189099a1cd44c38d0f0e3223546bf88f90d2e206469887649a1f0624029804f005200b4687828b0aae25643b885ce9aff0ec45a64d7d831213426bdc31d06ad35e666187129aef11ec09185aa9aeb053c12a4d7395e621da6b8c053009a35be1ce84089adb091c3894d6b9aba20e269cc05300a219a469c87089ad309143fe4d678c42185a6b2c65b1a49241e31c89069ac72f542604d6182b62542483c053009a241a6afc6e51abb23344654d5b876e356623d83e09aaf09143894d558716354e38b8d51970212826a7c55b1999353631a8bf696b3174c0ad86250bf121b64368b5904a5352e5b384a09a932b5448689749a8f022c1448ca70656331413a4d45956e21926a1c27515ee09ca3dcc7b9007135061db84c49a7f0edc6304d3d969a1c5a5cdcb9b0e2d34ee3cf8968912f225c66f4d398d5e25e243ac89311b621d46534d37876e34d626088771a67233445786029a630c7413a4d2f8ab6329a5eec29d0e352b563608978912f2f7438f4797967609d23cac899112d196e4c18d2f0b5a0624661871305ae2b5232bc40112b916b60c4802d0052195c2d687670ed61da43b289590aa6155c4bc898303121484016802b0cb60b743888245197a254413f86690d2a0bd41d2874b11de1e5c408825304a2016c09e84b70e4217e232dc65b0caa32f438945ad831216b43ca4d2b876231ca67fc79700b62044129479f8e6e260a3cac1890eca1e544bf824512a21e7c3b8898312b20bd46978979048a254414281890a4232f4334871919832e6c3a5479f92fe06243cf8764997b107c55e82db0a3d1e7e1228951050a1c4434b8189005a00ac01485570aa625e4360841f12ea147c38c82db11aa2af43cf869511520e945ec83888caf0624016802b0052195c12282d306361dc42a98ad58a3e107c4bc4657831200ac014865706361dbc56a46578cae1db40c48ad4995f34c44c14ca58cd6178a32bc1890cae1d9c56ac7650f2b1c4c01e803b0bb617743674657860a1e040c485ad9a361d920c4c189194a16b44bf865712fa344c67f89650ab2148401e8caf0b5e1d643aa896d0b22143c28889590f2a2b54447879f10e233045b2c04f009a0ac427b8d0c95ab013c02685a30b4a11ec091895d129613cc1588d0c8f2b25644c18053009e0134015802912a20c6c17a827f15aa2d9447488eb11de1e7c3ca879710e2224440885a30b4a094c23d812300b625744a584f3080e031c1d88081098d32be67f8965031225642d6897f194a15642908cbd195e1ca265ec5210ab2329467f8965130616b44bf8d130312256432b897d007600ac56a8951197a0b9c1768955048a1cdc4b485110e2634ac1714d07827a179265ecad512a2341c4a68287043e34cc4758795106a231c1a8831d0ebe1a5c65e86e29a671d2c65ec66b197a25c256ac2f504fe341c4a6821f15aa0944406880f0f3e1e5443887f9106a06441a88d1984de130a683c63b0c5e19144b8897512ba19ac1db874b15a223a256ac14f15aa25c44ae862112ea32fe0b983b709821e6643b8799115e181a56ac62d0c7225d44b881730cd6053c3a5819115aa23aa65eccaf0e521cb45b786390c7609f44a5895d129a329c00b887b100232f2657c4f709de252c65a896c8313344c4c18d2719fe259468985ad12fe1dac32b897d00a2013c015802906f20ddc13e82ab056a0adc173831912a225344a5875f01161a5c65788e911d623bc3cf87950f2e2064463881104ee09440b9813d029e06244ba89710dc618842e986690bed32be173865712fa260c290874b0e6e19a4335897912d225c42ea850f0e260b4433245ad99fe25942d6894b181f32fc65788d48b5b341c60789590cae25f465285590a42013c02680750552033c2d684f51a31341e6838983194a34c62a08d2f8e6e25a2683c52112a2336446a879f10e2195c4be855912da33b44ae8cff12ca32942ac8053009e013426184c1194e02041d8894b09ea341c0634d21850a2542607cd21181e23aa690cd130a42260c39c89550cae))) (q (q (ReplayFast.packedGroup 6 0x319451b8339142a28b44b08e471bdd392607285aa9c8f15642c58ced1c8b149c5154e438b8a1c3a71cc707087a1c3271ac08b050609dc66284c69c632e64439485391b6214c1f24c6598ca38626eec4eb0e5931966328ddc9c5f020413b4e27825a0dda708c57d09991e1e3c38002995b32b43b04ddd92c23772706c081076213526efce31041d2ec65d8871886730ce413e82b5146e1c6446a88f910e20acc4c98e111c32377c70647898442009c3c488069c1b32b43b24e0b946a1dbc70c484591a62112701c0270f56239c40382211be707c40f78272913f1a5c371484391ce210a19cc339113e08b44b08e171be628ea44fce11113e264c045833906e60de41738305022a27341418df5146e1c7446b88d511be23b447c8899101e20643ea825104ee383409e8e0a9beb1914395489f8672384444f8211047208b451a88eb1bea380c7178a310c62389a717ca37145a1c5c46a88f910e2237446688af1196257c48b89391c5e28ec5f68bf107722bdc71a4e2f92be245c49c875f0ec21a5c2ac86e50c0a11d457b84c29beb0ce4475801f1c2225840408df3147638d427d812f019e37d41ba48eb8c8a1cc627f8730913f007c19c8e1106920b144af893906e60b9c18289cd105e28dc142871711ae237446a88ed119a23e440788af1032094409e81b5035618c43218167146228d413b8bed04e60244717482f8c8a38f2415c0f300fd141600f80c486d304541b843399c32384471c889f11d628bc116823306d2390c6328a37097a1c5c46f88990faa235447c88711032237446688af1196235c476880f1c3e27341428239146a0dbc1088349058a257c48b89390e9a1dc451c8a2d1c8a264c282808b04ee09d40fa8e471c1a047c08c8339105620bc473888b0f561ef458980390dc611343734e4782ce1d34721863d058a257c49c8e4714620f1430c4e479c8e1b94301846d0762101a723ce2d0c02044c2634e45939a18f44b0801f018a016c12a813d036206141cf83c500fe100c30a803108ba1262721c7110baa070c16e48eb913e08e451a822d0422319451b871711d63862720c01f09fe033270ecbed1c1309bc3a948eb91ba23344658961147219ac37186970eca2b74704489f9c22227c31e8e1f139a23ac173836b1c3938fe5c4827691d7227c70f89cd0c7a38444af891712c20dc408a8c65146e0a1438b88d711aa237c47688f91132203c40c87d51c1a06d40d9813d02b2059c128825504ee03ac045808f132601bc09487c7006a234c21187ad004e0bec51c489f9c2228bc475889f05ce0c141b589cd1c3b28e471f8a371bca1c5c46b88d511da23e4407881904a2387409e8167036a09dc00f808b132538fe3b58e14913f28bc4758e1106e204546328a370e2e237c44c87d51c1a06d409e889f1c31389e4b08041079228cc2ec86c30c29227e46b88ed113e1dbc7138a3498cb1dac70c48eb87ae257c48b89610c8a190c51b8a350e2e235c476889f11d6203c63282e7060a0c241b58307139a28e46f280350cd6094c12884230bc61d2c0a880ed1c4b009c3d688d3108a0e52632ce110c8a28dc38b88df11321f543218a350c6228c41eb8371022a38346328e25147531961b881150ee228e46328a2c9c1b005400f899301160a440544c6591ae23b444f866b0bca04f42f188d911b6224c46e88cd1196257c48b89610356383434b8c650eca1b9c2ac84790b4a0e5429b8527108a28ac4698add0f5a080c01382dd02a209144e64e3d89fe1cba71dc6c10ec938e670884bd0131389651b86990e2e38947064e378d2e1d9271aca37145a159464f87169c67059c13b4e31837e28ca717c6051c5b1a6c34e882d807220b419c4e2b886e1a42714c64509ce1cc255acab50071389e2f28e258cd628e2711c3c309a5388612282dc9c3b0b9c1b48e1c9c3f056c5c14e119c22386270ec2511c3704f40d64e199476385e39a8a389c2b1cd451d4e13878613326eecddd0ebd38465148e111471383646b88dd11da233444f88cb115e17943718605027a3832708c9610e6e28cc5158ac11c1f162c3b24e0d8422382e0b381aa9c131cdc5154e078f9a02a26ffc3b11bfd381607881329c07007c09784fb019938061c58dff88da10026fec63b0e55345e37088a99a2e22a26fdc64519cd37e632287309bef19143974df5860a0c2403f4df38ebe1d8423480409be3233434b88af0c1137be6ee87649bdb15942614c9f993e23526f5cb99118d37a61d485f49bcf0b9416e80f51599379613e8285139a378e1828370980726c40be8a310e3e237446688af02ce300c5f68a3a980726c40be8a310e3e236446d889311ba2334457816718062fbc5144de180721ed43d04c03841608243b28585145a162c515855919be149c51c468f8d16300a346c68d00661a3a6efc9611bbb2b04519484991c621226edc3b70e2e32c42634dd98ac616a46ebc4490981375638c8b4b9696181a6e9c9f305da282a6e8c43d0929373e1438dcd863e09ca6e5c6411919372639f8a549b8f0f642d14d2982e634a26e2c6bf06821d7a61ccc39072228826e1c20902fd37062738bc49b7f18cc2fe4dbd89ba12d26dbc14f1b6e33e26ddc6b1146536e65f581928f6b238c3da4db796a209426dac3b7123136ce52c84f31431246630189190bc536c620f865e9b5f0a2c13a4dad8eca) (ReplayFast.packedGroup 6 0x356083805701c603523e5c7cb0f713afe0928ebd8f221f8a75dc00310993ae62978eb78726128275ac8dd175f05cc5d74eb3945a3ac6515855b145130fe0348c3e9d5f3abc150829713513abe4d6829b13913ab638d8eab851e0a144d448e785d2239a2b7ceab1d5a293c2b78a3e9d5b157c2b28a3c9d5729ac526855b14b93aa60dd86629d4f12dc752c37d09a53a8e22d8465080d3a8623c84750f6d3a7e261808b133d3a7604584c69d370a4414789889d330a9400b81969d2f29ac2938a5c9d2b1eac32f4e93807e1184748c66710fe0702747c6290c293a3639c89f29d17119423083889d13116c24d4e879342366c4c44e858e6e2952735ce6b1501399e2ea8e531ccd3a0e23d801707c93a064e28c7314fd39fe23485949cfb11a42cb4e7b8dda1bd432f4e798e7239de39a89fa9ceb130c739ccc504ed39c61ce84009cdf176c30a4025809a0092736c28705122622735c66b14dd39a64bf80349ccf0e94732c41f1cc712e4730ca930a39397e04589969cbb12dc08084b09ca706242a38e529cb71cdc72cc73913d5395e1bf83a11cab197c43f86949ca7143c2a4887f006930d63d4810707b923e627988ed8c5a1cba473c29311cb053c12848e3863e0a1c1a848d38baa0e9445fc41f07112266279888b8c721cba43fc65f03ba199a43ec123053e0d6243cc1d902bd217618f828702e609cc42dcbc106a120fe1438173032a329c00d4831829a1792412c5db1869006e022801a8033011400c401d808a007200dc00d003500660068018803b003400e40279062009a001c8310005202e418880a8fdf20c43f747f590621fd23d3c8310f4d00e644580388f1f222c3c747af917e1eba3c8c8bf0f211e2e469878a8fdb234c3f647cb91a61f2a3e3c8d30f8d1e9646987a48e83239c3a047f191ce21fa3f5c8e710b51f9e47387ea8f8b239c3e247e591c61fc23ebc8ed10f91f0647688248f6723e43d9413b907e04ea02cc83f00b11ef641f87d68f77226443c474191ca1d0222ac85d08a904ee3f3813a8f671f9409d40598f82016201cc7bd00711ebe3dd8038804f1ecc01347ad8f5a009a3c8c7af004d000e3c880028f1f1e3c001478b8f16000a716c6991c592bde0078af69c9f004455347b58baa1ed2633c29518cd30b60288c2c91d70ae44754e418c762e8270fc2b91c81024e0078092844b01241124b0b8bb22c2a111c049044504960238124824f011c093406f800e01ba110c0490441054e004815282ab00240aa417b802205ea1ddc01307750efe00983be877b004c1de439780160e5a1cac00b072911f6025847c8037001400d4019800a0062240c04b090111fe025847e803b001400e406d800e01b2705c2ab170538161538e1e9ba3014c6e84c018c3e300224dc0530935125602984948933014c24c449780a6125a11ec051047908ee028823a84830144120424380a2090a098c04f026104de02781368267013c099423f80a208fa09ac04f026937be0278e049bcb18ec3974ddf82ae070a656c123052a0d4a632c1030aae00cc18d4c05803e0332601c48308012c4e20e865e958311a422d870c91b71c1c22e870e91b310742ec86c30cbd233620e846a86730ce419e8e1891970a0c57548af86fa1862438c01f019d20b60b383b10c3120660ac81b49023196428e480f91b620423eac0f106e91ed6342865f086617d23d5c6810d0600d21eec7b500710ce670b8a3b1806319451b8ac105660a9c4c989cd17ba235447c8871067228b46dd8cad14510ce66328a370672285451d8ac10566264c15389cd17ba237c44c87d511aa23e4438881911b2236c44988dd119a22bc46588d711da203c13e8c031a0225840118349058a061c4af89390f5628d411c8b131452022c13a827703ea059c41683dd05ce094409e81af0c56377a1eec377022a1d84054855907ba131a589c7611b8a2dda3d5c9930692257c48b847b0dc21b940e78df30442201c47387ab1472392c5894ac19806319451b83391c9e2734142871911ae235447688f9101e20646028a2d1b7628a46f2822d12c228cc0208ac10b0e1d8a6f2c96106e60de4173812f04a2264c011813d011638cc0d54dbb8b0a1d82602cc65146e393c4e682850e32236446d8893180630143348de5146a08e41bc81151b761d8c385855908da16a26f2c339142a319451b8c031c1628e460286691c9e2734142871911ae23b440782e704a204f41838961061200d42cc88dd119a22bc6f7866b145228bc5198de50baa197c21985fa9c170dcc1ba8211047204547058a34980b0ce450a8c65146e393c4e682850e32236446d889311ba23344658c03180a28d45198e518d621d7a602c47b19021b84108869706f21d8c08a8c049c9f319451b8c03067228544b0830506e60dd41088239045a045451a80411c1628b42c387609c1711ec38b88dd11b2233446d88cb11261b942d486970ab21d8a601cc031c150e661cc83e69c9b07e40fb82729c97019417e8252905b392c2b385631059392e2d484c702320ecc4164c039472300c70a47b1804e222c3d84e4798122322601cc65146e0ce450a8771147228b438b88dd119a22bc6f78a291806379634b8a330d82377e4868a309807319451b8339142a1c5c46c88db112611ec0c389610eca156467685a90a4e04545158add045a37946018dde9bdf)) (q (ReplayFast.packedGroup 6 0x128a841c0ef01d6128a840c2171c9a1b8a83fc33d0ee241f62c08760a0f7156c66f507980c6094a83bc1bf0cc141d61958272a0e7053c643cc870e3141c6271906f8eee2f4a836c857107541ae0d881b503fa08fa834c4eb20cf0ae43965065843e0642831c17303214186584875ca0bf0bd466d48e585ea239282ec099018d416e1db8c7291c7087c4715059863a2baa82bc135019d41560b38e349dd30e447748cdea0a7048c4338c46a0a321cc6534da98722053c6d4504f863a4136360875ea097048c824c2f50b56342c3a55047867a1dac3b04b5b96b61282822c3931575410e3618e90a08319dc81fc2f70e9540f63438685006940ee03a8266a07300c401786928f331e64262503782e6022c1db801718c221dc43d8bad0f7a208c0ca80a9069a09e281ac63f081140ce1dc8aa4a0632d54252502f81b21472816c06910da1292815c8ef1b12178a814c5631d39409e04589a695b72b6c40d502594260c7c4fd502385be076c172502199f236dc0b9889d05ea2c6455b860504ee09cc0878e2ca03f0bb4760501d8dc2406e5a38718a033056c2fb5011829e40427f6cfed0bc5405e64d9015979a231a08ec2f9023a0d62809c2751fee0ca41ee50119b121792807cfdb0a8240367b78bb4a0171ce456189ec9573052455c4f0d8bb23c327fcc013157e3fe2804c4d90961401e177852d1e6140161548b82a007163c3658764a0031dac6ee4fff8ee236ea7fec05f1ff714c46554ff9889e044c5514ff784ea07d413b4ff580ba094a7f9c63d1fe3007c2024e918e223a427f7c6af0c2d3fb61c584b09fd70e2c7d14fe9846e1c2a57cc06917ba2be41294fe797aa130a7f2c0630f153f8e3bb80e29fc302a47efc7bd10f53f7633586e08cf31ec433c4c3d852a30f27edc541096915de3df85769fb3172c2e8845b092d3c9e27c8f269faf35743704fd5829e064a7e9c04b00921b92797c04f00a6343c2e6496f9e5e053c4b74fd1871a0f827e6cfcd009e014c0c485d09f9f231c3704fcd809e014c2e74fcb8026003c2624fc987ba1e8400d4fc7804e218a7b6c5d31ed93f1627685411ea93f0e313872e9f2711ec66f8ef90b5214dc7c94fc1871612827dfc1f303ee06527decabf0cda1b9a7ddc29f02460d5a7dcc66f0dc53ede0b686049f073e0c3304fb590622afa7d9c5191f633dbc25c40d78c46035a7d7c7a50f593eb61ac889b8f3a226a7cccf9907c13eae2d1810b0b553ea623c842d0dc13cae09e8f2a9f4f048407685a49f4b0eac7d04fa380b612e27d0c4db09612b7e09e8ade9f3f137c25a4f739ee6049a445c4ff11153e7633886e09f370a6461e4ea19542094a45bc04b1d4119e645b86789f3324844274f35852a3cd27cbc4eb0e5d23b627f88ec9f2b11ec3724edf85d23b7a7c9c1190f6d3e4622c84989f1f0ec41c44f8d81b614727c5c4f31ea93e2633f85f49f0f1f1c0374f8590f219927c1c8790bed3e06299806b09453dfe08382749d7b16942d18107024a11e475e4f7d85d232b27bdc47b19be03a42d44bb782ce2eda7bcc01707c53dde7b7851c9eeb04947b9c7af0fc53dc62d484270b493dbe0798078877f005c1df83e49d93004c0068ec9126d3db63118be49ed73c2c551409395ae024a7b4c141154906360c686089ecf00641f24f658d423b3a7b1c67710612dee0b98b7a9ec310c424a4f1b85da048c1a94e4592a20102354c71b11be1e5446e8bad11ae2d542988aa307ba00e479f8abf100a23040008671085210b411286a90b56129c77e8f1a821b14c472240d78ba62fda02bc10d00ae035a7afc47107660f927aec1130ac62a8a440c53d0f222202592cb2504a53d6e14189889df314d477c4f5980aa130a7abc4710b511e3600380050f1a029a7aac3ab09613d4e0a08aba9ea30e942584f4f821216927a6c1251bb13cf679e82c51cf13d2e3968f498c72140a7a3c45109813d161ee8aa31e1632ac25083930f5201843c34f438c522f927a0c05504e93cfe5518f0b1956017c3c34f3d8e7a2a4279dcf0b188d3ce63fc81909e6f006c0c94f3585d23c8a799c4ff1e4d3cc643684a29e5f011402481969e5b07cc0fb81908f971ee45518f0b0f16018c655409384ea39343e580929e570e2c2fd4f2989ce3b1a793c6390e51377615b8ddc9e4b139c2044f2380d232b45eb82529e43046c1a94f1f80d6094a78ec01703293c6e05081949e33175434385fa9e2f005c1f34f158cda11e43704f13829e17aa788c06f0f8e1ee2787c9cb19be276a786c6af0c293c2e299852f157d2e265c488e69e132d6c2534f0781022c42782c67b004e22e2781ceaf0e313c0626e87289dff053c67dcbcd17a2179c67d82549dfb05c40b68aa49df7137c2584ef988ee168a77bc5f90bea079c0af4ef5986e1252779c21f06a13bc610f887c9ddf087c3724eed8b463bae540847b14413b7631086331dba11ec53d4ee9967a1282664c71b19922352773c38b027a30aa772c0690a46128a771c4710f6d3b8631985f69dbf087c14983509dbb188431c8a1e9db70adc3994ed9866a09d276bc5d30c42185276ac21f19013b4e1d283889da3174c2fa4ecf842a1b92766c29b0e353b2e313872a81c713dc0714ec988f60f92763c62d0e513b1602580470b513b0e27f872c92d325a40204ec1843e2172001c3970006211a071c2b70e59) (ReplayFast.packedGroup 6 0x193a8cbc983007600f436091970eb9365e8f0879f1f9a13ec4ae8d1b1b2d47864c18053009e14848d585cc9b2f0144029870b0cd230ec679cd9712e1326602980510d6e33ca3cfccb7130e1e7c4c1803b007a359464c9194a3bf18843955185876e2b444274f478f2622342bc47bf88a63d1a3cfd1df1296260c2cc892d00861e7c39a89870ee21da44ac897f0546334c46a8ab71242022c6538ff715d6448408987bf2309247600b829f1239477e6878965130600ec01e873712d225e42be91d09b0f330c28c8713048a361a8eec13d0325476e38991d9848a34928ebc07b04d547564ac87711a21474e122826a8897112c22986e0a3a3107c28b51cf803a02aa8e6c21f06b1472e5ea8c42a3930cac57551c780d2252a8e2cab715d5470e1c891bca383021c08c80a8a37f073c1a851bd8e2e2bec2f351bb88f625728dcc5a106b146de17e8b72a36b06140d551b38e2e25fa861d0c30e2d46c617a8252a35f03947e3cfc708fd46b6430847ea35700ec01e85310a5a25b42c08968a35319ac8d3cc170bc546362ac855b2319469639281b2a3471c9439081b4a02b11ec1c886e1202a178a8d0c5311875347602980511a39467e1c084b0a33b0bd41284c4980a2013c6244ce392ea1b5c15582af12b225343258c9b1152338a8cdcbcd10e53cbe4b285851e5d46661bc833d0631465e2c091958e6e25a28c9ccab00b641720b4c21502d20652350c3370d421d4a8c8c38b0be930064be8c0112f1463e04c80cca31b145c4b4518b80ea12d28c4c40706fa10226f1c051009e378a8c3c6850746197c2338388a2b318948ac4315829e0c544734f3791aa2adc13b808f011609cc08788dd15e62eb430283b71c9a40cc1ee81430f423cda8c2c7510af119e65cc8b550a62128456b806b0cf21d2a8bfc26904ca03fc8bf5183848a09948c0c30b061a00d28bfc1e9006945f63c988c2a2f70d043648764a2f306fc16e820d0cc145de15782b1004145d618480d9020945ce10f8719168e1b8a8b8c4dd096145be2218103006945b6122903aa2d703c406e5169892613b42e351678c5645960be861698f719d463d51638d9a0cfc3af51618ed62e8a8afc095166945765088dcd13f1456e2ec82451d2210dc1bf83830c2a18740bf8b5922b318ac34a515789261de42e845eb801600242f5515597a22e645aa829705ea449456b8b7322023c7c33cc1d3157210b433c515380ee03728a8c06b22962cf4251514f929601028a6c27f04e5449e23c852f224d452e09085330b49452607f8078a28b4514139827502e6022c4ce51479352275c4ed89c91d82271a8a2cae71485321645588ad179a23242f1839112c243fc642514380a201340d787270355450610e87b698970544625513b871612e4091871b11be2f1c89d425980d2048c12c80ab1e761e8c00e4c9980a6013c64c4e698a3a062428f4ca987060df41d88599031200f42ac83c507a225742c889650a3a361c16982db05ae260c3888e690cd232a2734c2450b320144027802b005200b48a0897d08f6332c2988961097212c403c84f7017e39a41b88a950f02340480e5141961625e289fc10301ee0b82810c281204144ae388912aa27b0a140458e4b194e09d47fb90a704ee3fe43008fa8a277016c88c513989ea01e289bc4f5018d44d60ec81c0a26703e41bb513181fa04ca897c28516e544b62ec912b8d8218726a3c5651a8d44a62ba832f0ea5449e2b285a2a24b0bd43a54ab987262ae2891c1310b994486262844f09853cb60b88f2d0c09447e04484c302160292626c4c3189a029288ec14d02862aea88dc14904a9446604580a4a22f18fc886511589f23b1a5aec06916b9444e3208732a22316e4200510f8bb21b1483b4c4b85f62dca375c6eb0b992d761c88b5d1895443627c872884b30bc40a88258a2170edc884c55b0981086610c814d0321441e6ae8c9aa20b0dd41b887010ef5440e09180a4a2031d0c6a950ff89de1da439650fd8ab6130a87dc76b0e5543e629884a0a1ef145c87ac4690cbd43ce363858d0ec943c63b286ed0ec143be45486e4a1d707d487550ed82720942875c1ef06a112062248480a1d32d5457450e791ae43965e68d7c989b045462650e3863a0d4a870c76717b5437e3b98bdaa1bb087c7ca50db826a031a86cc0812189435e1a082dca1ab0bc412881cb06a1434e0be861aa1a31ac43c050cf89be12da866c62b0c2d31f67d7801884e309fc47788f5101e20743ce825118fa09c2865c1bf0ccd43261068344a18f09fc194809104e93d4e0a58f529e3f0bcc78f50c5822a031a861ccb118854306103875ea17f15643ae50bd8c5e1cba85dc2f500d214c47984f578ac63d5a634c069205a094c406881512422f1c634486d80d221b462350b98e5a1ca431d82baa16f19ac3a550b5814e31bc13b50b382e60edc71a50b184ee42be55b888ea15b1dd431f8732a15705fc30b50a982fe1872853c71b214b32c42624301860220a63c88828a1472bdc26150a1904609da84fc35f0b9542761dc86029e9f159c7a7509b8122130a84ccab704ed0bfe3c8882905fd401e0349006a12f05cc1478bb0a12b0c1416e509389be0252848c2010479423e18e908d8ab21d9257cc29d15f12fee34f8bfaa1171a7c2b98752a1130d5c0738350a10f109421384a0a10b420c1a980e901ca)))) (q (q (ReplayFast.packedGroup 6 0x2564334876f0e15480e49680431212021c0418aa49f6b0d544b6871d11ae2f3449680431212046408f8fb51545167e0458e9d0b3e02a245ec97902ce330c8fc861d117a19a48f0c3830cbd22f665b898723d225741aa896d12fa11ec0b38cc323f218741d8916123c225fc38c88d5124217fc80e81f7117a0464684902924030f444b251ff82721792684c92d008647b245eccb706aa25b48f4895d12fa11ec6848893119247844bf81671986261c8fc861d0762458438c88dd10aa40740fb883707c20e3c45e895911ae2f342ef86170ca2014402685a90ab21d743b283611a0e06aa8fec35512da24b40218087013e16a422591eda2fa1ab245ec6e7130e17fc1aa896d00862424091821d0b5216ac2ac844b0eca1ab418e88bd23da0d4a8f0c97d1a1223248f491f912f247f48f08982a3fb32dc4c381671986185c317894d06aa25b44ae847b0c3a366c4ac876b0eba32a45ba4d0986aa25b48f4895d08f6059c6618cb7130e47e430e83b10c2e45846bf8bc307ca1c6400b8d0912fd47e665b8ad5130d47a66618cb7130e059c8b091e923f2208441187bb11c21c644bf862d23f618628f4ccb7130e330c0b3808b23d147e665b898722c247e28fdc3b1079613144b2516185120a341488959129a45844bf51f982ce47e28f4c965079647a28fcc275063a330c65b898723f225fc3168ad50c2d47e66618cb7130e1c6446a892112f21b043b2861d0ab20ec41e58e9d12c92cd6040808b166a25925bfcb7f04ed47de00b829f0246087c23d85a9112622543fd8d7f1aba065c78b85e1190147d627b8fc2a3e70e4c6a951f1839e07541ac51ef885e10a42d551ed81de2afa8f2c29521754786335897d0c4e34e28c9c2a10e31362e33787a89a930a1c0b986051166208c83a4cc99e161e8a657c62f2369303e2b28aeb198a3a721aac983181e0d546c5897e86ab344c0278caf00a60d544b08d4912ba13b42e48559181e1dc48f0895923ca3324029835512c235244ae84ed009a39c282cc0e906a53f3639c89829ddf016c129807512a135264c18d2506aa25847e684f11296303c2d99193196e261c3b4897f23ca478438b88d5156e23745798eef20b235243b24fcd996e261c607876d195e014c02785c90eaa3f344bc51e586aa2584027804d04fa0a8c14b894b12a213c46864eef92f23bbc60789830eda34428d5c8bb0f513bbe34b91930692303c77789870ed225fc38b8d7911ae2f448d551e186aa25844b284d923c947560898e4ea357260c1a48caf06aa2584661803b007a09147228a9505ea395c7d182529ddf1a5c6078caf06aa2584661874d0efa13bc7775193930647546074fcd995e0d544b08cc31ddf12c472bc3a51cad303e1aa89611f9a13644b284ef12fe13c44a58053009e32bc60785cc995f0d5465789609b2f0a14722435593060d546884c138a720e34250479f809e0134014807f019d0d563cf809b1306330c6cb876d0ee21da44be895912fe4784609853b0a5a14e48d5871711aa238455b89210f3a464c4ba8eef0986131489083b106aa044c8f4816723d70a2c13c43558e9a16648f3857915aa22143b2831d06a93bbe8c989751b2e260c3cf91e10ed225fc3b6897d009e304c29080532356172427d895d0e2e23843ce88d51242235c5e6852d0a7214ec3b889590e9a026c2cc8cc30086242477786970f7e1d9418e809123ce0d54442857909820ec430a91eb0f221f8c093828b06ad47ae17b8673188a0d444b882a10c4a25321aac9830b32010c48487dd0f52049c17b8354a3cf24b402189092283085c8a04eefa32625d46cb89830f3e47843b4897f0eda25f40278c130a42014c8d585c909f6257438b88e10f3a235449088dd10aa357429685390a761dc44ac874d013616640218909232e1ea43d68791110a1e943f18eef09820ecc04891e6a3d32b5430e51e7930616644968043024e0f7410b8ad50dc61d943a4831d06a93bbe08884bf0af211cc1f28eef0031465e339821d0dc5464e6cb89830f3e47843b4897f0eda25f40278c130a42014c8d585c909f6257438b88d512422374579852d0e9a16641db8c43098a0444301892d00861efc34e8f469827365c3cf91e10ed225fc3b88959182612f4027804d0516464a609c79f23c2304c1c58d970ed225fc3b889590eda25f404d89830b32010c48485b309f625741c683910e2e25e44b888d711aa23845aa8ab712421e74251919712ea1b043b2831d051642148f3894d043e0d441ab82f505ee1eb43c887c70fc601b4093810b1eb1479e661803b007a18945ac86171c8a059c8a651e192ca13948f24c139b2e1da44bf877112b2304c25051979b2e1da44bf879f0716465c8f291e10e2d4796029804f12ca343c2c285c8a3c3235449088d716aa013c02686570946131402d8081018d465e6cb876912fe1e7c021890909ca13ec38b896512ba235c46e88d5076e2d54579892109821314251811100aa2cbc797ce4f0c0d365e3cf809b125a013c026804312123f3479784fd09f625fc4ae91e11b2e25f46a9871712f20e2c1c888d711ba23544b88b551aba21545798ab71242128c02d919712ea0edc62184c50102044402a80c523ca1a5c3048ccf02e6393c3c184730f423d9a8f2c27d12fa15644ba8cc3125a010c4848763063a478c334844b1a85478e2fa85fb034a) (q (ReplayFast.packedGroup 6 0x3fd26b7c983196e261c63589590b5a25f43b78ce99a4a0c146244ce3877240a2635ccb7130e16b44be898312f20d544b681231986010c01d8909007a338c38991d91c8a053c0a88149052a0bd46b785350a6e2afc4038ce9106e203c6354d6f85ea0d544b686b1224a23cc47a87950f3a0d4c18e908d0b49338e2d6897d196e261c4bc86b1198600ec01586690cc2338c4a88b75048a0702671c5ad12fa32dc4c389831a3a1d9c4bf835512da1c5c470879d11ae2f4415186750cee048c0218909029e0bd47258ce299d30d4c1ac81f10445338e1a98359157e07c44038222990b1ac4638c76f18db0cf43af4c2d996e261c2ef805300a21c343588c2c95ab0a8c42ec067195516b62cf8975130619ac2f1838b177204f41aa896d0dae330c029804d15aa16b44ac87811aca1c4c42e894d166a12c44b091a112ba19142044b3580a201348d1485d829e087c4a8824512aa0bb442e45ad95aa260c33585e3177232dc4c3803b007a1dac4bf871711ae2e6459a874b0e6e1ce44bc82e703a225a44aa833d0b5a31b42c591d098db013c0288cb7130e0cf41b8859f12ea25fc38b88d512422adc46e8d5d11ae2f441c586d70bbe014c0268965117a31b432484031a7e2572636c35512da010c01d8909007a0a9c89e8e44966b2b5465b89870ed625fc4c1866b0bc60e2c1aa896d013600ec01e85210a62149c4b089690972016c59a829119092cd6014858b1b0e01e256ac9830cd6178c1c5835512da32dc4c3803b007a2cd44bf871711ae2e6456a8c6d12b20a4463885210a62149c4b089690972016c642858b1b0d32161aa896d0e2e237c5e388d51242259404580a50b3a329a638c66b196e31c44c34c6d966a25fc1aa896d13061c5c470879d11be1e5446a8ab711ba357446b8b990cd6178c5dc892d0086242409182a318ba31b44ae8c85197242dc2d5844b05f2420445b84790f5204448094c8585460e2c1aa896d0a4214c44b08fa122762592636c35512da1c5c46f87950cd632dc4c3847b1932407256ac35512da260c38b88d717a22e643358bb9007600f4722829d1896052456a91250a6a31aa56ac03d007639144c1859f12ea1c5c46b8b9917a20a74725866b19f2312c46e8d5d0bc632dc4c3895918da2b542158c718e721d2c4aa82e718912b564c1871711ae2f4414e8e4b189619ac2f180431212009c4238c7115aa0e52638c9830cd6167c4ba8cf906aa25b438b88d717a20a7472589090086312c55f87a3003a1ea446f8bc7125a1a7434d91c107b931b6335835512da010c4848c7b08f6320455f901d100e2fce34e8220966b260c33585e3177204f404d803b007a35945f98e4519f2253459a8ce898d724b40218909052a0bd47fa8e4b15752fce65b89870b3e25d44c1866b0bc60e2c5dc813d06aa25b42ef8053009a35bc4ac8123190a253410f8f6302862fcc0b98fb512ba31ac204840119c60ec434b86070ebe22cc18e879d1f7531ae1c5859f12ea014c0268c6b0e4e2594201808b07621e625f9c6d70b3e026c2ef835512da1cac396864b09e6258463883930a620b9c63684a317e642da642ccb7130e0d544b68051009a0abc0d5872b0e5a059c3228c6b12ba259423d83b70c0e22c46428795193135be09e8e0b1a4933a6028804d005206bc8a1864512ba0e444b0807909692cd62cf803b03092b562cf897506aa25b438b88dd15e618146ae8c450dc21b8c23a81ef06aa25b438b88d717a201a488d88df178e2d544968043121233e42f281511e763cfc3d18119239d22f61d8835512da00ec01e896509820e0c8c6459f93060d544b688bd12fe167c4ae8ad50c622534152862912fa1c6446b8b55166a25844968043121214c433590f9072632247fe8cab00ce447256ac59f12ba32dc4c38ad51add22f665b898715aa167c4ae862d1986185465b89870b3e25746748965117a45840458277198a47ea6b7ccc31a730f1430a4b35996e261c69c897f0b3e257445e9161166a2cee59d82769a73167c4ae8053009a18b462fc4f31add167e45e85df196e261c015802d0b3e25f462f897f1a7225647da894d0c5e1a544bc8cc30d82197c1c186149f6b0d544b6812308f6010c484829f002e087c8fb81950ffe2eb43fd8bc710ae20e446480ab1e2e0f9443e8fbb0dce1b94075838f03aa07e47fc4d3998be25fc69c8cb7130e1dac82689789a7332dc4c3833d1a133f344aa4d058d2e34143b24c99992216a262fc59f12fa260c335835512da11ec65b898722c21c6c46e8d5d203a1b9c0f9859f12fa19ac1aa896d08f622f42ff8cb7130e458438d88dd11aa237c42a8ab7178e1e5462f91fd04ed317e1aa896d07ca11448e08d088b3f32dc4c3809b0bbe014c028804d007600ac35b8c9912fe167c3b7895905461c7c46b8bcd1f6a2534315870918be34e42f2813d036a0afc8ad8ad8a3d331742f24fb58b3e32dc4c38c9912fe1dbc4ac82a30e3e23745d68983117a005c0c9814f12a21ce44aa8bdf12f1167e65b8987193225fc35b8cc300a6014401d870d0c56253485483b1002e0a941aa896d0e3a237446a88df10aa24845e383e50b3e480264cc767193122f665b898722c20d544b691e912ba059c661805300a247e430e8617076222f43158627129a25fc0b5816f002e1c7446e88df10aa2f1c1f2847108ee480c05481231f6a) (ReplayFast.packedGroup 6 0x35740c18971198600ec01e871302fe185c30e861f0c460ec439c874712fa25744aa847b19020f94122818f225e391232bc18312e20d544b6802b005a1a5c36086b70d2225f406b91bb203916b61aa896d00760cf40bf8765195244aa0fac94d030625c4661803b03ea195c4ba86210b5a0ec40bf86188b5b25340fa865712ea060c4b88c01129a07d432b8975030625c4310835512da241c4ae85ad1296005c661803b08f60f946bf88c90dc21a5c855465789ba25941aa896d030625c4483895d0b5a252c00b83b70cae25f423d885316c9195e0c18971120e257426e8965076e16b44a5805300a218cc32b89590eea1cac386827d0d2e05cc0458609214222ca32bc18312e218cc483895d0b5a252c6b2805300a2195c4c387671b31195e1aa896d053e048c1db80170aca2b443e6884f01563fac1f141f5830625c44a681f51a1225d4657835512da060c4b8890712ba16b44a580171aca11ec5b28d7f1e2e0f941c5865722e225925b2c35512da11ec44988c91b3632043708959042a086c5b24d098c421cba5b2c69706aa25b4496804312121a6434d89871f261dac85f41f5929a16b44a5818312e2241c4ae835512da24b4021803b121200f413e8b650c661884391897d12ea11ec0fa89590556391465b889311923204370821504361a5c34c869b1f2642fc4c34cb782e60d544b6847b002e1fec40e8d7f032a064c13b83e5042a05041da920283eb0d544b6847b002e010c48481f496cb09f41aa896d030625c4483895d129a16b44a58017008624245b2897d08f632dc4ac81f58246087c6cd88c9119e23443fd8d7f0f2a1e740ca81971e2e0f942d585a906b20d5c08e81f503a210ac7fc4cb79a221dac39445ad830625c427b85ad195f25f43198b659b3a344259ac7751db516b601e803b16ca391427b818312e2241c4ae8d6506aa25b4027804d08f616b44ac8829056e261c06680810e5e18844ba86990dc2232440e82811a4520a63b580e28b5b0bd41498d9b1192203c77784b4830735e40c182451a11167e27580988307060c65b89871306167c3b3876b12fa256433588288b3f260c0c1859f129632dc4c385ad1052256415b8fb4905300f401d8e450bbe00ac13f82f502ca20a46db894c9053060c2cf894b00a2013401d82b9195e06d2181c8290605060e0c1897f0b3e252c1aa803b007a260c59a86d70cd61e046928e451f9a09f4159907312993f3601e803b1a4a39140c18355166a1b5c3c089830cd625fc2cf8cb7130e25b4028804f009a010c4848d09067a0dc417391b311ae23545e68b9917a22adc3a585e50a6214d429b813d029e05443c8894d0f9206ac0b3828504ee094c02a806e9a4b060c1aa8b350dae1e044c1859f129632dc4c382a91a4a378e19e8de29e770e4409e84a719d3016c1364b35830625f44c18b35198600ec01e873712f225a420f8e7a966b2cd465b898700a601443348d1b0e112cd64bf8cb7130e060c3b789590e2e235c5e88b99179a167c4a5835512da0a2c674874b0a4214c42f1896107162cd2674ccb7130e060c3b7895912fe0a2c38b88d7198600ec17a895119d225347fe89750d6e42aa674cbcd0b3e252c028804d055a341c0da418392fe32dc4c389831e7633a44ac8fcd129a0a8438f8cb7130e23544908ab71f9a2534150803b007a3ff44ba873712f225a40c18ffa9ffb05cc6ea83b102e62374579860508a2235455b8cb7130e24b4021803b121200f439b8f3704ee25a44b2808116853fee66186c10c3a1d741d885590b1613044b2418382ce060c82782729f9b0a2c38f88d711aa2f3455b859f12960ab41aa896d0b5a0144027804d0bca04f40d5816704ee0204062805b00ea3fec4b04f3b86aa25b44c185ad0b3e252c49680430076242401e8e45050a3cec4ac82f50e2e235c46a8bcd17322f4455b89210bca44940a885210a6214d429b87a90f22178c12989610f920e2c02d806f0966015426f89652242404a79dccb7130e00f401d8e45050a260c2cf894b1f6a0acc4a68f3b16c53ed6028804f005600a48cc837a9e772f342d68cf89a3b2d542504cb18e2e32c487e4c6b850a41ca59aceef0971167e4c18cc3007600f439c89550e26091472282830b3d16b665b89870cd634744be459f807a00ec7228c6b196e261c1aa896d0b3e25d42d68aed11ba260c38b897f1aca2cd4453879d102e22744968043121231244ac812305ea42ec65683591fea09441298961063a07c4194814900b636f43af89650d2e40cc5594c6b807a00ec7228cb7130e167c4ba85ad15da23744c1871712fe2cd44968051009e010c015802906360c64162833d12f20de43af86b1056a25f44a68c2d8cd6408259ac5ad15da23744538817196e261c1aa896d007600f44c1871712fe35943b3876b12fa25643358c2d1c8a0a5417a8db721760944129894d12c204f402d8b35096930b666191da8b5b32dc4c3835512da16b44be8983185a31ac3b3876f12fe256438b82a311c21e7479d89551e7f0c7c78d4f3b996e261c61685ad12fa31ac3b7876712fe330c79d8d5712a13cee4ac89831adf0bd48974c6b996e261c68e85e4985b260c2d6897d196e261c49680430076242401e8c6b12b21dbc6168d6f1c8a053c0a88149129a1904321897f12ba1c5c14e8c7b11ae2f4472587390f5225543c18c4905ce))) (q (q (ReplayFast.packedGroup 6 0xac360866110f22b7e6b481c092a3060c4b88cc311c50b460c189711986238c4a8871507ae193c0c1897102b63484014896512ea25440c189710e2a0f5c327815b034a04f41688987007a00ec722871711ae2f44028804f225e0b9c4c18b1d05ea25544ac833d06e12546014896512ea0edc0c189710c6e2534147878f8e3e05cc5a542d186aa25b42b291ca8053060c4b8802912fa18cc31b897f129a0a3c014897d030625c4319897f0c3e25d431b894d05a2254456f81730f1e020459d478f830625c4661878f0bf6013c026871304be096c0624adf830625c4661878f0bf604f44bf894b002e2cca168c029030625c44be863312fe1c7446b8bd10f1e12f46878cc305a225842fd8adf09710b460c1897112fa18cc4bf861f12ea1c7446a8ab70c6e25340b98273063a0b444ac8d130ede347a3c7c18319e50b460c1897112fa18cc4bf861f12ea1c7446a8ab70c6e25340b98273063a235c83a89871a360d544b6849d125a010c48487650b16260c08691548053060c4b882d112fe18ec3108029112623243c788bd030625c4661802b15a52e7e00b8b9f19c91e3e4ba894d06aa25b425e8d0f22e225840c1897108f6330c4968043121205cc3c7894b051a005c4c1802d0ce219cc298866919be16ac2fd810b023e04f455f81930ffe215c1f283b515461a747674c498d3a3daa3c7c18312e2330c027804d056213ac067878f12b2366c33485fb16cb097c389478fa002344a014c2d112fe060c4b8862112ea18ec4a688ad005205cc143828d12b2252c8008bed130d00a6168897f030625c431d8621097a343c8b88029103a1fec0c189710c4225d431d894d198605cc3c7894b002e064c09e88e38bf622f64c1866900591e3e0c189710c762534310897502e6013c02682b109d6167e71780cc805320744ba894d009e013401d8029007a39141408173196e09dc4a5808109d601fc06342d19812344c1aa896d08f6167c16889591192224c38a86d7097a343c4c187810ce225e43c78cdf0b5214c409189611df6252a3c7c4bd1a1e00ec01e85590eba1a5c372878f23a225a23c7c35512da149c2ae85610b5604848f342d18b3e19a44bc83d713061b5c0c1897119860144027803b005617ec39a89870f1e19840e0833d0ffa0b441228371034a21e23c7ccc3030625c42fd813d0e2a0144027803b007a1b0432791e302b639147da875706e20b9c897459f805a260a237c72b0ed634420fac63316590626147894c805b35e40c4896106aa25b4298802d0052155c661803b007a07d44bf91d91c8a0a1438d88d711aa2d5449087370e6a25a44c384a112f2107c28b838b0712162c45e427180d20a0c12941f5a3b207d2112c2ed11c507d60fa894d06aa25b40c489610a62060c4b88cc3007600f47228cc704e2252c034846f0b3e17e41c58f09198607d4663818312e22534138894b0312258401e803b1c8a11bc2cf85f906aa25b414c90bb00d214c449689091f36196c17d814102fe311c432886b10de2adc5d687bd073e0df44ae8619002e25d4053817301062d9413981950f1e07c440482248b3f060c4b886330c7218844be895d16ca25d2237c35512da14c44348c4684e300f401d8e45031225841aa896d0a6211bc4ac912511de21a4407827088df0adc2cf4271831200a403f81f5198e00f401d8e45129a25841aa896d0a6200b42ab818312e2330c027804d0502167c15b895905ea44946d58f1f04a2094c0a0806304e2031c3938fc10bf109c6479879506aa25b4496804312120204059809904e20c9c19487870f062a8c3d4846f0b460d544b6803b007a15642ae84cd12d22f761c185168b3f00a403f804f009a167a0fac18912c20d5401680290aae07d232dc28319c9167e3cf859f018907d601e803b0cb639141aa896d0a62060c4b88cc30e6a1cdc39c898712f225a44aa841f1cd2145c16d85590b16199c4b2875515ca37f415c894a8313060c4b8802903ea06244bf8d650cb62f7403c8ca897bb060c4b88b618c76300232dc18312e218ec028804d18a9195e03a84ad855a09a20c4c18903ea060c4b88cc300a2013401d8029074a12b425e8d0f096212e426f807902b61c4c12e91b4895b060c4b883a50e2a07d41aa8cc3095a12c425c865702b601d42fc863d0a0d195e0c18971074a12b425c84b1031200ec014803d00f213d41ea897911a64652256c18312e20e940fa8cc3095a18f42fc8d7109ea252c6b0865717ba23ba32bc5210e6a449439c874b130e25644aa82e70cb63122256cd3b0312060c4b8803d07aa234c4bc418983ea060c4b88cc3007600f468883a516b23914256897f16c2062438982470cae196c3ae4b6192fe00f401d818312e22d647228cc30c4a17e409e84b900b62d8232bc2850cad2f765e18bdc98ab056c62a4caf854e09925b0c28516c112b60c189711aca12b4654c3a5097112b60c18971005232a427b84ad16b201e2654c18312e218940148d0916a60ae403c4c0189ee2b4615c872e90a70cac8a645ad98b6252a0fac1f512fe16b44ba894d051e1c6446e8af3030625c401d803d0e6e31cc4bc89690762234a2d6c1f512fe25340c18971007600f4147871911ae2e6439a89870cae214c3a5873912f225543fe85ad048a256417a8e4490a707d44bf835512da25341478735130e195c38c88dd10aa) (ReplayFast.packedGroup 6 0x22c43dd856518853f0615a877522253ed6317861681a72afc3c3806101a601627d2c6cd0ec93e6e1c883e09f3303641714f93878e13327bac73513bd3dae34e89069e7f11d43704f0982e605dc0a94efd85ee08741a84efb91c21e7446b8b9905f241643a54eef8f5242041ee4ed3825e173a767c6bd0eb93b36321870e9d7b0ae44384e9388ae3d82734c4970b8d16e601485b9025a1eac3854e57823622da6f1c4e3099936ae1c889189b331ce44e34d73856e0ad44c589a902e6329c6b986049b2f00a431f849309f242b415b82b50042361e81a837d080d35e61c88db498ef09fc63b4d7193ea27bc4d589f112a624cc6164d6593de053c4d54d619392271c17691469ab3147c28b8d5181ee036a69dc02f0aad34964fa866b13dd348e01490610ec134864e4898b138e347e1448f3e9a370e446ac4d138e6e27448928a029a230434516852d149d343e09e8167042206b245ec5671179336664e851f0a2e03dc661c43b0aad327622b8431093131361bf851f0a2e03dc21f8556983f01a414a910297c31ac45424b5b8b1e2b6e363875c95731b243af4987876e0e4423d89839f32310a4bfc20d0d9d25f613f808b00d2048c5758c6f014925e6045806905062bac40d882116aa2f1c3dd84a30a4231324bacadb15d525c63648a8492db07fc0d949658ed21d724b0c13d1771257617a866b052636da4acc01f03692556105803c8cf3093c33c440f8bba103a4a8c2892391154601480f30069153e2a780310aa119e60038678929b3b1475e494b80124472496c009157124261439036920f004c81948bd80223bf2207c40f230d1e7e1418c9c8d53011c7ba45ad8702395a2cfc2931b55129e2348e9286ab1aec8b341838bae3b4a029c203038101461c583fe8083307c01ec029008100ee0148be0805b14c46a5402b952237b4525402980560d24029802912ba060c4b88cc3005a18e431e86350c4625fc4a68eaf12fa25d410f871911ba2eb445e8173032204f42fd838b07560fe401d402d805a260a01dc02b007a00ec0298e4504fe25fc4b0871b11ae0d2415e90310f3e471a027c0a5009b1ef4437402d805600f401d80531c8a060c4b8835512da330c01682f50cd2167c2fb85f512c2010e09e838b0a622d6c65b402b807a00ec0298e450056010c141894a808700ac13e818312e200a44ae8043111625fa015c04d008625fc4c18053030625c4014895d0c72330c015802d0cd2057c2fb404d830625c4014895d008625fc483896112b20ad40288639009a06d409e803d0076014c722835512da222c4c1894b0a6230fa021c02912ba060c4b88043129a18f40278961117a167a027c959008625344c1835512da060c4b8802912ba18f401e803b00a63914028804f009a00b429886690b5a235c46a8b5517a22adc35484a712960acc0da81b3027a059c12a805b1c5e1412253c03d0076014c722818312e201a467284a7027a0e2c2fe46a9807a00ec0298d968b5b00f401d805319b23912021c04313060d544b6802d0cd2167c4b08531030625c466185f50716354401e803b00a63b34722459f805225740c1897119862fda021c043130506262b184c08087060c4b8802912ba18d44be803d0076014c722829b0c4625d438c88d5156e05cc13b8273021e24b40218739031111be1d584b8831338b484b405380a625fc237818908de09f4014895d030625c4028804d02b618f40da446f830625c4014895d12aa25642cf8639055611bc4c1459f92aa25640c1897100522574027804d12fe254431e86350c4625344be89750e3e235455b85ad1a1e25844c181730d52252c27482a90b3d1aa638f88df0f2a425c016867306aa25b4298892d0086242434d869d0db2168c2d5810b023e1aa22d6c9651a221a5c4aa895912a225fc0c189710052257438f88d5130e188c4ba8979198622f43308ab70c7a25340b98d13055216b2689c03b0056378c0e04d1192a225fc0c189710052257431189750c7a425c4a64987830625c4014895d0c4618d431e894d12fe25d44be898716cf1a6484b495192fe260c5b389509a1f12f4687802912ba060c7d2897099e70cd41394ca380b6099a4aac98300a625fc0c189710052257438d88d711c22d543ce89510c7a18d44a6897d044a25541228d7892a300b4334802912ba060c4b88cc30bea33cc1d5896080a7060c4b8802912ba3594483863912c2014c4b28d111116252c4c18951194633ca688c18312e200a44ae86391986260c01686690bee096c6bc4053830625c4014895d0c72014c02684e7073e1022679c18312e20d544b68cc3005a14c433491910941331e17a8cb784fe0942631c32b02e645325b2c79519bd00a645e8029198600ec015803d12f235944c1837f0e2619940e082db0a3a46525a5c11b18c52cee2988d5296670a1412948e386fe145a168c017053e065a0c6cb4f0a0500a6014818312e2330c45e85f48053060c4b8802912ca0b444bf8d650c6618ec310897d129a25d41db88e3117a25440c684c095bf2d9425c418d830625c401d802b10ee2484579818d15be25e24a8c35512da00ec01e85590ab6361c4b448e385a225fc0c189711986238c0c189710c76331a0c6c35512da0edc23d884f07ca231466189790cc21a5c0c686e485a3060c4b882d10c4a25442f889791a26060c4b88cc30076)) (q (ReplayFast.packedGroup 6 0xe042535033841a3aa4819530b85ae1c4a984ca8f260f4bcc38c530594f21a6454052ff944226f453c8a4525fe267a981c53114654c0626b84cd09d6025284fc361213d4bfe1db8f78a5fb1e3448552fb9e7a27ea97cc03f06854bde964837f25320d04557803ca5eb0f442694d659aca271a979c28513c14bc639c89f4a5df0fdc21c8494a5db058c0f552eb92424b0651092c114f142a631790a8a5d33c7c78247978f2e2a3a473c9f913be284447389c2a5cf0fdc21c83aea5cb00c40198316a5c7281c17a89d4a5c329ec4df8a23134242cc52352df8efe1cb2735ce6b15094b769078718a5b727148c98a129f1b00c47c652d99cf21cf44fc52d78f021d7296ac20d040a1982969c9c5151e278414d89c514fe2dec54752d18ef21c2a967c719151d4b3673c92cb9e7a27e25f7ca4d14fe2fbc51343f987f212d2964ce8d15094b1e06580cd01f201fa962c9f5141a276c5328f3513414a565428a3314c614c494a5187a30e26da961cf3d13e54a969528a4c87d30fe41f484cca583310c522529da53a28ba95fc5e713b24af60a789bca5770d841ae870aa5730aa481d52b78e6a2a1295ac76d0b8d4ace5478b3b952228ec59d8a6aa55f4abc4f052b18e6a29f2957ca8f138a29dc0a791bca55b0abc132482794ea25144c08a7d1386209c4ef52ab9522292c2b28a68a55326144a389c514ee29fc61689e0a54f0edc51052a594d6289c51d8a7f0a623332951ca7b076e288a950ca6b21f228ea94fcbc30e2e2a0a94ec53114bd4a6e39a8a8ea5332a1494bc735150d4a566a98a82a5270a5c5bd5291979a4a3e2f18a6ea51b09147b7528b82e6316a944ce4f04e54a1e01a84171d294a1612286610d021eac7ccd1471f314a0e1048344a50329f42968a52a4ff033c6f28024a4fb053c1498192a4f71de476952798afa293293bc33106662a8a93ac15b054e09b2939c1190b4a04440544f378cd63222595c17311ba2bcc302845111aa2adc79b827704e639341dd810f165549c61bf851ca4df12e402d8b24a4db1c2c38281fb03ae18dc11d526b8736100c2188388a43b00d490c921c9843124c61052698e2209a2933c5d30c2a1874312817ea0370a8410f901aa4cb055c1364c7d8242048c63e526389be462a930c8050441497e07286a8a4bb01d48674e579cae0d5a80dd01b1901496e30e861b0ba6194292cc5d30c4a185a779c2a11de547e61bf84029173174c8fc467d804e22e433e52578ba6188c7f55255934a2a247418a689f27136c7c9525382660de2928c4b71cba01e2913c03d079a489a866c6b72199493e17a8352a49b005c1cc524b87a21872924c13306ed491e0ff870aa48b11a4921c20d007949062ed861ca47f1b14361803ca47b1c3438281e3047548ee3f687aca473107c81a523781f604c291ac7a1003948ce3c0876089030f8c24083e6847f06cc0d881df047d48c6363876497930a9400b871f1792029a917c1df0479152e278854b096948b636586cd007948ae0128501019548a601280cca44f2ddc26b5225878e1352911c2b3025e0322910cae5011633943cf85310a6614bc60f81510601487e0fe823c9fa3421c7e850a5a14a1c5a90ec07104cd486e38086f503d54866188830f0069485e28c851701b2105c01a5215969e2dbc27f864a97af0d445eb8250a4271dd46e0521189ba1332907c2910516263a906c99f0546282a905c1310ba14826279863f1b39481e62b88b69f77087c7dd52058d922912901c5910ec94806366875ea3fb28f439b8a4aa3f70c241838034a3f3188c02051e78e6e28f28dfc26519fa09aa0eac1d5237d05ae143816b20e9478e16c8ffaa3b7142472d516f94ce148c52c4029805245ba8bbc02922ed45fe014917ea30700a48c1503d805240f274ac0291d292dde0148b768d1f00a43474de78052379a3d5c0290f552c360148b0c960b00a45824b0f80522c3a010c0290041008e0148022961300a45844035805200d2566c0291599476612882550bce03ac21687aca39f05442f281d504a1472e52d91c98e762a428e3c0290a92151c01a51c180ea46ee07e84b4a36b07940b251b3852a3fd28d1c1e704d52b760148adca333167c55f51958882110c25c51918052056c80c85f9088245fa8c6ca8b065628328c3c17314c146062e585cf0876125a8b3c5851b7645863ae820d0685451e0149180a287040c18b513d83d2079c136513b894616947ac80e5013a049403687c50fbd3f1e2d18fa71f8d44ae26684d709d20252375c6e90dd544760ad8268a237118c6ac511386820b741038764a2070cac19a8a111c1627e26dccdb90bcd0ed61da847107c9209e1408173029e179c44e88a716322adc40088170c0a181c13982771e5a0644128825508a2043c0e6834b01d60f7441350bf8e2242ee30c8e6f1f7b082c0bf454b8052152c2a680349797087c7dd89a505620d441738981128a24a40b98fbd13f20914132813d179606427decc5706a2422413982eb103e357457986070c0a114434e88b71f7a2a8a66ec75319ba1812850d059211b2a44830c73714b9416639a873b14b5413e54490378e6a2a2a81ac6650cbe081c0e04fb9843a3ee2819cffb0cc540c618f90218516350a800c6b10cc63ff63af8ffb840a07027fcc9f50e7e295a7f5c02907563d542fa85f91cba110c0f380349f9b) (ReplayFast.packedGroup 6 0x27646638a0aa84f0dfc28e80d9283615641c09411237a40cca0e858d0b161dac3af803d285e480434b94270c8a291453c92a71a69509ea1381630c960e6c9e65303a606298aa17c245060a0aaca15542d86fe0e04a089033237a41f494c4f139e2627629b8c1b90c961c4c169937103d608040fe861c9e273c4c4de542b85ba07ec1b9542994de28844de89d914662d744cf54278be60e8c9e6d1fb279a00d2a0dc37f07025044a0d92c8a84b16343af94238d7e00f2a0dc37f070246f4a0d858d2843502401e541fa7324a628dec37f237a145a9c2c1eb24361c0c2e64c5b98b6264a8ded1bd06fe0e04a0892c8a52b27340a789b0a37b0dfc1c0941106fa50742c68581007a507c8de9385073a191c9c38650a37b0dfc28e80d907025044a0e858b0b02163401e941f06fa40cc1c586bf237a187410192950c562e741bf851d01b20e8401a941705ce451c95e5417a82e486a8ded41f0ab20e041c59423237a04f4a10839b280d508601a81b9045650840f55423a83e1afc1c0839d0742193401a8227280250861698712a83f0e2c1d29294a83b0dfc1c0941ba8224a62a0cd14705b9505e9b882dca79b06e49e65401837250040f5541585160a3c4d6541388b611a43855411a1ee503e9cc803ca81b29e45438a21148a298c982940b9f9a2432a04c7671b89364e6c986649ca31d9c728465d8e22145432e54079506501638b92eba5d6235299ac6bf0ede4cd2219c5170a3210cc06c8034a8070a0400b808b16fd4ffe23284690c394bfe53793ff0bc52d5e97f8b5727554af654189d914de4af48975401833a083a9ffc8a516be4eaa9bad3751385013e045804ea64f4f9451a532591ba2bcc5108a79121a29128e6ca81141647344de52b9848a0c1495c529d9cd629bc2f18aed11e22a143a59303158546f694e85e7237a4c9451b8a8d0a62299a94eca75253a4c9a8ebc05b181940161228305200a475a9fec5ed0e254ad62c092b4a7f71ac494346d38cbe4e6436953f9807e165a9fbce6109694fd653e8a89138628449f9c6991a914fc667089a89d83282c53c8ec1137934569cc90f71a2935c639c8d71138d4fbe5088dcf27db0c7c143881d106e2f2a9f5c9b9203e281a970d2e113b54cf639c933ca7d30c7c50453b193ca27e44f689f113ce27d49d889e8a7cf21ac42a873927c14e869d08a4aa6774cec50853e5951214c453253e384d60994158807aa0fb1da483e4dcf82e6373a9f0ca7d14962a245348d5b14494f7e39c89ab212e27c2192c9e5064a27f29eec4f1231503a60748358a7b715f428b4cafa43232ba9ecc05b04d54f5e42b88cea7ab27e44f6853113cd4f4e4f8832514114f4642a8f16a79f1cf44f3526da4da1982882c73d0e6a27e20d4d10503520dda87bc41d21ed4f3611481eaa1eb107487a53cb9cf24aaa9e4c9e1052e284a9e3c9e7278b1ce451c53c381ea036a9e0c41d0afe145a9dfc9ff142243e450253bd963224329ddc023057e06aa9dcca43194e267274fce9f14894ede37281cf0dc14ed64c989b11de227fa9d9c90d14494ec623d83b721f22d5c1f053af8e7227a29d6c8551ab52cde59b890e8fab03d43ea53ab950a298c87c8a32a75328c45148c43142944ce07f9132a74f3b144b553a58e7227b29d1c73913cd4e8651f8531145148ee91d8152a73f30340768d52a73b329c4d3539b863e27fa9ccc65f040e19929cbc73d13dd4e569c8869927271cf44fa53918e7a27c29c7ca950e314e363648ea896672ccc4ea538b8e961ce469253899c76176446c904d0eaa44b4330820300794e1e366817d0c394e16735838b06fe145c2c08a8325ee1c5c46b8bcd150a178c94e538382ae09929c0c22d06e54dfe19589e2a6fb1c5c46a892126f61ce44f289e9188627c29bdca4b14fa310c5125379866a27e29bbc9f9064a28429bac14f13bd4cd6118870aa63327e454689c314220a3c18f93349a4334844e95033a0664c641c0837f25324d9e9b59366a6e74d9490842cd86820cf41665371848a058a9b7d36b0eae11aa9b6c20503fe07aa98cc38106fe199496a8a9f05b24c6428f536b86822b729b4c1bd0cc94d9e985851e994b29dc5458ca515214d962c4803ca6c7162c9af8b090eb94d8652589df11962692948d29111ad0b3612082cd0e254d7e2c584cca63f091498f42cd85aa0b340f5535d8a1e197c23486d2a6b74ccc546535997823eea6b0cd6113bd2f4e3b58bd2a6af143c3ad865ea68f1ce49a35355851e2dea9a9c41f1aa14d462a28034a69f0404081826aa69b486493a534b841a1d729a4c0db0a3d4d1e6a989e6a68b0d7c1b085cea68314841c592f79506354c5194ed38ee23b4a819d2c925ee4d04287903315ba0d1a9a1ce7713f14d0699192f6a67f1b1c01e533d9422277c99dc2e926554ce639c8d70a66f3abc7368a0ea66b29f45468b7b13854cce39c89f6a6631ce44f7532fa432099a923c20d248d4aee95d8266a65b1dd47f4532b93f2284453e8a891d82270a994c03f068d4c9e5178d5314e54c964528aed16be237438b84a1146d4c8e1bf8d519aa2147a990ca391aa62a3298fd14704d54c76413931b8e6a4c369548a8aa5ef4c3497b837f0a2e491498b531988d200f298bc66305b2147298acab100794c3698692f6a6272a3c988c73515194c3e39c8a90a61b0dfc819803d0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x367c50854878e32235c5cc852126a25204a42ca91142644944f054818e6a29f45128a8914d21a64a405483860e077416e548188f64072a3fd4590cfe4a62a3ec37306ee04a4160545b80e20b0aa09d1c70a31501e87886350b161564a034bb3944a28542988a1a8c6f355c0cf85fb176618dc0af863728b2077ca3c947b21e2504c3aa945aa8f70d0401e547988322abaa09d0f1282651de6e2803ca8e316347675033a8e20b7a5d9d459033e17ec5d98d57206551d651283b7149540ce31b90330eb20d04389803d28e70b5c20c851e9767067c2fd8d570c6e51645d9815f0c6e51640ef8d3b20660d0401e86bd08321c2c22c8182a06740cca38c51121e12ece2c0935103be43c41a08bb3007951be43c8660a8b7057c0ef887928b551b696a803ca8b34a64a2c819f28d71754a34c41f0712197ca33c4670da551968e384b8a8c70f0c1c454618a32145c06c84130069517e8e39139897244e4258545da6a20ff2a2dc181041e00f21fec5cd07fa172aa2cd2990baa515ea269077007940ce43c903302bd4876154921ca8ab44fc2ab50778d6a41da9a8c54326a1514e39a8a24a8a31ad401e544f8706135aa26c41d0d66197aa25c5410961512615289a4a88f12c425c80750a0d510e2a3931ea873408c8e347b3828205b43d95427883200f269dc0331a754dc65dd82e3040a070a949cfe9006946f653e89c3151a284494989de8637079418d50a983720f3401e503383ca0b820cfd347206646f421f8b570a920dfc0cf851f2152036a9a0c62f0c5a18843689426a1534d1c81991bd087e2d5c310862d07020dfc0cf851f238e0df431786271b264dc4854803d0d964a62819d033268e067c9a087650d96507e7d2803ca837289c5358f9515154d06966837f268246f48e38381283d4d1ea0d819f20664d1ca1c907d189950e6a1c941b237a0dfc0cf8c4d0a3e151406d5347a83646f4290838b28864d1aa22c6bf0ec5510ea0d9341a37a10fc1c0837f033e31342a2803526d24d02a1cd1bd087e506c1c0837f033e31342a29438a88303dc28f543f866a409294fd29f11dd4d1e9909347266550f6516847b14294c169828a86a877451c12293e2a873507c01a543782e626c2953d2a70c11506e0cf91bd0a92506ca1b54258e7227c2a0dd425033e0e941be9211283640cc3b2869721e20e741c5837f0702147c6c98e6b14de288453c8db5148950de1bf9348a85b06f455e5419a63e09140ec9418a84b0e94a1290332836067c8785425873a191aa0fd3692531506e8de91c725320e041bf936925994e260de8163046e47ec0f54b578c4218b41d745f38c6618fc1d745ed83b619920cfc19f237a1444287843f20660e2ca1285f30afa162c2c493890bda18e4322862d070200f436992c30aae03f4081913f16ae07eca1e45eda71217cc2c4858b033e50948de850f087e0ebc2f6862128594ff657a8dcea71346f40cf85f30b16143c1be8381283e4dca9aed1fb05c1357e23d821f1abe2252815ca2114c6333453c4f1393ca27b466689f08be74d742c69033033e41f4a1291bd0a22143c21f838b1e26155c01780fd020617cc1c083af0c8a18b401e909127324b245abc2c505be091494e882713b20bd450545f3a37a10fc819819f26ba41f47898557020604042c6850f071617b42f986210c7618e49fe803d273240ac123826d05622d5a815c02501fa040489f820701321d7c39080c716ad3c4e9ae858d06fa40cc0cf907d284a46f428885590a420e2c2548549095e0e94815862d0c5e4e241c08025007a50c438986cd0ed6187409a82030132031c78992c8a0a347dc4d24f139cd6091417082e728363c4c828541b914a2bb43ca88f10e9650fa828ca751482266c3a58b9920a140aea12935d074a46f48e384af033e163481985110a1e14841c5941b07020e7401e87130c964e3412382af02ae40ac136541ba0461c449b4838b007a06e4170902b85ce39ac5428a6f20561d2a9aed425033e46f421f943728724fe4a0d8381075e18b49ae9298a83750e49fc837d284a067c1c0943b2882506c8545441a8720e0487a8596a87f29a45128cdf151150f61bb872306e150eea1c839d284a39f454f940ca87346f42878381283e4bfaa1bd1bd0a1e17b4a1b8e7d0cbe4a62a1bc19f0c4217b4a1291bd0a1e15fca16c6d3253150960cf9033285a1d9ca12542da53246f40cf8633087e18fc1d791c7285a2af2a1ac20704061872a18c58d240200f2a07c0c70585067e0cf940f268246f20cfd40f25920e941ce940f07020df40cf86470ca24a64977d38715b9067e8de84a9281e0df40cf935f2531067e81991bd0a22471c8118245074a150425785490952503c2ac94310b1a2b7497786bf266a08ac0dc8135041e0b8417392bd033e068454180cf28671c5c46a89211d3d50c694c940f870246f428790f5281d50b60de92cca37b0dfc8de8516a84f42a4325541d89ee462a8dec37f070250448de92c8a1231dac1bb90910ebd506e23486d0a5ff15fc01e51bda85a0dfc28e80d928360e04a0891bd2066509c09a941d0b1a162c01e9431286639ac1c592fea8670e2c2f9839f0c4218ec1d193fd004a00d416982db03d608043af87210e46463c5ab543187020df41c583a5073a0e847358713006a091416982db26e2089c0f5813d150a29bc2f188a7102e) (q (ReplayFast.packedGroup 6 0x28cc1c8853b15f22afc3d18861003212029a7c0f10a310696080934f034a099a674c13d19d148e62ee923896f31de45bc549d8bba107c1c48c971d29518e2ee841f10fd515e39c89e4a8a329d4a24ca25188a28e29c4c5dd28ad473e06c851e9f3309147cc8034916b124445a4e0d861608d4706509da6a2485a706c1bd02ae07aa4b7c5a3157e1124430896e81df03bc9884d498bba36c257dc027157e218c57d4c8b8d46427257dcaa308fe322a4b7caa308fe046c2d340ef835203bca4b4575a38e485a0b6c5dd083e518a077d29902da03bc34187ab035219340ea8f3d238e19a4181832e87f32bec790432f938e31ac4d5430381b22ed20ead1c728ca01dc1fc40efa5624a640b68d49033e0cbc0d4864d0e9e1b5c077834925b21cf439a89291302270c0ea89df26ea0a6c635871911ae2f345e885e7239e0954128842d01d60c020eacc1b28920c0a077c735158a24a44c089c31422464c46e8af31c1a03bc4ef937512dd03be4e18a11232623843ce88df0f2a0a844c08945125209242ba8c1b134a32e40918f7106a603bc0ea4d49833e06a49a3864c865f06a4326929902da1d3c19792b08e9f1a0420b848f074e151c222432fa53205b42ac832f0d06471ca098551182e3c8425c432f83524a640b692d90e6a1d3c4e18d4914220cbc976c6b328a10cbe8fd8559065e4e2490b8237037a4bb29c4d389238d5256023804906ad2a4e28c8a930971512e1ab9147048a0c74a4c432f8ab2451c12291d1238e06f4197866299d715048e8416d82da4ac24b7cc6b0542464c46b8bcd17a209442cf85e705e610b478245738892180a197c51305c505b60d494970ae605b4197896f19d64e9a4b7c1a90c9a1cd438b828f11ba2bcc4a2892907ae16e65958c72860725bc18e8b7a83ab235447b873d11c21e743a981d50d460c0a197c28f253206a432684931e8a512c2bf9495065e16e2949c7ab252525be90c824512de2ab22dcd2d90e6a284401e877923f61ad4118833b0b720ddaa4ac73513010cbe36b8e1706921c6446e8af32936235c5e68bf9065d512e0d4871911ba2eb494c864d293a525438c88dd15e6124c7a2873528962842a51d147048a526616f896f85ba03644b754959c2e1c641a488dd15e6526c46b8bcd17f2124c7a286d7065f1cd419789df0aea2dea8f7c8df0f2a235c5e6812323de16ac21285e282db05b49584f458d02067c45a4831a5d22afa0b6c16d0ae71cd44e1416d8e2e15cca4c81a90c9a0a3c0b641cf88fe16aa0b6c8dd11ae2f345d683d70e6a260451c8a6902da20c40a681cf20c522fe04080a48cf7177445f416d91ba2bcc706949b11ae2f345fc8b550aca15a42b58f4502da1ee22b9c7170352193424994990ab24a6446b88dd179a2eb45798f210cf622d4a4a87351c1a512c5088575054215caa25d44b29431a5c6704e0d82e21a943024575863a4ddc122914705ba0b7c0de81610aa209aa2b9c8dd15e6526c46b8bcd17f223843ce8b550ab207547068a4b0ae628e452593210aea42143db41d591c21e7446b8bcd03a94c8651c83932642527e21785e2a92b124ca4e82a1054a255ca4a8948a93b012402281730329512e249877928961a0c7f4544b806a04b4a2e496f837a00d245ac681082e150c222467b91ba2bcca4d88d7179a2fe45d68bd10ab21b5c4b7873513be28e49ba829b116a0cbc6358f2d0bce1a5c3518a11085a512c33d85751495526e00980110c0d25be4a7829b12dd52660d494978e6a29d2a4ac4fb24f5523e20b84449c1b1384706416d965205b2a25c77909261384a4785c70d064d429a3c4ed28953c861c58cf1268d0c0e55f83031e422a8aa49c1d902c107560ea88309c1b235455b88dd15e605cc3038e0d04f13d162b58f4482db05b41dd8606a5d30e4c33a85e2a3b33c2c7f2c1210b5522d60a7829b0e32235c5e688dd15e62f446358fb7239e3f92197c14f05361c6446b8bcd0bce31ac21688dd15e62eb479688e10f3a2f448ec86a30cf60cbc0ea92e88cf70a6c1ee88b5239e19ea8ecc14f05361c6446b8bcd11ba2bcc5e88c6b1f6e167c7f2d1d91fca0952a48c0f1026145a62a09168a91f1de424984e10afa3fa49a885c6a91b1c5c46e8d5d29172a045318eeb0dc1516664d89bc835306a4a2c92fa899f15f427084cea90b175420f946923a2520628f80f7207951fe038826c9ecf1e947b34fb1a826471c7d8547d876e4292a32c07728c951660d492d8a5a7044408580a8a4f315049ee51bd851e26aa5b3c5ef268d06a6a2c85f125321a1481e81a901b209148a3934f10220b8a0d4d459253240f4343868528fe17bc0d4863d262603643348bb51d5a235c5cc852102064d443bd91bd16ce4b4c18e947d227e07ec11e4b678e6a29f44e18b67151146f6a428735237a3f5e1958a10835306a49894aa788f63f5a0d4c0d90cd249e48fd81a90a3a196420e935d0f2f0cec01e41a98c9e148407e854926a20ce43bd87170352235c46a831d06762d5455b9481130a24ac4a38a7f144e27849798a8b14d600f456b879704e633b42238111154d52260bb8aa4a9031cd4a409487850a277a93cc669152a1c6446b88d517322484a43948914fe2a445138a1313c20bd489292170ab249bc51d8531188649e456154898cd22a54a43871911aa23dc6cf8559242d367e827873514fa) (ReplayFast.packedGroup 6 0x2cbc5f989a705462b5464f84c3098202240428d19232e051c7b54d198f522afc1ee88610d3a11f480e4c9f8b320f5c28485591916071c62e811528b92b5629d8ad499171ea455f88850f4615e400e92d297e70ab427d801f17e6156426184c101020ec488880cc97e713ec15683f9230522360d4800b14ee235c5e68f21005a3d84323488795f21d1c620480b910e223455f880b084a1b845f986e691cb2784495898514264f2417a9125164a10ac076849f1101220e1538577970639e2005c1a9292e4c4c38b802d001615dc827873511aa23dc46e8af314fa4aac525869917da382464f47519e4205b22bbc1a9005a191c989871711ae2f347908c8a899f0e7492e407f89d2384a005c1a9292e4ac401681a92626191c39a800b0e2e2a2434c88dd11aa2bcc47b892117e22fb43a983b100fe3464077407f8afa1384266400b805a06a4989864711ca4c4c38b802d1c2e1cd45448699130224a400581a92626191c324850911ae237446a8bcd16aa35745798ab71e422fc45f683b1089e482c4ef84cf01de4c8425f87510b320acc09784fb003e033c200805b00fe11b425180e1276e14fe01388830a7d133e4c089450b32142425e84cf010240240bc8576a41715649054751934a0a443a8520b854e1cf44fc8f3b170523964728716a0130a1413a400b835200b432393130016525c39a871711ae23545e688f71e42322c9558d9e991705b495b400b805a1df40d493130c8e002c1fb94970e6a28444ef88e518310fde276854124f23f6c258807707ee482a005c02d00161564989871711aa23dc6cf400ba56206a4a4b9009005a06a43238e170016474495b400ba62614849a881c7256603bc38b8d5311ae237446a800b07262d546ae8af311ee128ca4d8c8b209e1cd434c8fd317da28444ef912915ae01ac3d4878302ea0f72959d3130e2e237446a8af311ee2adc827873517e228444ef83b1052e133c6cf80810ea31d4413a5009a0124b628e9c98d0e722692804c1a9005a4c4c324871711ae2d5470b9009236f474494c5009848a14842a193510946451c0ab93d89ec305b494c4f3b82ae2cae9a8946087f3150c24685c681df1cd4525402d81de2a4473c80ef035229dc1fc802d151e1c5c46b8a7f179a3c845954c7f8e163d843314b2b8c8629dc5138a8f0e2e31fc46e8af3165531fe51d839125653026979854127ba474a016c3f901de00b43218a2714fe15f45268a8f0ab2430a1fcc0ef15220fe473c48e591ae2f34790934687f306a407789c515222a3c47283f914d631fc6044d75a36e389263fcf3b14ed30260168559035203bc53b8a7f151e28ec298871711ae237c5e687951e4216945438c0913c20a6c8044c098e2e237c3ca88d512422adc46e8af311ae2d5460480d9293930261828249069215645dd831d06760a3c0b9803d04f21624083913b14990fe647280ef035219340168a8f0afe1de4249803d046230244e28a7707f231ac4f04c09846219a454386b525a10fe62bf803d067629dc122830528560fe463f83b111ba2bcc74048e5835219341eb80ef138a2a44016855914ee29fc547892b130a1b5c5098c0925b60a8444988d711ba2f345e88af31e423d8c6ba8a6b29824abc4d38c1b11ca2782957ccb9024614d429b92af0b5153062ac892b130a28ec97485312296168c957cabf10c211fc22685729aeb2a3c96d88d714262a449a3857f007a1b5c51d8a87085e35d48a394c09aeb29dc5e889c5151e0a844a3892b130a27849579155093e35d2a60c245085e06fc1718f990a2a0364754402d81de2a440168e78a97f13d48c551d38522269a016c0ef298603bc0168a3b238e43a6a628a86805b1484077802d152206a454792f3201329dc547871711ae27848748a270c862714635814f0e8a2dca016c0ef035229dc547802d1e7729fc38b88d711ba2f345798f2116574024543402d81de530c0778a3b23a60c1454881a914ee2a3c29094bf14d61c5c46b8b55005a09f414789c50c86289c79d91c2805b03bc0d48a77151e2cac3218a27072200b2595c1a901de2a3c32683d714fe29dc38b89c511ba2bcc4a3892b130a2cac74054bfa9822a1a0e7c7a9157e0f74430811b039d474e0778a9123a652fc73c54c58d064e22a5fd4c3150e040ca5f51d3835203bc8e994c3a3a22a1a8e9ca91142629dc5478a870e72474c4fd4c0981de302454751d38a422a444a3892b130a1b5c9c486690d061eac2ba810114761c5c46b91551912278409e91d2a9831514a5fc7ab271152f62f38b51196d52ee10282dea973067c22254b7904609e22dac1b905b90fe61bb83730b6a04bc13e80210e3a0fe420054b5979a3c82754c7ab0d6a3aa2a59d1fb06760ddaa58c2a702ae06aaa57c29724dd52b63218a20a9571c5c53788d716aa52a65108ae914654c4602580470b5503be94c80ef262140be34187ab083e471c81740ef8352525c96c80ef0e6a29f438b88d711ba2f345798f212013107ca4e80d90a9214724b1c54120110116025804512c60edc1f24f45876e3a7260bd1fb293103be0779310885f12447a240ef835203bc32186d70e6a24a44c08a75144a28e460b839123861c5c0e988d716aa2ba49cf842f1e09529e0bc86049c1b1a0c70654a58616055ca24c24504c9305e60b94488aef044c2bb44818cea1d244bb89231442))) (q (q (ReplayFast.packedGroup 6 0x37143588add0eb90c4e06c8549176900b60d286f500161ac4704832f034a19a4016871711ae2f3418993d50e724c643219450865f19740d2800b0d621bd49598669005a1d3c2ac937d0c860cbc39c9318865f0cbc4f7474f91c62a4a32ec1a50f5619a401685210a920c4e32e871711ae2e645aa8bcd28a2400496893310e964d5c574824f13990696189874f06260694819800b0ede3eac35885410a92471c9498ffd0912313c9a943138016069418990330d623522189c00b262a06940058313206616348e38c4f8a1e4e3401e4313a62e06940cf8a9300160c4c358803d083a198c28f8dff21e50c4e0d291c7262e00b438b88d717a20c4c90d813d152a4d5c50889f9189e277a9abcbcd2662179439c8745225e271a90dc1bb24351976321865ca62f06948bfd42d238e40ca7fed3150b1a12527d5c03100663eaa0d2c00b0d623ff49599389034a190c38b88d51242482c80093150ab245fa98ac6b10eb94b465aa84a327453ff69c481a50c86002c38b88d5124240047fe90f10ab2162c905917fa2fe478e6218a7ca2ff310ca1250338bba107ca084ffd80161d649c48e63a6a64742704c5810eb90696005864d034a1d3c91c86b10ede3fa42448d65a5621d7a3a7cc850015069601681a50cbb4c6439c8d65138e35bc4f141a5805a069400586b10e9e478c06c865d0b1a2ea4005865d0b1a1ac43ac8e090cc21c441724e09837e00f23a7c00b0d624d44632874f28e22ea6a3d875e8e9f002c358874f0062105c9fd86630e223dac819474f801600d406c865d0eb2143ca4c87111cf5197600590f1175251ea0d2c00b285a1ac40b18313034a51c43af936d007906960058e091a7650b41898163243606ec98a41378cba43c2016c00b0d6204dc0d286f50f561a0c34085491c1a00b41c0837f1ff9069609b819f034a1d3c706c02f28c91d3e321819f00161d3c01984170a8e478c731474f806a08d470686b10e9e076c55e474f82ae07ac0dd81850e9e09ac20f8e908e9f01d401181ab04ba2dd20d2c1370c9a1d3c0d281d583aa00d20d2c00b026e067c358942d1cca06943af875d0bba4d5a0d2c00b0d6206948788d498bba394a0d2c00b0eb24d4a09bc00b1a921bd40d281369ec351c401e41a58d621d7ca3892b0826f002c7b086b11a921bd4959871711aa248446b8b99179a1a0434187ab0cd245fc321850125a20694a2892db05ce510c959920b0ebe1d747fd85590986020498b8137020a14542ee8666a62f0ab498b80caa887107c73041a58d061eac37a86b1034a1d7c3ae850f26433fec3335317834e09b2968c6b129464dac3ae517f80161ac46a486f50d0645fc96852db8e964b4e39c93d4a5a3177420f8ffd9ffa199a959c58b0eb945fe34086830f560914186816122fe516c1354fab9f5600d2958c33f0079482e9d78a4a9a93002c3588d48a3c7067c3588035082e523c98b86ff0ebd444619e87630a222ab2800d45714490696081871103493eae20b900096933b145a48f63165e3f1a7b5c75923c6147a7b0c00b1c131ac42c0876d0eb937fe16c834283df2bcc6ae869d0c0a07bc3714d1984aa17842524c9f8d3a1b647d58aa2925b018c4964bf383960942578c5e5125a178a446c7a7108d204614583291a8515e657b8bec8aef23f43a943f789ea12c20d4c6990bca22745e68b19118e180c6ff86e0805b03644088f9880174c4c38b800b035200b49898a7715162a4453f83f714d6192432385790aee27844428a3b11ae237446a8bcd15e62484790873913f64a640b6888d149923967278276911b177420f83890762130430185590d2e221e43f8574910b19ac29887171e6e235c5aa8b990946093c3a54577951629dc5489313054e3cdc09e85768af3002c1fb8a6b005a2a2c0d48a77152219ac49589852626191c1eb8a130af227849e48c19190e235c0a88bcd1732329489285310a6a14dc7124883908a0e522bcc00b07ee29ac0168a8b035229dc5488a7f2626191c32481870af2269c091871705463cdc46b88df027a2f345e38f210e7227ec4418a4d110a28ec88c805b288612e2442c71711ae2f34091866b054623843ce91e911aa248455b88dd15e635744a3892b130a14c456a92e9165e32e42b38eee91071c5c46b8bcd1732048c33582a311c21e748f488df0f2a2f1c46e8d5d125626141eb8509097a220c51d84db096e3e8402d8521015642dc8f7801d05f23eba441c2a30cd614c456a92e919721ea43d6844b110a1e942bd880b803a49ca2bcc00b07ee29ac0d48a77152200b454593130c8e192415687171e6e235c09e8bcd16aa2e647908c1b0af11df689e91c68af328ec29890b705ce2bc413643f7a6261c5c2cc802d00162a2c0d48a77152219ac53f892b130a4c4c32481870c8e142446b88dd11aa237c5e68b5517322f446ae8af312422f1c6528bb91e42223452683f713c2054447283490efa269c14e8e4b110e2cbc4058a3b0a8213b4259805b223e15e4653477d95220acc09784fb003e033c3be934714751df602d89e109461d1c9798b2487ef002c54881a914ee00b454588d7179a2ee409e86491106002c4468a4d152206a453b8a7f005a2a2c46b8bcd177204f479088e10f3a237c5e388d5124223745798d5d0b3219ac4a3892b130a4c4c32383d70c92061c509877d0e720fdc4fd8a3b25d2) (ReplayFast.packedGroup 6 0x3c0e00586c71bdf4be43b24db18886145a5a4c41d00161b1c326c5dd0cbd18de51c8c4713bd04de20e800b1562147c2a480da805b002c3268db1026e002c0168db1169200b400586371b612d265a4917b007936c6326935a9aeb1afc19f8762989f0edc5b6cdcf15ea31ca574ce5d097201cc283464d805a19344b98ae91693002ca3d940695d3002c016864d0c6f51c437a863692e719fc9c446378bae18da443c68b0d1e0364a0946ed8baa5132326c00b0c9a160401686350b161564376871711aa248496088618baa1ac433f8fab1ffa19849368fe9266a0702376c02d0dea1bb496485d51b611c0e0ae91c7288d193600590f1001600b45b392c90d6219fc2dcc5d525aa198489a85fa805b16e4016800b0c9a04de56e813715051bfe18292b9249104de09b86f51b8904de0df86bf068241dc09b86628c9b002c878800b0b720d0401e864d28e11be620e832f28822ac2378c41d110d193601685b90dea4e2454145b9805a4d6a240c5671c9d0cbe3d5944c83ab15642d141718a421472016c02d14de002c0b8876f1c1200b40ea8581065e0cf43b787630d2e29e4522871711ba2bcc240890d295a26f20eac17100160cbc19e81d50ede3824016871711be1e5446a892111ba2bcc42a88d716aa2f343b786d714f225dc4918a33148a2a14531930327563e6c97484a30722190c59789bd1ec612042ac85a5235e168a240d4a10ec5075600581710ede38240168a79148a07542c0854122d2145c510837f0e2e2374579890d0d2e1d8c19e8a9283ab00b400581710ede2a14537849d0e2e235c5e68f21090219341eb92c9067a16e418292b9155a37bc1bb86f90de21c0c11b87632222075437bc515088916e638b88d7179a26f47b1892312ee276495f829b1ae9120600581710ede00b47048a450e2e23745798a790c862884486869725920cf43b1855925d50ff64b9804512b505c600586ff02e2382401686d70e9a29bc53c89771282248c5058a33148a1c5c54288d711ba23541458bcd15e624849748b2f07fa288432185b913790ff61db890d0722311430381f70d564e7c33b91aa82e30ff437f832f001605c42c0854116da45a49ee851701b2193409885cd0dee1bbc2188763228e00d416c81572709084e048890682e3002c37f83fd1c120cbc01686d714de29e44bb89411246282c5318a45150a1c5c46b88dd11be2f345798bc70f2a3c8424083d70c86306c4de8c4f241a267c7b185670ac6048c10985210a6a14dc25c8abf00b62a8c0528171097e181a109c12311ae2f347b188e10f3a237c3ca91ef0b5611fc42f886107ba2afc109811c890329143269447238e151c0ab94a5263e09f4156805b15d10ff6005802d0dae4a4c1fe85590b024c5a1fed29300161bfc01686d70902190c78188d716920ff4290937c969312043219293005a3c0c46b86d728211206949800b0dfe382401686d70a1219340c38b490b3229bc53c89d912ee248c5198a21148a1c5c8e18391076e235c46e815125ee4e7c5e68b5510aa31147e884810a7d3e6e5378a7914c628cc5108a4525820edc1c88f9b0b364bda949d2d1001600b494985810a82145c1bf8a8513b2282c17a94aea527002c37f8e09005a2d24839c55928092d2600586ff1c1200b438b88e10f3a235455b88dd15e6235c5e68a6f14f22a144ec8a0b14c62884522890d052e1a5c6258763063a4bac2b192b48dff0cbc01686d700161db494985590b1641cc37f940507ae190c38b88df0f2a235449088dd15e6235c5aa8bcd14de29e45428a0b14c628cc4de8a4526064ba41508b4909451bfe122800b0eb2162c2c686f5033e1bfc3b68713070e00f49fd9447088a190c0ea91470372505a9fdc511287141ce00592930ab21db401686d720e64c5e38b88d711be1e549d38a8513b225044918a0b14664c0c8aa507380164a4c2c58559005a127438b88d725d60f5c3218eaf179a29bc54289d912ee248c4de92bf1ec635d6839814f0cea35d2949c02d25260f5c321871711ba2bcc5378a7912ee25044918a0b137a0a2c2dc52d18c8600b454292bd93b2282c17a92bca527002c19786ed0dea067c3b6802d25a24c5c9fd871711ae2d549819292a7f7002c9fd9446a62f002c3b6802d0dae2a5438c88d7262e5046981937ca7f7383c1a0938da8f200f2981d30315094c5e00592d1005a145c1c1938d14de2a144ec8a0b052e1c5c6259316a71b513c84984cca5a300b429092d129554df654289d912ee25044918a0b22aa28ca968c64d0dea067c376800b0eda0cbc01691c70a8e071c968871711be2f1c98b8157294a4c7c13e82ad26af016c9a7465d942229a4525865d13494d3e5748a44a62f23843ce88d512422adc46e8af311ae2f343b68a9514f229145109317076e181c1378d40a62f29e45228b2f25694b462a391c70c9a002c707831d06824b4492e8157263e4c562558d8ea5a300f422381c7152a1c6446b88d511c22f3455b879d256b29bc53c8a8513b225dc4a089231416298c510924f18f645340bc8b4aa55f243450a5293a95229ba1fec4930b020ff495a84fb24374d3c0984e09a56637fea389422989f29e44918a0b14c626f44cf8f63255d2ba65058a63133e19760919118865f00b496441a585d252ba016c00b0d62069437a802d00161d742c68d64805b002c0d286f5005a)) (q (ReplayFast.packedGroup 6 0x471c0ae8f1928221c8c15593eaa82334148e38d5116ce04dc0ae8f190a8e4ad431d92c12822503654083e915094ad66828d5125822d9c706929916ce40f4a354d51a58234146a8940d026e0abca1c92b5259150466c89219095609b295ac137256a1914a08540d826e35443228d052582505c346819f22f64c64a065417826e0abc960941728730dfc0cf851707421a54257913ca82f04dc32293192823383433d81e507a94fae3b0875d25f225fa9a9d3eb13dd354668281372582192c27993530d1a067c2588547183600848bd8e0d03ca126420083831aa14d4e960864b073a4b0409b864b09e64d4c258517b8a8213bc2584d05a592504409b8d050c722d9ca0b92bf0ed21d74363917aa5b30edc0b992d8a82f233468250ef88f6087c8778608a82726dc80f8a04a70b4e144f343e987d227caa08d2c91a0a2d9c96094849a0b3414a0892b5259550466828e79256b04dc9609277a56a1c843b092770eba2d6c92153ef8722289a682d2c1026e14246828599282227e44948981151229d451c8a4b27de1da43ae86970a7e289432284f9138641bc50893fda7fa33829f7ca7525822a244c089290b3204dc2848a910d3214fc512864527dd14fe1c8890d1b6a22ac337866d0a7d4fbe9608a91026e192c9f793f4a8234cc46828137258250443228e790ed21d7434b92f10cd64e8c39c89e91af22792a08cd05258204dc32584f91cf21da4837875d0d2e1ce44fa8d251356278ca03cc9b115233829f7c4f920dd341696081371a0a29d451c8c490c8a4fbc5424c4994d2292c5448981128a24a45128391076e11ec4c393e11b4a158c2b38851109e2f3458c8b170bc624340e98c48a7df34145348a7525822a244fc813713864b2c9ef93ee9a0b4b2496081371a0a191439c89e713ca27bc1c893b0a80b291c51f8a17145219ac8d04d058e6a4b0409b8739122227d44d589fb126627bc69289ed27aa05cc9ef89e3050e500c40e88ad1a0a3382a01c287043e20dc46488ef18ae326c6cd90b720821a7417c88b6a7bf1dac3b0875d067e4cfa9c2ca351362407c4ff537d8e6a29fa99ad39114fd4b0609b92c916424b0497d532f9782373a98cc4dd25694c5e67d88aaa5b33184045828d296e21ea94ac9b1286e273494a940313254b4e31f92d18c82009415b812f09fa463a5fec39104ce099402d813d17f94b0609b92c916424b6229fcb550a7e128219ac33513cd14fe29f84a4a57f138c95ac4cd25270e0c6ac4c4f93f228944e18c4f142149de3ae92770ec114fe076853e93bb0a044ee5277a23625fa924c08b051a09da91cc31f1e694836251892d80d624b209bc13726b504ee09d89d8a3df3574334948aa3c729ec5068dcf137d470e5228aeb133d46f65318123133d46be2eb8d6ca35725fc3b0513b8516282a760c4a313cd079620c934881eb079407a8034866727c44fa89ab13c6087c1994dd3965e2bda2dcc42b293d0fa66e98ec0827f119c2318388827731445054137a59204dc09f813b0d2e16e209dc1370d2e04fc9ef4137801604ec09b8b670eca0fa42a291d0a0c7191c9a8851696271b1c589413f826e04ec5b3813f26a247426d7c4e501292dee1e1912a827704ec96448cda3a234ec0e045b99386425c53e4333a0c626aa09dc13b00160b263638db08383107c8e89481247104fe0ac8f18827716e4542813716ce46ac2dc802d0382270c1478a7d02e6193c4fc8a69130225144948a390e2e233498c8b7b11ae237446a88df11c2292c1a4833306622d545798ab712421e5413b808f165e181c93b8907059236bc09d813f1e1536be0b9828f156e09dc047892106620ccc63982c9120e12fc3d9913a838316e401681370c7a07046d78a2514fa292c1db8a69130224a438b90a511ba2354048808f15e624848f185631e5d46ae2ea90f1152516e69648137005a16e48d5863d119a1c5c46f8795237a4b4c1a493df0e72402c8d7893313e227d44a989e91e9e38b28dec02d235604dc31e800b0f021d8c18e91af8e7227c44d591bd16f523366d783c719b223328d5d2c9026e2d9c01681c11b5e45ee1ea867a9b5f002c3ae8daf0f0107062ea803f083a191c0e08666a223254c17f50f18a92471c81e8f1903b21982781ce2d121936be9588e0e8b73002c09b8b67152615242dc87648c8f107443f45b9a5920fa681e85b8862f107472a4137826e002c3b0875d041a4cfc96441378e2e0c5c53e800b026e1dc450889f913022514494802d0c8e237446a8af3156e24841f48a4b165e40c21f4c8d5156e23745798a7d09c24d7c26883b10102180c34b8765063a36ba18bd4252592002c09b87711e0600b432383e90e2e1a5c2cc83d721e2237457984e117b24d7a0edcacd03b60c5a878c8d512422adc46e8af31aba235c5cc8bcd0e72526c4f7891113ea254c4f389e31a4a27a40f792e9165e0a2c81083290f26218c23e86e7043a0d2c777853b27150fa600581370ee20fa438b876511aa248455b88dd15e60c7439c949b1222254c4f189e9165e40821f4c02d0c8e0fa40b64137826e4b227fec1cb0dc53fa60e882fe9f570a9c9974f9b81d60bfa571c41715c53c0e9648137169315043a74137801600b409b8b491e053d8e11983709e071d946d8c6c900792d269588780826f4b24016800b083a04dc5a48db10d2a2ac478187711a75) (ReplayFast.packedGroup 6 0x2c5c9eb914301ea523e158888a81eb2c5c4668137162e33649f580f50e4a45dc8c451438e72278c4e382f513da279c9eb89f5162e04dc66c827f23ca263444584ff057246244d58015043e05cc0ca885b0fee0c7458c94a10ec903d609b914301ea1c4406d8031005e03dc348948f0a2d450e28c851f1a7610d42ab91430d2204041338711291f0dfc2fa505f8572222a76dd39b13fe264c1448a2d145227fc4c98d999e36361e5e08c68962f366458b8d871a464b2a73bd3852595361e58b8a4b25962c5c53e8a75147226044948d990b3204dc28487690eba1a5c39484f9144a14fc9eb8a88962f366458b8de30e72361a691cd231bc5361e73b8d238ed2348a63cc77709fa3b6a58bd33127462c5c6cc81370e7227c46928e7713d21da43ae86971af2279427c8b5d1ced31a61448c78984304dc3944b5d8ed21ca258bcd99026e2c5c13e93a31842365c15582b5056e2e5c5ae89ef148227544cd8a1d01160bbc6344b5d8e72271c4d5898d16ba2792610cd990ee604dc61084e30e5130866cc8b17274609f409b873913de278c6c384fd05620ae461089c71356417c4f24d8793c627a44f8898d1b0e279427c948e9b0f0e441db890918c226ac43982af16aa314c4e34c218ee6124c61080c11b0d523e3b984930b9e52162e380fd02612c5e6cc8773026e1ccc27c84e309fa008c39c89f113ce27bc4c689e913ca0edc58b89e313e251ac4d59481811605cc3cc4b178ee61ccc27c89e509c627a427e898d00460edc0458c6112121e6443989ab02ce2f3458b81b09c8708e40da91b502ca0dec0f38e42a8d708e40d981850416082438685c506f1517613f8283131d36669668d99270b4f7c9644d99a8ba36644fc8a7d147229a45088a89270a48e44ef82af0562270c4d2831f265e3eea91cca1114d227e41749239134a0ae499553859b32284453a8a3913f2517409b872f25e22694792933b28ba366450881370e5e28e453a92f1134a3c9453481231512339ca278a250a4234ec23d8391228616ac5d3889300b636241368b17827a2c5a99dc289063e29f45348123151226044948a4b18922bac04583d71036208440e8b55178e20dc75c80a917960d4c842801d05d63eba978ca7d09d613fc6244f2593f2277c534923914713666a2e8d9925e20abca12933b1b324bc4157945d1e4a27b4a098a649e4b51746cc92f1055e4e141589177026e51ac6268cd91e4a1ce44f28d25234151ae9c2873928cb51944c65385a70a28c2978d331201604dc397945d28d613ac27f93a3284a14c4a0292f11b4a515aa35d425274604dca2e87391a4a26348d089e519ce51964f489e3024627d4692893312a62444298808b051251ac9c5904105f2519444985ab0b4a11d423c85670f5222dc80981ef103d51964f4808b12a62444434881d124e3b0413b8275194e4484a32546b93d2022c4a9891111de23cc434881d124e1e54760827704ea3764653946580be47526ccd465274636649d25465a8ba51aca324d999b321ce44f191e5131951ae15c8d70a8cb402ca2e81370e72279c4f78d2513c6271c8d091e513ca38f44c6545da59a4f5e59092c8a5cb284c9eb89e081eb5144133826925ca03d2a28c0f300f5510e48384c0a7e71ce44ef53d7a3ca269a9bed05313494d4e5099025134e3cd44f05335a6fa29f2991d00b14d14b16955937a9b4b0edc23d8da4a58327344ea8c3b139549562518069133d463655988c50dc941b651a918d258936a679e89ab13c64cd49f994429adb27845138da9138934165138a3b202a29aa67fd2071b3504de09b8b89a84a29f209bd2c9026e34145a4c5d51ad9216e42d914c90fb2a2410f8a69134a4954836887c92cb4f5c1f24137a58204dc5c492cc826f04dc68292c112ca19149668b4913be517493b4b49a582341409b945112cb259468292c1026e4d4c5a48cff13f22a2453a8a251496277c534847b28ba28441749323121a22ac45888ad17a2215c4648cb727c2178437053239a0a33fc4ef8137258225949a989f928ba284413f82e9063e292c5448981128a24a434b869b0eba1c843a79323096e016c129880d156e350aa2ed3df150933fe998945d026e25949a98d05275e19ac5a4873913ca271c4f6847b28ca278c13f8cff0d2e345a67fc2f50eba1c843a78521264642dc25b8cff11dd51969ef89f295eb2bd44654d179a2e2432a2ed2c125e14d4e09b8965258239e45448a75144a2a4452583b717e222ac7e68bcd14d23c848bd4965a5824b345c48964a6774d4c5385277a67627e25c4d277026d259668292cd258204dc4b2864528ba27e453a89c313be0a040b98a8527be28445c4915ca8bb04dca28c6451ae125969668137258214244b2892913022a2453a8a39144a292c62485990ed2323c29f4965a5824b3409b896514de4f7ca28907d0ed2516e3ae86c906852596966813725824bc4335873913d2279c4f28391276236d434b8964a8a34cc49d192f10cd61ce44f691a113c9513e28b83832601510e9c98a8aa88328d45388c3b144550e64948981151229d45128a4b282214faa0bc20903095046544869915214dde73c89f914722a4453489a51422277c9bb8f348c6f18dc4d252b588861a5278cca3b10da269a6a8c73913f506a653a8a9126ea06a2682cd051aa22d9c54992b51aa22d9c68281372582)))) (q (q (ReplayFast.packedGroup 6 0x3cf43b380f50ab24fcc6e594d0a9ab19a438354d1a9a21ce4627cc4f149553463b383330c7e1cac13e87391496270c4d28173011639d2028c05126b5500e0bb89069bf30ad46fc532b8f3e269a649c64119250146a0180510b024cac9a153e18c8a1ca2995d40300a248162c08f3c9c870ad47218fc0a15b08bca684f858c663ccc6e8c70d1ba21c1a028cb89280601444b893431e7a25c62c68971007a1dac19f875f0d9227ca7b4c03d067e3da27c1c03d067e1d7c3648a6295730cfc55c49718b1a1dac39c803d256225c43af4aa1856e13fc8564861988e269a3dac33f06431d9c35f875e80a3500c19080508e831d04551405180a227e2190d40310c21ed402885590642292c5088f8305d20924534892913022a247c28945111609fc512937b154221cc43b8bd110aa094c24f93e09f070ba41248a6915123e1453a932b130e4bc46fb8a248643500c028886106421ed27b4d2050ebd0c865348a11125226045258a89128a0c844d24cf1857237f2430d40300a227e479e94030f6a01442c6876719e218cc6ce872b1496218427f82b9189d33c6a0180510ece16343da85591ed20ccc525803d14ea289435f839118861d7c43981ff040a4b245e68cf118fd3da63b3858d10c329a450889a5007a0ba479186bf1a051ed60288a38866718fc27f8d9c80a3218439c89e913e639e44f393d513da15644f1915105ea53542ea89f51e26414c4c6863909fe09242c6803d03da3ccc445875504fa0ae44d587b5043e05cc24c885b0652014496d86691f0501464fa89ab13c60bd4798806312a6244449988ef00a21fec34d8f69066553564a989331a4a27bc9c588ef1b1221a456b8af0a9a710f424c48618e7227a44f389e327aa39e44f6855920a6263417a858d0ece00f435f875f03fe27cc13f94d310c227baa69cacf13ca18fc4758707135619a46db54d18c821c1a430cf3310c11fb62a2903c84af1ea43d687830fda018c129825705260552a67c66f02a21792a53c69d294d500e07a89f70e7203d45464fc7800e3f1a5e5c28717954dbe3359402a60b10649b751db858a476a936c67f24d945ce150917298fb011c63e52898dae4c125f4c6c10bb241345f49288a99b1b043b4875d0bb2161c3af92898076187401e9221840a0e0c3334eef84ea024404792888bd717ac7774259852a096257dcec515f547a614192209f8f3b147e3483f988620fa33bc67723d138ae2eb8e2a9ae70aac6b94e438ef2390a791c2951e45216e13f885aa4db17549364b9f85322e7a888c91122214b4e9698c78a8570ceca155371848a4dc263ec00518f949fe445927ea2a314cc8a850f18baa43c237cc58d0df150be19d942ea83300cca0c4ea9805e3aa2a58c23329614c162ff93049c23136470854cb88861a42a1fc2c5287d06361a4818ca99315f46914d758ede35d29e1c2d3278500a60f48028a98f2afc3d48aa302ea1e0aa61c567213525661598958a983311c2d185ab0ace0492a5bcfa9072d52be23a85a28093011c0248358a95b01ac2998f30a957159ca54c11b0b4905d634e81750c09528634e90eb0c091a9634d8aa2865b0cb43528752a93f19e46b753858e722842376c67f0dd93b6e76d8a38864b0c9450d89fd13963cd44c85353947627ec9a98a6aa57f2bdc3024b1794762c5c5454f199e32278258bca77149a29fc5358da5144d23367be8bc1119503d607a92bf162e23345428b17119a3a3291ccb5b1b613c6e5098a6b134e40944e2932f1e353e1651c923913bd37fe6ff875c9c5717d4715838891d3056c0da81b1045a0612028c8ef11d221a455990f90762014273bc365036525d6034828312e903d607a8e771f0a39e275ec4ff1d793e169c280f487eb1dd47e0823907ea1c3a674c909138503d67c280f519d24b2aa4eccd91509525e27e8c92a5b32824500898f13fa4b644d653e782b60abc0da81b1045e06129d8c4fd05621cca7c2cf851cf1458609e8cb69f0b33a407a451b8b9a524428d4ce98ed2458483e4cd98baa19fc2fa85f706fe3e12649c2b90e65315643c8abc831b5174144898a81eb03d496580f527620632191cbad0321070618f812301160a246348821103a2f1c41b80a91f760d5c00a89c3042231520c6c0f514fa2c5c191818d151204dc6498a39142227e45428cd9056207044e1932b050e087c6e7817305ce206c40f8b55175a128c6748190838317540e04cd9944a292c4d2850312122d4c4e14c939422292c5348a3913f23364649948f1349324e091808b051231a440d882116aa2f1c3dd84a1015213141c5801519250c8e07a93e725950c86174812300d20a5479a8c3d1e620c8c190880d102a2f444908795106a37641ac8aa3043a3c2a9f3c13701ea28e44ef8a7d14d228440c692390e5e2a244fc8a4b13022514494831f12fa269427f8a2515424ec65428d438a424742550c31f04fe0ba47988ccd00d6158c2b38aa1106e0d4410e821715462afc1c693e709412a8640e8d42831b2c8454240f5971239e407a8b17026e2a8439c89ed13c627940c689f508f627cc9d885d5071617e42fa813d02b619a44d582871b360ccc40088d0831b36743b3818c954303d458b81370e72278c4e382f513e62c842ea93b1071617e42fa813d0cd232dc55092daa7af1a7435441c1a0321a1c0e05143a73244d433240f59cf2) (q (ReplayFast.packedGroup 6 0x2e3c493881d255e1e664c08a9125561e62957c63b10d243e41c59299107e413a951d1e50e6a269a8dcc089049a1c5402891b923b3276ca04876728e239128dcc8ad2372417c67887672546180a8dcc80f0fa2197417a91b9187a266232ec9a500d20a5432e51b98c7621a48f290f913420e2c7e4c83f133d0226126871500a228c44ff89cd23b2022441b8893119223bc47e8fc90d361a6451d94d91472449451685350a6e0bd49da92af13620a4c10f91b91b354abe82f92aea76b28b449c895f122e2854a1e8c812282046c9d4c5670b514abe49c895f122e264c14a8123195a0d6419491409f9327fc51691d91f9226c464d94d91b4228ea7e4ca2d1b4228eca6c8a2d1f92264c370905f28793f2609189cd052a28e49278a331ba70c7462dd12911a343cc01e40898e2a014412691d9139a1fec407881d1afe249c6e9871500a228c434c8a3b29b228e434d869d18b627fc4d8821f05260bd45168a3101123f2450a8c81118e23449d48b990f3a44942ce83589f93026c4d882931272257c1eb9437218e3f240ca408993fe26c410f829305ea24e448b8993276a20d441c8b991aba449472586e70b36130c2cf8089116d316e38a80510c7628c434c8a3b146644a436b89ff18b60ae482f8a15287a0edc1f28015030a08fa62dc69713260a5462d908f15d5316e4c98e9d0c02316a6e9c24d0e2a01445188e1913fe47644e68a3929b24abc6e954058a6e14d48a052af945a159c2b182f5115a203c49c895f122e50144c992af13620a4c10f8c9b1ad6231c2ce8b9922494abe82f92aea80b501417a8295024635ac72591409ad71b8c6b583589a1711e429a85a31a164492a6cc6691466535e2ea9129162600f26e9c8ad124e257c48b86051ba6130aa32c671280b11e429a86e1280737ac89251d9946a28e495f8e14a2a3047c2d2456b912623243728217202e15ac2b48aa323b2450280bc8fd1192224c2d48753069a1b927f2cb8f11462fe27efcfe5157d329660f8fdf09852bee0918f7115f51e6626083b90f312bc680b8cf88f330cac13f8eee809f048ca5588b700ce013c251448181161f4449388ad2232329c890860500be120212cc8690fa2203c12c4675842e1b8a2bcc013001e00443cc424d8cea1c54028824d13be1cd44f089d922522abc722424d8cea09345658af1149629f451c8a11125225144c0941114ea2a2454892ab22a234d465283b9124e22b42bc802a849b19d438a8051049a4d0c542424d8cea1c54028824d268629ba126c67528061c5402894650cd60934477900b0a6244949a18a0a849b19ac6c488691772178c1268a05126a255c298920c849b2b0c3358d8919f24794126940513662654a68c4ff15a31914568424d8a62249c4348d8909463e0456b8fcb049951969a18a80a8071c540288a3326872abc99dc03d22531b240df85dd1f73107c3334aaf8b1a43cc20e86c7155e147c69d92b505b2198a652cd350772224c46488fd224e0cb489483dd1f721ea2578c735159628ec4a38985142629dc545853105ea19ac3a588ef1b1221a4652920d1771093617a866b216e2ee457888f5049a1e740244d439a764ad233ad33b278a350c99d871500a219d45488a7d147229d495b841d2686148428e80d90bba0cba9a1d2ab130225144948a1114d22a4452586d72685350e99d85972676350c9e2c9df0e6a27826a1d33b0cea292c5488a6914fa28e45088a7525564adc4c0894512521b5c6a1934384fe0cac5679343112623f42d194ab065a1d4c35183dd10be11fc8438865156e3bba9a1c869103a249c56b90c7229a13040bc94028ceb4cec39a86d714fe284c33a8a769c7b18fc71e4675947629ac17a8531130a251c4958a4d04fe3cc4a569343112623bca55874b20824f1433a87a90ac60f740bc8327229a206c5e8867904a14f1656785a308523f1c22684491a694d0e51d8a6b0a623cc44c2894710d2203c950892d04a14cee38a8051257f1d9ca389420a39f10748e7832ea54b13e431c8732a40b0dec0ff83749f0b3e1407a858126853e2631d90189f0b481407a4ec182b63c4a028c0511d822a32789c1b5036207f40c24c6f82460a246348c6f22313b060289332907f17547c44051907e01426fac9c5134e4e740b9828d011639ca4b8d2a5151520fe41f9343107e1ce4965483f92e203d2109c4491f8d01465c48051107e271c4f489ed13c6254c48880f50ab237d44fa821313f61a64195875311fa249c4568ded09820ee495f42139bea27d44f189e901ea15642c6803d03da3e144d5821313de4f5478989ec842727a44f68953122224cc4fc93d526de3624434892717723b0426184c1028601541094f8593c627b44fa89e91f0a4f54789cf13196a523c4c64f8593ea27a44f389ef130e27945de84ff28ca27e26fac9e913ce27b44f180f50ab227e49ea8cb5131a39e42ac858d0ece00f419086bf03fe0ccc7c289e5159e27ba41fc051278a20fc79e4de1855e37d2662cca7198a31a241fc0f50b1a53442ac8739149629a44c089451422277c01e8a8903da20fc4e1933b26f6289443b887b124e0edc23d88551046224c69a83e50b5231a434d80190236378241fc21f1b9e0a1c40f8821103a2eb457987bb106e2cbc41f8c571bc14cee5348a4b151219145de84ff134a070499d8a74a03f280480f89b2a9a3) (ReplayFast.packedGroup 6 0x19c41a885a3157e15e47ae41558cba25144c089df0e9a1a5c16285090d3a1a6c0aa881d218e1d020aac94513021d34162850911260554a55874086470bc445b4155906e277c3cc89a504fe25144c089290a5e14cc4ab81551386087c0b98c5715463c2c2cf814b0646204a0aac8ef1126061c0aa847b0fdd255e2ac85670b3a1d948a08d7a8fdf0edc62185a910ee046c42a8f670f711e66045897d211e32923c6c089049a01143c687990e6a278454586330fde23bc43490f9071622f68c392988fdf14c4892866912ae4a5a3ccc71500a20934022941112e62a123c6c6d70d3a1a6c34c9289282227844958947130a175417a878d10d2203c40e8f8121f20e2c65b90c7027a2a8c2fc86390c76289c4e28c1323311e3629882f5130a251c495889311de52ac8928aa304fe19cc33894ad157d0116126871500a20114305ca110e6a284c50581698baa316ca3d858d0d8e191c20e875d010b3dac3334045a46a1c54028824d010a011430588c902d226a48ec8c9b13b219a42ea9129162639120b4c71500a20214022860b1192224c41b808902d209fc3c682f50a620124a5694ab1e62001c2bc8d37121a158c4558b5517a2304c65b87990cf11e364e190dd0cbb4afc5444169849a0214022860b011209fc47788c9112620dc32e82f50a6244940248f31295619a42bc878d02d233844558bd111791e364d789bd0c72255a32ec5df1252270c4c08945144a18e432e8a890ece0ccc33ec2bb0e55197613f88c9106e326c10f8c570dca1e3433e886d0cb919f623c82f105e619f232ec47508f209fc10f8c57295a0d4419383dd0cba22da3c6c5330b4247c448588b682d3479429882f528ca465c7e985790526087ca568f310dca001c03188b7157e1ea4a5087a31166006c3c1880102d1021630588fd010a093402280890c1623bc46488930f1a0f5c1db940b1522271417a8531224a0a4c0b994ab0cd21824a568a871156175469b8b550086158c60986330fdd1e36044860b11fa23bc126878d1b4214c48928a270cd218e454389578baa010a489c2f51de119762cf8c1d11190116044860b1192224c38a8051008a253c498890f0cba272c48991d913be11ec29886e10b5652ac66f86710242158c3cc49139396502c4f0465d808a243c49880890c1623bc4498837049a1c54028865d23b2417c4ef898b0a62048c2d5818d1216013c339903e92170c9c10b83568cbb011430588fd010b36844f0404385ea17dc02185f4808b0934044860b11fa232438a8051010a242c4ab8913076e2e3c7c0890d11622f1c42b87bb0cba01147e88fcb188647942b185670f323f224abd40b126b4a8c548490b876e242c678876719de0edc5c78f81121a22ac45888b317a2215c3dd8823008a3f447e58c43218e158c3cc93e51512128c17a88bc8f3311ec3cc490b9216244e9de886492173e04a058985128e0edc1eb827f121a22ac45888b317a2215c3dd88231fa2310c86385630fde1b5c3c682f50a623cc445ec679196d1fbe4c2894712562a2c8a0941a810b1c54028824d0112182c44988c911de23f404281551b42417c5134799a2821b923c6ca91255633d20aad05f144a2ecc892866929ae2882042c187117a242c034829502460554432886f163224843de88171f961e3460f80ab010a00743d087830c0a04e46724155830e177c4858069052a048c6238c530a5e05544588bc70f3202aa0aac123052a01a40c385df0f320e5c05588470f9e1fbc5e88295199e30f467282f102a9242e6d089a6917b177c485887310ee21ec5aa8af30f7a19748f2892f1179242e489886510de2c643de88170cba0bd429894ab0c0a2cbc61e890b1292393c13f9078922718ec48988b1178e19748f2853121f244941c586691a4e267a489d2bf1f96177c45e829523ca048c6298a890cba26046ec94b70f9a022c4208ab7202522f65c78fc9134a519429890f9199e2b5c001460b811209344348927115a182c50289c912ae24d44898a11277e14c41c58c4715ae263c9d989ad276a3edc50687830fba21048dc83b7188618242b188bca3732b5c7c085df237252dc23c88cf0f2a53029d9d05f121a27f291ac71515860142446c7a10f52006c0a581968f33007444683968c170224126860b0f3222b49f84e83876e3a0a3ccc8ad10d2277c4e9853109461e6482f890d13951e660c3890f126222b44c5812300be243445687d1031a333c0458783246a02a2305c24d0112182c4c08929103a1e644e18293286e05cc04782768f3322b43e8865d20be4eca305c7990e2a014412680890c162b0a9e2c66929ae298a953c38b07c5182e434853115ae249c7e590f9174a22b46bf946523720edc022860aa373177c66780029f932684a04876728e2453a305c9270982158c262811110d22b5c5c788ad1c9e182a3cccfc9278a3f2456580891f9221a41268b8f2372249c40e8798a37321a487c838b252e413c8c3c633107d3f2638a805123b209348dc88ad01123f24a4e943d14ca18cc1998cd9230e4a9aa1ec869174a50f2a4eca890c665272a1ec8690a6243e456b838b276a25ec4df9437915a3edc40e8173218e18248a68327120d4ed631985d71ded3f26126880f01123f244cc8a69255f0bd461e4fc98fa2197443491e521f226841c586331f9146e68dc93c5237209340448acb10d2))) (q (q (ReplayFast.packedGroup 6 0x1e363ba8641174115de3ba89df14ea24a4955897115422894962839110e6209c69b8bcd0472190434b94d50bc5068e003871500a21e347058305055615dc3b5833d21f650bc1b981a3245d15de99a8155000e1e3470c8acb05561c540288245060a099c02d8e0b027a15dc29884a310d62bb44178bb9209d20be39a8a768aef001c3c681551c320aac38a8051048a0c141338e0b14ea2a449559411189215dc417949313860b740b9831d19b915dea2889a5155a329c18e89270aed1e360aa80070e2a0144418878d0ed60cf43b0875f0b1a1b3c100893912ae298a49cc2c51462257c49c8339139a28bc51a8a39185a26c24abc76b067a1d842ac8a790ed60cf43af8697058a261c15b8a6f1ae63f944b8853112ad25c64c089711349261e3b5833d0ebe1a5c6c8837306f20c240998d3709fe2882418c1550e2a01449a1878d82aa001c5658e190f1a14c438a8051058a1cd44f08a7f14ee4c344958947130a2a2c58b866b056a20bc4d3806905062b9462387851e62158c2b3886b07260bf417d81ef0f6d1e360aa8e191596001c38a8051058a29f44ef8a7512522a449558981128a2a24a088987144a25c44d282b710621e344e14971994e21cc43d8bd10f7a47a23c6c6451c3232943974155800e05540fa800702aa0aac38a8051048a0c141338e0b02ba38144b8876b17a60cf484880b90f1925c6003871500a20554705815d05560914182826725320c141228417293200d42a8833b020200f41fac41d0a39055638a805102aa4afc1fa47b58f6a3d821fac00702aa0fd494c488d856e140a1fac6330baa1bb48c3867f19b21dd4319823907ea3bd4387415582aa28cc38a8051000e22343b5833d0ec216347c1800702aa22343b5871500a20cf43b08559150a14c44ec8a812056222c4abcae5133d223694c81558e2a01440b48e1902aa4cd22bcc0d9207905562bc871500a2001c2ea900b0e6a27840aa89c502e6255c20f888d207a036428f855912e237d4445c2b71115255e39a89e1138a0a042ea841723f6526418e82731036207c5aa8af321f22fbc1c586391ded055638a80510e6a402c29885d502aa107c446903d01b2147428f80fd0ab202644b88ae51c3e269a0aac71500a2001c39a900b082e47eca4c833b007a061420e81550ab2145c28f88a381b2155a0aac2b50c7614c44b88ae5134e055400f8e768af329a438a805128222a244a2898125562a4449489df0baa20c44e18579083e223481e80d90a3a14845728ccd134a417c512488d883e32f473e865e90630a040b98e750c0a34dc69a808b012222ac45888b315e60ee45aa8795100223fc7c091270d420f74446821b0f5115e600392ab15221c54028863b0af240f4342830901b25264171831d0cb21d4c28e88fd0a42040407e8869124e18dc75e92c48af317542fb8159082e47ec01a917901b200f420e90f50a3d001e38a8051000e35ec4ab8a45257e4d0a003c0070e2a014495f8d7a809f1d9c6e5400799de28cc0278cef12ae1c54028800714f2298c5408a6f1cd60914418827d056215e461c483194de4c0c542883105ce0994133813d00b62ee445184a2906329bc5428bb30e96016c47782691b12341a2bcca851fca4c0c2bc8a0b133e25dc4de82f705f232d4a03936f0ac6159c34e8d8910622a8a61cce6b17664a7424f8a850e9623d43ce8a0b237a47325d9d303094621a447784818e962a12027c04f19de28ca027c007055e33bc4ab871500a239ac122804f255a099c09e81570f324dc4018809928a204d470f8a6f09024c9ca20448184ce016c24084a310d62bb45dc8a8489032ff45d9404f99de298c0038cef12ae35ec73582e714de4c0c5408a79055e30e43228bbd09fe013c34b8a0b150a267c8de874b051232d447a85590f3a438c3b2404f809e1d2c47788f11b1222b46ae8bb90c0a343c371404f8af23f945088981134a0a240918d6b0902085c10e8893009e16aa6bdccef2531349e35a81bf250933be38a805116fa001a672d3f9068932969788a7498a74fd45484b1395c600d2581c695256a2c0a4bec5d71aad25ee3448de892af175c38a80511aae001a4a1c031005e1a4244dc53119691fbe017815d161d1e668a3803501b24dc23c6cf4b0e551cc6509860b8e6a284220bc5d50d0a105c20786d2885b1cd44d2424d848a451c8c1826702ba01c401a41558c721cc2044c5fb033e17da003c71500a20934003808902d22912044c007010b03bc5264007849a1c540288007266a05a453c40078e2a0144561871500a20934003860a808b1cd450940078e2a014412680450d2e02243c6874d02aa001c8ec82f5085a02142ac85630ace2c1c4bd8943009110b60f981f903ee216a042c2f50a6209fc798874d0d2e0214407881d124e32dc8638fcb09821804139831d0ebe012c3b3889112f619e2042c74d0d2e224ca5585a308da012c4a089430ece49b2025cec50b461134024d17d0d55001e38a80510d2e177c00389d90baa44a4023858d1c89011e89487650eba3914323841d0109001e34d869d0a621a5c17a827f295a3cc4003865d10d22074493842d0096011c0248741913616aa216cfcb218e43e417a853104fe3cc403180070f72211421685590eca0c74a44914c885b14c46668397085a342a32ec2f50d3a20dc44988ef0092449436d86d90ce6) (ReplayFast.packedGroup 6 0x522a379c007082e162c07a944f1a76341468c86f31ad600f2379c007082e162c07a944f1a761bca6b5c7fd21e60b5c5d54d19a2521bcea6585d70de5341600384170b1603d431d85791b1e008c682803f030a08fc39292b308ce4c02682c58b007a0d04707876112aa08048d24417882e4b32664c031005e1a525eec923128225dc3db4417882e4a62379c713048a057c2fb8b6715a5105e0d18007082e484c00381a30de6105c27382c5065a2dd40b6888b048a0e2c98e4417800e105c5ee8d6b0d024e2220bc417000e386466485891a09332668c8417800e332420b8d6b0b12068c3cb80071992105c6b58589034647ec01e81bf05c2107c28881549ad7001c6b9944e8de7068c6b58e050f1a4a643798d189ad735ac37992989b27277c32d89a48de7001c0d1878d0b120ad46fd83390de63416565803d037e177420f8abd0cce19a434b8d930e6a2a2c6828a769b2729d4544901514491bce00381a3056a37ec6f2863b0de613ac20b802323f63c4c0ac803501b24d9419d81bf05c135ae6b592989af706140d94d6b800e068c15a8dfb289e34ec6b58d7b004634643208cee9a3334640034d7b800e068c7208775289e105c6b9c5571adb03645b84d6b800e068c15a84eb1a0e379468ccc4d289e20bc6a194689a2b3c6c4fd4d0f93f228446e789c28347068c9664d078c8215e2631c24527c6036457d41a383464a6257dd4bb05c5096653e89df1422318c4e141a3800e09640d18afb17bb177420f93650d6a432a57dcc4d02d9096612c9298905f0e14980425996fa068c12c8007105e284c4e289e115220bd451382931476336c53b8cc9150d20be94c81a3000e332412c8785858a1cd4351ca3914ea28941c8882684b3068c003878504b228ec535864109ce2d4c2bc882e84b32f7400381a30c821e142738b5307ae061c2bc8ac50e6a0962196c0951c45096636b8a3914fa24a44d289df14ea28444c0894506560964791889311fa0bc41798d8f0ab20cb43a986a315f51e163c28a8716fa068c3208785152229ac51d80070af24b923c2c785174f2df494c478597ba068c70b80070c8215e456287350dae24a44d289df14ea28445128981174e01a419583910a5e14cc79182f11e0a1e12677c1651e252e9e49489a513be29d45088a25130201a41c88123065634c45d38f2310d611dc17882f315da3c142f14cdd90c611fa5eec1a30c82001c2bc8bdd147629ac54892e516a64f9c273802297bb068c5ee9299073e461a5eec007034619042bc802327ce068c0038cc917ba2b12664c5d5230e19fc1bf90771b264d9428f4bdd941628cc4ec8a8523ca267a379cdfd0c8215e401185d5230e19fc1bf90770cbe061437981b2866b101c20284390931068e0d192fb066a068c6d44903a3c627d2264c2b11f2d0cd60d180f50ab2001c26484e70c8a2ef4480906d26a6332447e8903101e2074456879d19ba0cd413e872e866b0cd45ee8bf10762134c04082751db24dfa66ec9ed145a28144cc89d3139b0ba461e4335866a27fc4c989cd1efa279a664d3950e7a4dfc3a949018c8a15e615c8f968993068c97d8007034603d42ac85790046332494c8e1915961dfc0c38d9f11fa36249cb8901055e1cb439584c91e4219ea664cc4926ed15e63bf8187013633c4565857925f532964ff82891325312631d82af1d810c9619289e4920341b44808bdd97ba2822480cc490e7a1a644f289ef072211ec67a9017202a24046bf866d0cde1e5461c83e68af315e4624c73d13c515e69e7939127261cf42bc4c3998fa16a22bcc699122224cc4a989e50af227ba5fec9e5135647dc4c64bdda7a626744eb8f3513e1068e0d1929897671e545058ba194c646f477585a8962f0e042024987941629bc5318a811442267c8fb89bc92e309fc14389a892af180c53c493984fe09d249ac45f0a3d15de6ae881e83472df40d18e188ad72f7426641a38aee068c2b582c5263520be4f08935142515de2b5882f0aed23fe10081b28aef15dc565482f8efe41a400346d388820eba2b5cc530346001c3698acb0efe29d45088a7d13be24a45488981128a2a244d2941100d20a542b58a2509ce4f822b5c47b202a19b4337856b10d2203c68c46d3830e026c15c877f14ea284453e8929152226044a28a891c5250445128acb0af30e4423d90150cda19bc2b588691afe0f9c00c8cc90941068e70c8ac303461dfc00385790aee175479984eb004a1ca45b3841f071251a40aa903d01fa0364080851f0996031a2bcc1a30efe33c42bbc73525c9068e3bf80070baa105c5088a7d14d22a44544841f28220554290855701b2147c5d5855903461b4c6cf8cf10cd223fc88389c28347277c50890b9134a139c0348123144a11ec5d3838b09920e220aac5d51a2a15e428e40078e2a0144003815503461dac19e87610b1a3da20d1c08502ab001c38a805102aa068c2bb82451c160c14417833d009e20c6a4982dc905f38642bb800705561c540288245060a099c0d18775285e382c0aa893912ae0b8ca288aa1105e29bc5fe883092af377ca4949399c161e34a628160905f29d45fe8a248aef068c38a8051257e4cd470c871500a22b0c0d18155000e1c5402882c50aee14c43c6882f127215944f089c5029e0a046b68c3f1542269a49cc531159e1e344188aa10e6a37d2418c735144d)) (q (ReplayFast.packedGroup 6 0x138c2b59351215203bc70c83b1105e2af433386690d2e06a439a8a7f144e36ac53b41a9944a29f46d58a7481df15f46f184e30ad60e0c2a28dfd26a101ee0038f85000e01ec0778d97000e03bc3bb807b09f237e40d482451c160c14155942f245e4a941bd8267292604bca2882e28353001c077877700f613e40d4833b007a15fc24393450e5906a6077800700f613e43bb8df906c60db473581a886db03bc003877700f613e46fc836306da15fc01e81bf157a19a40d4c2c50e5a0adc0d4436d800e01ec07784f90eee37e41b182c507f2305c3968cbd056e19a40d4c021263629f45448827071606a21b1c00701de1ddc793807a81df001c03d84f901de18fc59140ef974e03ba138ca7d152209644e19411175e207a0fac2051f71055653a8a891422277c57889c281df0b140aa836302aa001c03d81f51c320f5c2cc8509030e09c495b815503ea001c03d85090b320f5c70c818704e203bc1b685591b3e23f44938ca7085909c6526892b130a2a2c5098a77152227844d3818d0cd60bd4816886d04e21e7c1c9853b102620545768d5d178e533c2258c8a86db07d407791d10a421cd450889a50c6e35144a841f582aa0b1403d81f506c74c6c62941f5800e13e45684155800e01ec94c85d5083e0e7ca3487ed02a907862ea839f1ded01f61cf85f480f7001c7c28007075e01ec03e82451c160c14155826703ea0784011945105c6524c32085bc83c34b4463c407d80f60ebc003877300fa0c7419d81e10be64b4c01e92ff0d26122c1b186b31ad61a221b1c9d9148a25e44cf41e1800e1dcc319803d091615fc0f0836d11b61a2c3479351025a1baa0f0c48b0afe1c3411b836326a2173203ec3af00fa2bf41d7807b00fa001c01f83d503c208c43b98e390e1a52cc2e2872880fb0ebc003807d00f610bc2f992d3007a1acca14467d94822874536905b137110be00387730c6631e401185bd19b21b54245857f06da2fd446d91fb1c4e1a3a1b6c773046e4d442e6836d0e5501f61d7800700f601f42f9867d085e4b4ca144693945228c450a9295145d1a26245932d165510be2178c170e224bfc8e7803c8cfb001c3b992ff007a122c3868237165517ce3b986411c86525c011407d800e1dcc3198c79004616f403e867d0e0e17cc11b815e8cfb12448fd868b0d1e1bf49a8812d01b244cc08245f38c6636fc1c085f680fb1c3438282370d121a3c9a891fb025a036403e81048b7b1dcc15a946b1f8101ee1d7869300f64a642ee8d2683c34a6421785f30cf501ee2de8c63075e001c3b992ff00f61a4c12281e10dde0d1433e85430a8a451c418943a83c3001c1d785bd0d264bfc0f0870b891600f20f0c2450ee60d140f0867d0e16150c2a2935103ce50ea351c34529451a4e63185bd058a1a8c3c28a3b144e284c53b89e1138a0bd44b88cda8cfb37a427e85c680f70d1400383af0ee619f49d882450b7a318c0f08693007a122c46d86b31bd240e49a8807b28311a4e1228e390e0e451ca5186932072079c9f1467d8b7a0ebc00387730e1e19f26bcc9ff141228044fe8d79140d2bfe5258a3914fa29d46bc8a248e1f0ebc6ff800683c308ec0eb81e105b916f61d780070ee61904a4b80230b7a15fc01e822f0e1e0abc39981b30b62082c386470f875e001c3b98641292e16f42bf803d0046318c117857f0c821dcc39485b10e1a1c3c4aa81af03ce05922dec007075e1dcc3209497004638a411785bd055e3cec0da45bd875e38a411780070ee61904a4b802318c616f48649283215a38e40d781e726a2485c34945bd875e38a400387730c82525c01187290b7a036457f87ab25312bfe0038773215a2bf635a92988b7b16f428c935100522bf22dec22f0c821dcc856870f040e0c6c2de8aff05c10c6e01f820712aa0b9416e81af01b20c6a714c007075e1dcc3209497004600f42458de926a208d446d81e7030a06ba711c641164535ae341909c98c70ebc0038c630afe00f46b592989c3f28ec526932b13c135ae33f85d520ed318e1d78633000e1dcc631848b1c46387c6f485430a8a4d446b5867c9c47122c3198773292e37a42a293510d1e08d446d4de9a4361732631c007075e37a470f8e23007a318c2a185451ad64d42631c7731c52318c0ae94609c8b06e4a304e29a28e0c3424891229c47387c31987730cf9387e3198dff8ee613f43944de9800e18cc3b99497004600f41178bf51bd2151406c85189bd308bc319868f006a42b40ac8955035d0ebe00383af1f0933a615a9380875f001c1d785590b32142467480071bd24d441d785450a1e37f694c86658baa06f481e86649beb13f4833864b0e5137a61d785591bd2001c284859919d33864674873514fe29345138a8b14ee310c8cd8d7c9bd34a6420f81549bbf008c0da4da99a3217d421b80349ad70574a1d43af800e35ac1d792989b4319ac61d43af8bba107c8e88543075e395433d813f07a935ae6b592989ae70bd44f04d6b800e17548e8854526a240f420f93689a3317e40f385f499d350e453e46f3949629f45128ce91349001e00384170de6139c1e1935e8de7001c20b858b01ea411c37987671bfd341619e87608de71bcc00384170b1603d46828aaf14de39ac5198a85144246845314d05800e105c2c580f50de600f41a091291c1e39ac34b8a7926020ec430188ad1192) (ReplayFast.packedGroup 6 0xb3c16c8e6b0d1a090460b83af189f13dc83343af94162a144ec82f5031a449447788f5101e1e741d74c17855e5292120c68d048207ac0b192150042305c2798e70982f29e47358a0b148a305c5318c591501305e5119407135d2fd605d858d0f6a51c49f548a99152437205dc0bb00792ebe13a8bc1249d05561a1875e8177055405d8dc525912e9e52f899b13de31bc5204b57933a29845218c6f13e123f6504898f140227f42f4c83113590c6e6278a7c82ab15048bd858111c502ee05d875f06824b2205dc7b50d2e083410387610b160c6c27b85e900e61cb405d805b04fa2dbc394906711fa1c4c5ab8f331cd61a340aa819f096214842a38511093210041d8824705c20b9c3a588ef101e22b4129860313ad2d5e1ea864b16ce12c4595c50f030523f61c285d70d1a192c0cf945f080200cc24c45e98e5212dc5958af086370c6c38985e909e628bc394872d0d1a067c928825d096d17a618d8697041a255410082070ec2162c1ea80230e261d843da8a8511fa4b2412289d916ae1a3453785e9033e49441c487270a2a06ac8da82e08bd339ac011872b035e09f409e8165236a00bc17080790a2212e41c585e9114e205c8ce8a0a96af18ec1d28d191c55261e624824691fb503412288fd03060e9428a850f0972126e8a482e0863708343b087b5130e2cc410682070bae1a343da87610e22261c011849b25924fec16e82e50a2a0c6c64694b9228d0c6e100820d063645240cf84b8930f0e1401085d70d1a261c2798335033e10043cf84b0930f15642eb8986966313cc9f04b2b8e522d9c25b47b58ed61ed48b18b15807a2bfe2c68be695532f3423d8fce945f18e459848ed94f2236e5108a45137a20c44cf47b58ed61ed42c6904715fd1ed6517876b10521ed4595803d067e1d841c2875f04021a5c58a8aa90bae236c4768b8d11f92cae2ee8a2e962b1504277858120fa427c87f4affa2361d7257ed13300f12bc6346819e945f28bc2c68419208e3562517c76b145e2ae401e4a2f905228bc15a90ff007a2aa615a876b067e33a4116837901f604ca517c7b510521dac01e833f20fa1d843af858b0d2e080446d83d511da2e3447e8951874a3bda47eca6f1cd626f453c8ce113b222ac5e68cf891db192c0c18b670a1e12e425891330e4e494a46dc829073a13cc5e992508f6b1dac3da4831876e520233ec6c522c90c5e361831681df03bc33e46d181821b440cf41e58d8a199a07bc51f0a2e03dc0f245c590621712446c5db0c2d20c60d480c10ed60cf4a1890468fdb28444e18a2520a229a22e2c1a91062162c04c80c10b8a18b431780250c42163401e8341225248042ed87210e46355c3f6487d856223b2413ca45260624922e2c1a91062163406085c50ba60d8c6ab803d161a0df430b817d1ded1c3e1a092008b8b1c3c0d488310b1621f404c858d018200f43668341225239bc3af85db0706185c2e38d5702fa00942e28827285117162e2851c90fb06a4418858d018200f4430c6cd078a39ba418c0c10bb61c3c06081a9105e00f40608c4d0be520be1a08fa4905728444e1887d1449209e06c882b104e04d439280c4904f036441590da8fdb4b1ca1447858bb61e123cfc43b09311e163448693283d1a2636586888e1f06a406087690b0241f45f3947a8dfb00a438441a9818206a42ec92988ddf223439546eb82fe4ffa36ac46508d21852368c44116ad06a606081a9253200f436281bf1f7107f610081fd0c2d16c62d885b70e51171e10182070c2d06a60d480c1007e4ffc23284690c2a18bc0bf41a98182176c0d4442d949a278446589a6835310b406081a90b8e4a62345c8611475171e20e86c320c506a606081a9085a4a64357909d0b7b06f43418660835306a494c442f883e39520d4c42d018206a484e842f0d0e107c01e86c51ca910b606085db085a16f494c80c10c4e473c368442d8182176c2de842d28e61c4a216c42d0b7a4c2c06085bd0daa1bac345851f0706171c9a046eb818218842de8b7105b247446a18abc8dab16f4368c0c10d270d8c01d8b090c2d1a2e10686d08b8f082430e45bd8b7a030431385db0b8e1ae4344c3cf0c29171e06086270d12171c1c1803d0a3e1aec06c86170aae07f4221843b0e111a2628b867d87060d8a2e3c0c10c4e0d8a2e2cc6505c116f6060842d236e17142e385bc8be70f3c55445c7807e34ec31085c7299617d421f81c328a9171e36183cf1dad171694c91b7018217146a1842e8b8b10bc81e80d9227e196428f45bda532350c46c451ba84e145a217d10f007910b62ed80c087f30f1485f43638c32255430a40f587a24c02077c46308be1852060c0ef000e160407a907d0ed21d74584904706c613e4394872d0c7218fca3d84870d8e171c2e7868d0a8a067c09880c108010d8e00380ef0b0203d43b4907d06823d8400380ef0b0203d41b187690eba1a5c83e9047299237d41fc947b0d8e118c22e8e6b0a3635e429085430a8a4d44a20943b027a055c2168d89115a179433e442d919251621fcc5810eba1a5ca3d86c708c61174735851b1af22bfc29092c1224a23bc434925514650ebe1a8821122c207aa1b6c2b116290d8e00380ef0b0203d483e87690eba51ec23182d78a3e0b5c2eb8712835300cc2a1921681df001c03d857d1bc60f0c94c800700f615f407a8de30706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x641f28851109e35fc5e68ab71192533c466cc7b0bd5011e23d91290246011c52089cf0cd6412401e85211561011e091808b008e19ac99d89d5119a43ca023c12308f6011c824852115624cea023c12308f62754498890f129e345c47f8697179a178c1c585dd083e0e24023846507a9245689489a114ca291c4ed8123051223460458baf063a234211fc245182e0abc38991c7047e1c848cf485b90b629e247fc47b1122231c7ab85a90b5632042b3940490b702ec3b38e6b0ed2216c0c689d91502298c47eca21133e291409183b718b2022c1f48697211e2eba42dc0bb034205545108a45133e305c8e387670ed20edc1f4855928c10fa65d08d2d1d3906860aa80bb0ece1da473681a107d223b442d899d14c2290c4eb8c5b11a7048c04588cd863a2eba42dc0bb058a1da442d893f12d6297c4e98c2d136d216e231885b131226cc4dc89af1352048c045866b175e316418e8e3690b70b1410f88cd10b624dc4ad89cb185a2872466c949125e262c616899a90b705cc00b81950fee2adc6e9827288c744a456e43e982aa09145ba80bb0ece068473687691cd6236c4ce89bb14c2290c50f8123043e005c0458c81168a02a20d0ca7b1342291c5118831137d05560d0931902aa068409b84f70e5e0ae405d87b50ece1df46b092771ae20fa45a48a0a87d305540d0813709ee1cbc15c80bb0ece1ed43be87691ac249dc6b883e920160bd423189e913e227d44f289ab076e087c0b9885b063a1d9434b90ee88c705540d0813709ee1cbc15c80bb0f6a1d9c3be933c82ab068498c8154838317547f54155834204dc05d87670ed21ed40aa89f914fa2a245088a69134a292c18f8123051231a404588cd104220740e08bc7106e29d40548bcb002a270c23188fc87d313cc0d08137075f175c7f541558342055427983af178235641bf9250875f13cc0d0813701761d9c3b487b500420fa48c48c9d0a2e151c24c82cfa5f243ca0aac7b517ea02ec3b493a5059e46bc05d87690ece008c3da8c4902aa234c87983ae91a74be41d7c3d511a50b3e05d87690ece2e9c01181a10f6a318c1d782cf0eca1a5c39c89e913e231644f248fd855e1d9409b911b007a255447f42cf826e118c18e82cf04fa1ce44f4898d11fa271a231c137055e0b3e97c8343007625b20d0c0bb0ece1da43da858b0b1a1d643aa82cf08c61df427b89df007a49dc15c872f150a107c9fb8549238e04d448a81a1231d24560dd8227041d118e3be84f72016118c5688d710c72314a231ce8d09ee156420f873913d227c44fa89e5076e118a3bec4f7231601d4158877d09ee0ac454e819f0e5d118e665852127ed0b3e3da89110f6a02ec3b487670ab2162c3aa92c9059e17547298f8b08c627e45448a69134a292c512812318d211ec85785a888c702ec3b493a501761da43b3858b174e1ed42ac875525920b3c2ea8e531f16118a167c2cf12234e144f142cf859e27e44d28cc514950b3e5d38c6320162d5c2798739122224cc4a989e913e226344f78289024631944e382f51a1624541678521096a329c02d8c94922b23d461089150f3a019402e8c5d02922aea632c08b09e62ef44d581731ce9318e5d38d250cd6297c4cd890314812d5e80584638e7227a44f889e516ae26321d7cba7075e118a629c4f31f160eac7f58547070a12641ff4bc189e62ef25d3c9a114ca291c4fa89039b0e347a1f4ca85141605561f4815488c726744dd8a4313e2361c1124155934229944fa89031782347a05dc1550176316c23180ba96af048c1db847b1d3a261e69685a882ab02ec3da815528b61d8248ac8ef11ea203c3ce919d1a41055605d858d122a05546278b31004602ec5ab85d5130e1c4a5abc31d0f6a16045ab8c6302aa2cc45d388cd93f2284453489a513be23345254ba78f6a2fd405d875b0f6a0d0c63192f9007608140ff8b570b02314c6a48ba70cd22af25d3c02316ae318c0aa87b518ca1cac0d5813d02ca079c0cf84b900b62e9c2f288a7102e1e74690818d04a931960118b5702aa02ec39381af02ca079c55e4c538e5a107c13e86630cd2090425884b70a42016c62989f9142229a44d28c6f1495314e5fa82cf184323bc47a880f0f3a46c46904b5798c6055405d8de1191a04dc2c683d516ae24566d8875e82ab02ec0aa891518b52d9e1db847b2319245605d815508c74dac3ae86c728f505560aa84ef0b0230820aac0bb18a61ed448a8b67026e05546b0927718c602ec3ad8463145e4ce25b3c7290e5613dc15d446388c613dc394864b16ce43c425844639ac249dc15d872b0c962d9c87884b900b6118c5fac73913c5245663180bb18a624545fa91771d860082631c58b2631314e3af90f31b61245605d81550f6a4be45fa84f30e5204dc3ad8343040a24542d684b0922b471c2a3850f1ca612643318711070a100401481e712292fd63da92f907aa02ec3da945b16af1ed43ad8343040a090433d4155817651c490486b1164216040aa86411ba208bc01e48fd8246022c5d74155a57e02ec590858124121ac43af8e0928e21ed40aa820503fe31fc34191c7048212c425c805b09ee23f418d846396ae0ebe39c89e913562794418898c859f1ce489289c684830dfc1c0866681771ed405d803f0b1a51c43b0875d063a2c2434b845d08c64dcc28b851f0a42471c2a08bf505ae) (q (ReplayFast.packedGroup 6 0x2c149ae42db848a3ab446e8d5d0712147430882db041e08444d044458aee011c328844506fa0e04977444595ba011c2c0834124021c9c2bb86510d9a3a242ed93870706147406c84449343298c5108c8115011ed661c83e4888b1a343c0844523f608b4a0080348e4f471c2a3851103724d743c045778f6a15dc39387b492b7174c2fa8d1929965182446c0471b5a1b2c417803c8e4f011c2c68581111a1c9c35b8ba9007a1dbc3ac86fd288e12e402d85db06aa24de5058a83152a1c6c46b8bd1126e252653a92e3166524de75688d717a224dc4ef937504a924de4ec88e385ea2c9237ed1c70a8e14440dc822b092a1bf4170488d8b02163402385d31a3217e41b1870302be2b74586878582fa4962393c7270f0a0cf40238581097212c428380bf01722b742ed80ef0e2607f428e93c306e11e1619e91c70a8e14449ae81b915b91c9e023858d0b021e0447144819506298c6768a20834317643608d3882c729a452589c313f2256c4d2404782c613cc023862d0e521da490481a10d960f2473741a1873a12c42a38499078a0ffa0b1c04702c6162c1e8921082c7011c0b185d90d8224bc731858d034200f41be9435048106860b1892f008e1b042ec8e531cc9058e02381630342174c310871309020e942fc825b048d120602385d30c42355c1d28d190bf217d477b91c703362d8425c90cd128601e20d0c04709021c9c0d08163008e2bc41be85db0e2642fc15782468e4f011c39390e10342011c57887850f6b20bc344c5db0d1200f23c2c1a115e2011c2bbc58d0aed1c9e02381a102c61c943938aff0aef0df42ed83628343011c0d084818ece189c35b85768343068402384810efa091c0f54481890212dc0b1804724a209740f54481834245ec0b180470f6a13dc39287271cd620ac2bb8697090115de57f875f0bb61a4a240ce8d0aed068695f804722f6058c3da8481105e1e142588e6b0a4225243be82b9126e05fc3918a851416068434b888c929312043c287b502c6011c4d98948847f08fc4e9494991fa0aea3c2c04702c61c9c3c24481808e45ec0b18949096212dc02d89a10efa12049b59430890314442908e6b0b1a15640b1827d008e1c8c3ac93fb007a1c442e382e105ce120447788f3101e1e541298f0f13a526862588511238e12dc3da89a113670abc92849a1857609744c4c30b15f62b724a4c58d008e1c94471cba90d9a2b720b1c163074a058c02388d321fe1ed41bf89a109ee12a447185170b1a234c4a4855910560b34488900b0e722ff44f748e382c6011c46989a10952238c1be898893432bc43974989808e2b74366834128621c84737416382c64b222bbca1114d2292c51289f9134a11ec63485770dc125b61c18e6e92d729a452589c313f2269418f895b9b0e3eea4a7c6cb1bdd234e3b38eca90572a245d38a0c859b1fb453a41eb8bb61c4a0b1c04702c6174c3108d091aae346439584f71dee471c7d8875524b251e40be803c82c70b342c6942111a60b344a780470b1a252487f88fd008e058c2ac87b515ba1b341a092010e42176c0778e6f0b8e07f41d881eb1eee12e20f5c68d1cd614848e381eb05ce20ac3a58bb311e5253e39684b10eb24fec1229250929318bc3958755007a05f42ed8fb4859b011c16689318d6e2c1a166c8d31262011c47e80471f621a340b189490bb60b324a4c82f0eca24fe365803c926f011c4178b149263011c317878491fb176c6ab423f85ea08fa469d0ff008e1ed427b90bd004a05520d0d48b118e2e6489289d882ab23448c740bb85262622023c155125e2a140aa80470b1602ec3b3892f24220ec426e87b51b1e15ac1c1877d0a4206842eb83a526ce433c707805b0d2e282c53c89d905ea09fc1298d3310250686908837d219e016c7358a0b13b205a617a912504fe3a82023c04702d213cc31c83ae82d305540238169034229e21f4ca7b1b3626ea0d0c0bb0ece1da402381a113b21ed4505815504fe234c5b08a8111fa4f143398671148a28844cf91bd076e022c1f48baf0ac6159c1938bdd18ce2f8c72548fd94c609fc47e48db811640a447248d381761d9c02381a113b21ed4505827f05ea009446d84f7148a28844de83b702e631cc45588b317a2208c3ce825304ee473402d90d8834325f40aa404782aa1ed4023892f1415011e023815501761d9c3b4892f09e60b1473581a10efa2b445378a7911a625044bb89bd185a2762469c97114e2276c4df82f51b6d068634684f3034249440cf872f04fa39ac928838b14de178c4528aed178e23c44cf8a45237a276488c91250eaf016c29084b4834339ac5e08a8114f239b453784f3137a05cc53189231282267c522808b04ee206c40e8bcd26de14847f6404782aa02ec3da80471416316c3ac875711a651ea023c0bb008e1d9c0d08155125f44a448ac03d121f163436388d38bba1bc2468c13501f246ea42dcc73029e4c5a0d0c77d13b209fc17a868d1cd613dc0d082b90e5e067c25884b70a42016c11fcea1224906867358a6f1b6e26f2023c15501761d9c3b487b5004606840c3885b2252061411f8915008e275c4ce8a611486316c0c688d2808f2b0c894818d008e264450b89cb02462342023c18d225211ec0238949125e262c4ca899b076e19ac68b869b0d3a243c82485211562453a487c66b08f6046c09087b90f4a) (ReplayFast.packedGroup 6 0x2e6406d8047005a03c453c8a2114de276450592bd224a35bc11a86690bc212bc09e80b2895f1a5c7078709063a11b48a6860107c102ce30186050762059c26b84cd277602cc0d644a9808e1e046d6876116121bd49b14049846a055c0da4011a59202fc2a391c701b6004419e83070092091416e81d9195e141a024c04701b603c405f91c700220ff419e852100910ff619e83698ede1d82024c30706920b1402489d906d20f4e2eb83a51a310da6142871b11be1e5446a8ab70692193c11983d314c63bac8e185ab05660da21e9c2850e36237442a83fd11be1e545798a79128229145108a6315023d3c78140499cd61c5c46b88dd11aa237c5cc8af312421e5454289d914f21d2ca4d8ac305fa29145108a811dd6350459783b718c207bc2d580910d51004605f8547238e152402383d3095212bc0088245228e4c7c133809902ae04d4012940e8023036c3a680110dae0122008c0db093a1bf418e834100211bf606d80470f0203c43b18697152a4c9438d43d3808e02fc2a391c701b61bf40168703228e09141e9871b25ba09f48b643d391ba2bcc53c8a45144244ec1db83d31baa059c11a938302ae06bc15680228e07036c3814049952a1c6c46e885500911c0e54a871b11ba215436b874d00934c9453c83fd14162a5438d88dd15e6526c46a8921156e29144ec90c7165e393402446fd808e02fc8e381c70a8e036c24e878114161bf418e8341002209148a3874f0e062a5c98f805b00ea19423a7ce6b0e2e235c46e88d505162f346ae885515e62adc49083fd150a3bec13a8a79128229145108a8114de024459788cc874339aca46401194162a541d0871b0022235c46a88e117a22adc3ce8a63150a2764a4a8a7905ea493c49c803d02f2094c65680e5023601542238f108dfb03c43b046f7804a031205fc0bf01e2146a328c71b11be2f1c9a743a18e36235455b914d13b102fe078851707061bdc078851706fe2a4c07883a10a2e0dfc02394470a320cfc25c84b11ede02fc05c865128c11bde2b586f5a126135a1d0c3a101e2145c1bf8a930aef1afc1eac3410ec90e8601f80f101b6011c3c091ab0eb903c60238a8301e2036c023802d0b0216341d083d500790e8607880db008e00b42c083a1238e071c290858b0ab22b740f68577126e1c5a2bbc5810b1a1afc1a086fc87434b2402383a115050f5635f876f046237421d0c0f10b1a0e843b7947687430f5493883a5074209141c087128a0f1c5c46e8af307a50e8606c838b01e2036c023802d0b02163454a871b11ae2f34a1183a1092a00d456e822b0e1219a494743d581e2036c023802d0b02162c1ea84b90962141c039868f085f175c2fa43d58b02162c023944701e2036c016858d097212c42838073017e02f454283d5006a0f5424a8a950e362374579942307a6104e11a81b503ce1c221eac03319de4af21e9ca79148a288482d89bc81e3036c2c5858d07aa0f4c59580f0844f0ab48c840f187a6162c023858101e2175c2bb871281e30f4c1d283d315ba12e42c580470b0212c428380bd00e602fc06d858d07aa0d042eb80f10712104c6d48781006a193c3af8159044e25540d540f18bae03c21e9c3d32591069654189f313b2069450543d3808e16042ac83d30a422a0c38b8ac311be1e5477643d3808e1bd41e98add0e22011c9b585811d12162ca2384b90962016c28380730d1a2a0c38b88d717a22a144ec828504aa238c937813d14160b9c9e686f705bd0f4e023936b07a61a5c2c08e6b085d0f4e023875f07a61bd61c58e6b15061bc6948871687a72b7402385810f02162c06d858d07aa03c61c4851508264d740dc8ae90069036e078858b01b6398c36085d90b1620bc378803c81b703c41e985d301b61adc30f8e0f17fe1a4a06dd22d07a6174c07889c70b161bd43a7854901b618941e886148deb271c52343d381e20f4c37a86b725661dbc54e858b129d2a762ed8e0f0076492a3a7c58b0e9d0f4e078858b105e00f41e984cd09be3612538ca7513be31ac4e146f581e2271c37a4a478b1627560238dac938f0f4470846f5a592011c078858b1cd636b434b842fa91a2a0a078c6f501e20b6e2a0858123a103c607886f505b6398c37a86c105b6399a078c6f505b6398c37a86c10bb20b6c0238add1ca610bc497835501e2250e20f85d903ca39ec102904c885f1bd42ec86c11ca60b6c20f8f8d085d24d62e9837f0bea250c6d448e79506239c7578b6281b7011c4d0817f007a036c49a925a937f292c6348a10937317bc0cf49a18d9a3e94259c75d067e1e02078c0250bb603bc7378e610a3a0df425980db0132511c15e850701e2031249bc8df0f2a400474693a7125225145348a4b142216942d194ab024211dc771492f8ede458a473cbd11d1a239c53a46f585b64b222f9cced144915de1d29447048d0b6e497857705b61adc2f9882f0eba1bd40cf84448be715dc16d85f3238e143c35b85db26d62b745ce81b904561bd4107819f0c220e222f9c2db0b0215dc315861f008e4dac5ce876f0dea067ca2384b900b624da16dc04705b620bc2f98541127e36b22f9c82f271911162ed85f300790b6e56e84450ba61c4c12280470aee18942c086cd0682480439383a5097212c428380bf00e602e43c0865102be17ec16d8a828ca30c1c114837085b719a416d85150826))) (q (q (ReplayFast.packedGroup 6 0x13d47f8415581e202dc2bb4133816e0552061c629005902de008839d15ba02dc06192c906821bfa061c0b71c1a004460d813301e212e4061876f04620cfc1bc826106ed030e05b84b90022306c2c58047018502fe05f83848187016c05f8a82816f119c56e80f1002202dc31a85d71fd617e468c84f5238e12e48a4815f045e030c3b7833f15f9030e8e384b9259203c41178f6f00b6011c2c5801106820b8415f8203040e2a0a05bc0f10d7e004402381a50a92471c287822b103200b41f6876f067e1c1c014837306ee04cc06180b7096d0fb60d28549026a0fb496443ef857a03221f6c0f1034a471c115850f0a221afc2c58011008e0d040dc93fb01320b84107871110320e240148167005a0ec438483eb07da4944066827d1506375453c41a581e2162c0088047227212e401780f30a3a0e1c1c1816507de06943b78231067e44ca1f7c4b900b6004425884f501e21afc023834109361d7c0fd82030ede3a3c15f802d035a4cdc16dc651150503c607882db07de119e1ce801088c726fc4fc43f78052468a1f7c3ef07ee03c4731891501e10fde078804707e71b24259876482ab055400843ef87de03c456e86c91a910fbe0788e6508c603c21c2ca6713ee283c5248c6f134503c607885410b02145c1bf80f1268e0042185c6230ba63462078c0f12591060e1598c0482ab0fdc7d940f181e205540c18245238e0c2c10083f3007905560238a8300220e7407882450306471c18582010a8e011c0aa88fd0022306c01e8f9315560e1438b8dad11be11745e386fd02ae5294657931f04fa4d5a100c3410b69060e0aa80f1048a145ca30830b284e391486b40f1808e2a0c07883f302aa03c400883ab0402011c1f78547238e36b434b86cf12fe175c0dc87611a321e0431e935d1d5a144c46e818315e60ec44ab43f380220eac2eb8aaa87df00441d5862312b503c602380f11505080628c80d9227103c673580f107de080473591c7038e14840aa80471b5a1a5c542871711ae237446a88df1732357455b8bc70e96276489282fd050a2b0c97e8977150229bc3718f1518d6380a1f7c155111a0fbc023801102aa13d41f98dad08ce117438143f3808e05543678dac87df080429085490a8e39ac346871711ae2e6454289d9224a2a045378a0b1e6e04f49e642c1a25e277a100c1550a32036400886f1227105560238155150507760918289223105561608155259214448e382451311055696482c10a22151c8e3801104020eac0aa833d26ba4fec0ec81dd0e2217ea0aac2c1002208041d5815524a2143c8e380110756175c68c83ef03050556160820100220eac27a84b70a1e162c02385d71fd6060c31e83f319fa0552160c01104020eac2c58f55097213d41608e0d0e4e3984327875b0bae36a23adc63d0e2e3a6c46a8ab7148a29e44cf928b13791c9e100897d0583080400883ab1eaa13d416089d9150a27cc4cf82ef053a49ba160c20100220eac25c8f5509ea3dbc28e8add0706011c1a087270756126c0fd81b909723d5427a9139229203e41b88e2b0c7a0b02393c0470f0200441d583412182126a327c6231269081e96e88df178e235c5e88a950c7a06b40d9813d002a09544e7898b0116029a100c04715062b74008839d040e193c3ad820125921bfe12293fa8403081c2c580110c9e1d547068c1b04021d6c25c805b25921bfc05f42078c9e1b3410380110eb61a5c393839d1cd64b2428785110a8e14849fd935d05c21c4454a82e70e320e2446b88dd07622e64579874b119b180c53e472780220e74964864f040e00443ad849b896212e427a8f6f0935193e56e864f0e4e4b2240cc5db0e9d1c9e02383410e4e1d7a378c38b1cd61bc2215c42b084a168a3a7c3c507111c0e1ff8401003e192237ec6490042100a327c011073a162c2ac84b109ea50ca283c3410f021d7a078c38b0de102fe9078650802303c400880bf19d503c60788507002202fc7314507802202fc358890f095351ec3b243d38baa3462078c3d3095203c401e44af8c0e2bdc6a044a9817e004407bc41d01ed0f4e0788011267e02fc4ea40f181e202fc00886c9067e1d92078c047017e004436492d681b710ac1f040bf808e036c05f8010813f1c5c46f879511ba2bcc42a894514d228945258a89121a0edc6ed8f7b08f61a6c1f285a9020e027c35440db87a600442ac858b01b603c4231945687a7162c2ac801101b603c423183d281b7036c53e801108c650921e9d0c3275d03c651290c3149502fe56e80b3a2524d6a008c0f10022150428b83831c220044059907f259102ce0238a832592288406d80f1002202fc059927914f229144cf871711aa0b0e4908d3e817f150428b876d284e0d04a2240b380222a5454280db14f2248c4bb8a4514422a044ec8a0b18320bd446b88dd11aa2c945e88af3156e016c8638fdb09e2267c486808b23661a6c4724011808e2a0c96480b3002202fc8e380f105860cf495c931528310b0e00880b3048a1c4c05f8547228e471c0788047070249746c784ab263e099c0ab82c2816702cc964413f84662062059c0b3008e02fc0088547238e152407880db067a0ff470786970742175c1d2813f1a3200f4327871702b223748f793cc81674b2402380bf0022471c29080f101b612a40168a8507a62a5438d88d5156e2374579885511ae) (ReplayFast.packedGroup 6 0x25144fc871711ae237446a88df013e2d545798ab712421e541eb84c109862cbc57b808f01220b6c48383dd08f2051412481a50e2e235449084c111ba2bcc59784c301e205520a2c9291302277c1428f8104e61ea41638145058102ce02380b3008e162c894920b0e2e011c2ec86c90ab2235449084c1076244b41018fb887d7011c0089129278d0dde008858b06ee1564023912900a20fac1f6d3c72416244436b81ed07da2e24103801307722a6c46b88d511be2d5455b8795171e4e9c8184207840e2a6a1f6c9ed1266254c4f889f927aa2a6c46b88df040e2d543ca83b9076e43e4a5585a30f2610ac66e43eb83da2e241f5871711ae235446f820716aa2e6455b87950026482c1dc8911171e4e9c8188135971e27b44fa89f927aa452c87c94ab0b4610ac45b81350ce64b6a1f5ca2913ce27fc4af891727360a2c38f88d5156e2484139827502ee023c048944286ef011c894837726b6011c1f583b10bb20d54894858b0ab2081ca0a871a87d7250c786438580224f1a1bbc0470bb200442c591290ab21e04826820925aa44b433483b1040e1c5c5248a0f13ee2a3426082ed1c624b6a05fc28b04e5011e0088047017e03043b59162817f2a0c2c580bf14890c661b9837923f648640f480fb06310b6e53e8a690772168c2d48ca7012214cc35440bf817e004402381ed0ab202dc100c3491282298c53c9303013b1c5c46b88d511be2d5449087950946130c26085a5013a0ee4083925e834b14cc66884a2817f162c52292c915061c5c05b8011008e1b34497833f0ab203e4430855911aa248426083b1017e130c46b8b55171e237c3ca83490c461a340cf81a515022a144ec8a630a6229bc4de8f810536312c620894c834b09140d240f995024c0c24040478b1a004402386bf01f2030419087670c4e08240ff8bdb0c3637441f58c2e826b14c48a594ab07ba0bdc3d440f9a5922a0c2c58a450022011c09a83d701f200b436b855904020b6c38b8a3303da235c46a88df179a2d545cc89210f2a2e3c2608fcb274e2a145318a0b14de4c0c8a592e9208225ba16dc5d712f61fbc3cc4201a71e00442ac80470dae28cc09a83d703da235c46a88df16aa24843ca84c109863f2c9d38a63150a14c487c85a30b4a10ac224847f020e2ad209aca830b1641cc07cc047026a187c430858b008e04d430f85d3002216341b183b106aa15641be82010e2630ac122825b01f208dc10392dd14ce29245078a8d1136268a11bcedb13cd08062c68047026a187c2e9836306fa0d5477b4135808e04d4100420791aa2484260920a8403162c0088559146608045398a41140e297c50e8a75153614c46a988d511be24843ca8dc7098108060088a3314424c0c1c892f6834b176c30e83890406145417241358186218207cc0250b160044280918f026a03e404c922a808f0044023813b8b8a4b2205bc0111465011e541858b148a011c09d85df016e092400881ed0ab228cc38b894112ee298c5058a7911aa237c490879509861304621914b0772055638b88df0f2a23544908ca70122023c55187c5108601b4606842b072d04ee2c58a450022156405b871711be1e549d388d51242237457988d716aa07b45198b8f0982130c7e58a8114c6282c53c8a6f22962cbc75c80f18122023ca6389070cde051c64440b7816e4b22023ca831502276400885590b161c5c46f879511ba357446b8b551786011c0f68a3314c629145058a791f020a5c531894112464c0c54285a3295619748cb88b6808f2a0c05b8047002203c4311886081e3156438b88df0f2a4e9c5198a6313b21c5c46b8bd116aa248c4a08a0b14de27cc09d8f81052e0ba40a481511d721ea459280630f0502fe31890d2816f1b342834047a592162c2ac85070d9a2a0c50592eb1535004600880f1008e16043b69168808f03c402386b1016e02fc8e88046826700fc71d85d90d2502fe56e804701e202fc0088047073a44a473240bfa38e143c75440b7a8c6471a023c0f10022011c06180b7017e35d43b7813306fe081c28b413381e202fc3b781330022306c0aa91c7046e4b24187833d22620dda0aac0b7017e145c0788d75284d02fe008839d008e02fc00881331836055205fc0110266306c05f8547238e02dc02380f1018609148a38201034a00f435e8245228e080401e848905b64c7c1fb81df0e110b6e02d84ab05b6102205fc0b70a2e0dfc07880bf0d7e08aa05fc1330972016c0088fa1297e011c05f80b70266091425c805b00223e8470694bf0a2e011c07880c309521224208845f080600d48a382db80424e0c13e82da857f007c89b413380220e740994207a38e08dc612803c82ab02dc1034133a59202dc078815507fa04ca0aac04701e2004406188870bae2fda099c15501e204cc115c6bd007904ce023801101e202dc099822b02aa0afc8e380c3007a12241f6838524a10fb601083c108050e16244841307e2509c235422b816e03c400880470186055428d854909ea04d401e848908120ffc00f83b1079208ac7c982bd00b6098604c80c884572a0c54a871b11ae2f444a492bd13be29f49ba8b1b1385081e10381a58022136c6c7415582aa04cc2a480b7008e004407880c31ab20e1c6d48047002203c406180b702aa35641c18d7511ce069404a8b43040f2a0c96e88d5156e474c7468462834b)) (q (ReplayFast.packedGroup 6 0x235c5aa8bcd11c227e44a2892913023ae4a53809f15460b04852827b0c02034a103c02d00c202dc0d2841d0d8e38ec2ec82018c8e4c820e1c1c313d9073e3b290d10ec1034e66780d30cde3ff42f241c393f24f5425189ef0e2e235c5cc8bcd271627d40758200817f2a6c46a8ab7017d05562ee8ae2816f018401681a50d8e36b437c871116e9018654192c9148a00b4030833d016e0da454040b78022018405b8a33150a0cf41a4805114c6073c0aa8305048a2ab416e80d9200a05740e141558a621c5c46b88dd11aa237c5aa8af3156e24843ca8ba5094629e44ec800f02aa4c440318003050a530c47284bf0c06181c34e9488839f14c436b8e6b0e2e4bdc46b88dd11aa2f345aa8b991242128c53c874b02aa29bc07594c303de2ee41c981d117b902de5428e8d005a018405b8dad0d960692078c7ad0f521e2c078808f1fed02de35b876f0eb9018654192c9148a081c0e780b7141601843a6828b0e36235c46a88df16aa24843ca800f150a298c29890f929864c4453c8155051632ac02d871b11ae2d545c788d5156e2374579915513b204d414585df15461ee43c9884311861aac667878b011e243413b839702e6108c4de815b263d01865058a7905161c6c46a8921001e2a14145871b11ae2d545c788e10f3a237c3ca88d512422adc46e8af317322cbc531853121f232ac4bb8a6f22aa3ae482083911f8e018484282ca80c30a2c38d88d716aa2e6429890411d7225dc65588d51242530c55b88dd15e60c9c0308bdc839f4b245228011039e02dc01686b70eca0c741038717013a235c46a88e116aa2adc3ce8b8f12ee298c9818a85141644ec2519155210a276416582c714dd0b2e5cc8b551d7241043c887c904ea2bac047806c858f174c6ab4207948a004438b88d512422adc46b8b55040e1b5c3c08a3314f202745c7897714c6282c0aa82c7063a4082163c02d0ec1081e36b81cf8f0200b45f381a580a200f20c4d0891cad05561dc8188826b05e4193827280273f4c5c786e30dc2421c8a0400f8026003c262893a81e30f743c1808f22410276009800f214a24ea02bc38d0f6d0146016801100a2030436685c51f4a082404e4051805a014402b833f0eca1b24541405780a22a34016805706824cca02bc7610eca1afc3c0405180a2015c0168e6280af4b24028c05122520d0402b86bf1c1e291202bd129150200b41a0801100a244a402b8a451c1e1a5c519871711ae237446a8b551aba2bcc55b8fd301e2175c6ab89d901f30044981802d050a2b5c49180110c0618141d88b432256020407c8275089e4752078c71711ba2bcc30183b122560e8202bc02d105e44a453c4051802212f4163805700a244a45414057858e0044016850902aa04dc0d293c7059635d45c4805720161ce46ba89e31536235c5aa90f9071620fc4f94057897a07b44c08929128a29a44fc8a1105160c7c38d88d711aa23845aa87c1156e24843ce8c691b9a09d4a61908502ee023c48382070ac60f743d780f10fb61ea402b8134839342943008276834b0b1c0168155097a00440f681c905961b5c6ba83ed17120694805933117ea1c5c46b8b5521f20e4c1c88531094623544908fcb0ace158c5c788df0f2a2adc46e8af317321ce48208953039e0a2c030c061058223920d2c9811252251453489f91422158c0d242cb805a05541f992c884034ba45dc888503a21ce488841c9870a0556016834102aa1afc3b24155802200b4163912902aa0b2c53c82db14c62a04505912900221c5c46b8b5512ee23544908fcb171e23745798d5d0bbe00b40f68b2f07aa1a5c48681c904010b6e00882c72252055438b88d714f223544908fcb16aa2e3c46e8af31aba00b41a082cb0bbe07b41a487810ec61a5c561897715022cbc48686050c0607240a242cb858a39ac38b88d716aa2e645c78a6305960d244bb93ab26062a145408a6f07261d2c644888521063fa2165c34124650b1e01689a1105e4b244a181328583159c25f808f1e5d07d63f381528393159c3c98aa3108e52dc6a9859b276e3c2a0d2c28b0e3e235455b903082c732748fc4155802244a451941458772428a09ac2eb06a2072416540f18f5e1f2438d88d717a214bc6558aa500da04e4628409d8bb64a4c30e402d805a2b72023c6210ba60d8a001c71719da235c46e88d511be354c5aa8af312421e5421584a3098613046538f590b4a02441dc80e50d52011c0ba8002808f023c1dc80911c9e1c5c46e8af311ae2d5475c80f10d3a1812016c145002215642c5858d03da011c89486c9005a03042ec809d064241343b583eb0e7227b4499895313ea278c4f493d502aa0ec42608873124e2d545cc8893295e04d20aac9f51dae0d8c4f7862d1dd227920a2c047005a004406080b3013a41343b583210bb21b24894858b0ab22a245258a1113f2270c18f8287043e058c0a283b1098221ec411879d04e609d476f835702ce02044ef81150c2e21f415887212451051600880c10bb216341b186d10cf502ce2ec862f0cf9027600880c10bb21b240fa402d808e44a42c5920b07d6011c894858b002202cc0288377067e0d2436481ed0ab24c8c04e876f046200b471c87070e1a0c64236827d0e36235446f89210f2a13042618fcb0b4614c416d409d869207b404f85310e7224cc04e89f0813f2a244c08a7d1252) (ReplayFast.packedGroup 6 0x7c388838116f6100422d803d00760cfca588595091a48720cec3b90c8a126c04c863d099e002c32184130566007c25483c3080211b4242803100661234241843101ba00f41c4822d0bba2dec5568e6b038a15640ce837105ce2a1494f83f6833b1c4408a80ad24d2099c09e819d05ce083c34b84b3179a2e642f283f714e912ce44888c70dc24c9c2d38a64890b104c159848510e204a41e64485856601c4056848489530acc25480ad02520e6c1e644a988260acc4388071073612121f8d32307e228a451b8cb114550fc699183f114b229248b7855b196643f21f8d1fd0e2e237c3ca88d51242235c5aa90a521fa0ec452d8d1121f238042d5400b8022002a1f6c717151d0f561f884a287730fb420983b907a90fb624d84130566007c03880ad07da0ee420243ed8736486401a823307d9126e20982b3003e18c4240803d0792101c22e8b1717ca0262242d2191ec600d2240c17d045a06ca235c3c908cf120c2014463860a441220cc7171519104e274809888231c5c1feca590e6e2a321fbcd1127150fce31e88e887e334442918a5a87db35ec1f5c03f045a06cc01d837087ab0acc00f8871080e10140948439079b4864932803487730f0c04c43a18ba6188c2fa438588ba11a42e74377874a39721b4c3ab1cb90d961d285f48687240c4fd432180ee0ac427b91c1019d0c66143817316010bae4358b5510aa22441f38c7d0b550ba615c90bc85b70b6485e80c085b30ad485081a9204a284c15789e114760ae44d389fb05d225d452689e11426269c51d81a913f60ba461e880d156e31dc0408bcf26a50b5e2ea8a86859f166425e8a5d0ade149c65a42cb93c210b44d3881d106e32b2163c5851a450b0600886671d223fec01f920284f7175481e85fb02ba40d421a8034840f530c52641ad82123dfa0d2c011150d014608d8b3f18ad00b651d93ef14ed00460d2873900a200b400880c10b8a53344f941a5805a014400880c1299a2a12028c051005a16040d68adb034906b6028802d0ee2069401f81ad068643ca0d6c6c7005a1604a31909c834b00b4028933b0b02398a09dc625203101465418051259101860ac8b0e80a30184016858100a236ec3ae8b0926c636bc5a1405180c200b42c080511a0a282a028c06100a200f457f8a79148a2a141459471150204ec3398206827729e454080111466291454d88e10f3a235455b88dd15e6235c5e88b5505160d24223813b04f619c43a18745034a32aca50832905822f720d2d08504e605e40d6413b94f22a041458e6b040d0186028813b007a0f34030413b950a3a340168771150a04ec0d28a79227600445198a45005a1db4540871711c21e7446a8ab711ba2bcc46b8bd10ee2282c223827b1cd619cc33887430e8a32aca5081ad0583016c5058ad51e3e03944cf89d9239a0ab4122911c84f72914103c01114661c5c46a8ab711ba357446b8b9916aa111c103852128f1081e840897712461d2c17c82f7035a421c373834b1ddd06b64bb894112461ea45ee80912025069609d86cb005a16043b2831d088e1dc43b68011150a01442cc8a33124625044bb8a81148a282c89d8a9b11ae237446a88e116aa357455b879d210a3bf4a3c8521094206b42e988b9034a304c51041ad950239ac537839304ea42040488bdc834b2a6c470879d1dfa235455b8abf0fbe52540d28091011645040938356834b429c5db82788277014401e40d3843e05bc7b9835680a32a140288e8c813b1b343ae405180a200b42c083410ec1014654192c900a200b43b88581068220bc707869700c20ec45058b4d14f101860168581168636bc266405195064b245228011005a1db43b88051146601842c08697013a175c6ab8a950e36235446b8b55171e2adc46e8af303da2a1453c89771416276486388e3199e018c4838ab2813b027438b88d716aa2e3c46a8921156e23745798d5d17322f347358a8501a6444c173874b0a7614e44bb8a8114de282c89d8a79232e2cbc40885ea81a7091454a897714de282c4ec8c890bc60bd44968b2480c30d0401685810ec901460168581105e4b22016c01100c200b406080d30d821d743b585c51c7601441a140f98c5e3232069c01102760186069935b00a200b403080f9040e00f2030c06100a2004407c81ad007903e60698a8281ef22a467040d3805a069406980f72592034e0d2802d01a603e4103c6c70dda36b207cc1a500c2081c19e8e0f0d7a2a040698061034a081c19e8e0f0d7a00448018a330bae355c38b88d714f2276446a8ab711ba2bcc6ae8b550d2e3f4c07c420780c200b406981a5040e383c3b086bd0f01081e016841905ad08062e9861f0c29034e0d280610022034c0d6cbab21e62abc06c82d90f562af2069c061005a034c0d2912b035a1a5c35e83a0835b018401680d3034a383c6d6875d002251e420c93050a3e121445140d3834a0f3403040b7848a099a030c0b700c24d6a04fc41d0bb22c2c3238e7b00a6185a030c0b72416018405b81a50d8e43cc20e809f0baa080204fc01100c202dc0d2802d059e0d2410386c721e61d741b083650ede027c38b88d716aa034c39c81c281a700449d1409f805a04dc02886c721e60c7420e8447002228e453e93551386027c53a85d50c8e199c89a80530359027e5348a7d15121c5c46a892129862adc46e8af31aba)))) (q (q (ReplayFast.packedGroup 6 0x7f63138773191a176c94c87730c4e1adc30b817f041207f42d88762887b432416e443ba04a50fc9bf44399cbe28f2210ca25072229d220bc52d1465096e1958a02840308041be825b0ece22f2100c5d30c4e080420b842084b7174c3138c8d0e5610841be8c2b04b61c4a0fec1fd185d10862e98c310401011e10086b9008d013602680aa882f372c3749018882719045a94411812a0fca1fec4dd07fa025475343fd89ba0ff42ac921108070df492843fd9ede137439782b504fa100c20888150f2a104c5488a69134a277c508812306560ff41a94413882220543ca881315da1374397827d056a100c39a892b128e26145098a6b14ee289c4d389e105ea048c6568ef90b521694194832708e214dc1ee86770f51104626e872f04fa0ad402d83f70c161374397827d056a016c20183f71eea3dbc011825305ea29a44d28123065609541ab813d042206bc0b3907510421e541fe440380b620dc40783f71eea016c41b880f07ee20ec3ca8f6f04a6182c1fec2f514d2269409185a521424a642908bb487ef284c4f091b115210fce26e8ea487e319ec64b946287d719b46c543c98a622a421dcc9271a7d0dae427892122150d9e24e84f7204e30a21adc4050812116424c843b1f150d1e3ba8bc4867314a48a842638dc2180c23a847b077507166888a5b14d2148c51c41998b0648920c2c62f0e5505960d981b1046605920b1c01f0566104a01dc2b3003e0f2401d86310902061401a8163047200f4247846b0d72110438441638792061401a803b07360f140e2801f007618c427d81631031061601d8631082102e638883888077061415980b900b6141408a81c509ea13fc27484fb0076002c8b5932307fa1c5c46f87950332070e51c8a4b14b6148c5df41999a2216942b78737170e396201dc2b30172016c1e483cd003e00ec0d9822d0736070c01e403b856602e402d83c9079a007c1cd81990076070e1e084668333071427f84fb056602e402d82630332070c19c83c9079a0dcc1b7877b0416123c384868125310ce60e284e909f60dbc01f820b041206743b241c38172016c1318199030a0acc28283c9079a007c1f981c509ea13fc27484fb06920c141ad836b06de00fc105819d1c721d8c70c93130e2e235c5aa8f3d0385098e0c282b30a0a09b41b38958817302e40e284f509fe13a427d826307620ce41a38e1926262b2c38b933511ae237446a8b5515e623dc49084a3264e14c42ce8a912822387401543478792190c1a34339838a13d427d84ff00224c8c19c8a8d14721c5c5c083d486734c8c1dc871711ae2d541ea833927450ee639b8a5884c702e40e284f509fe13a427d826300224c8c1dc8a3714b229248b7855b12490ee638b88d711aa2d5449083d514524424515426389d213d427d84ff1c324c4c0428acb0e2e235c46a8b551242128c2ce84c08173071427484f509f613fc05c83b10772004470c9313010a2b2c38b88d711aa2d5449084a3098214c495540b9879202e401f81c509d213d427d84ff003e098a1e4c185056601c4094850484c7098c1b78263042208e41dc80111c324c4c5658717266a235c46e8c0d16aa35741c584a308064c9c298846d28221b921b7c2b3003e35ea131c00b077102e60e284ff01720dbc005803d030a007c15980c5045a0fac131895886df071427484f509f613fc1dc43478566007c0248347006902e615981c509d213d427d84ff01720f341b783b9a6460fdc38b88d707722d541ea8eb086df13ec274819d09fe007c005834702c60e6c28b843b08050d1e00f848f04070e6c20141c5830a0acc00f80cb184610840c1805b00ea04540e2834706de080c21c83f10022105c00583c888730d1c00f82b30c62104e240803c87e30fc41e4d189080a0cd421c80490069080e0c2801f0566032c0e2818306de045403a805b0842308c1e283830792080c1f8c64507e1080e0c28183003e0acc0658c23084201d40e2834706de0f141c183c9007a08b41d8811500b6462478981b302ae25541018035087a198c1f890fb0ade209c70c43c98022105c0058517198646221b7c3c309a90d1e0e28185244a0f2400f82b3030a032c03a805b0842308c1b78011082e002c2098233006a120c204838b068d104e1e48185003e308c15980cb00ea004420b800b084225640ab83c1162e49ac01a43c98842007c31883c9080e120c01a841182ae08cc4ac436f807e06140c182b3003e104432288eb06de35ea208c1850306045400f82b3019601d402d8c2307e30fc499183f70e2e235c46a83b916aa24841ea8a29145612fc88443f7946e2964524916f07aa156c43341c5830a060c08a801f0566032c03a805b184615640e28ea30c621914005932308220ee646b88df16aa1e541ea85a51a2228e21a3d313181a38620e2c185003e308c0ce83c3003e061461184d3033b16440088596830b06740c2809909360ee4322800b0826108406e801f07ee0d1c10494b1006a0e6c20a83c3038a0e221a3c03d068e0f1c182824505c606f401a839b18050fde19f803d078e0fda0c2c19d077218f4321868d03090fde2c784cc830b104c2108099099e126c1dc8645001618f400f83c3038a0fdc200839b243200d40ab94b126da0612210c2b300e204a443843f7a5ce0e2421884570841071604c83c309360ee4322800b0826) (q (ReplayFast.packedGroup 6 0x14e02986668e634784343838326411c9e043832904e91c0e1d292508dff18ec87d46fd8c7a2fda37cc7690de32ae4374c03d0b0e2b6a1f1cbad10aa32ec41683e28b8318e444c83ab145e45dc20485c11f15066e2fb85f5033622ba372cb510bc51b3e39f8a188d974be43af84690ec11afe4ce8a7b14c220f450f46bd894628aa19acea306691aee2918ee88be317c4a3f46b98ed62ae45ad803c85a30b447958f168cbb13c4258404b8d3a012a328cbd51a81182e2918c3e895f15b41db84ae8c13369c30445ed8ab632d22b4c011090514363208b6a881b189c78640d589e60d1a025c8df0f2a168c2d288d70fae012c55184790fb21fac06a840d0a190c8e258850f07110b3691f8fb884bb315c485832306b10966305872c82d7120c53484b30bda09640b5862704b905ae2ff89c3097a28444d2828915220cac534894512522a243bf8fbb1e52212c41b8a25059a11ec2b4816a8bdb17b4157841325bd193e1db8fcd17e117b62f686358572419c305c72f0c821dfa2f6ca690966173e20892508b7b0254269425994fa29a425984dd134a284454889c302e616f44ef82bb04b209c4397881f0c7e18cc5d68a2514ea005c93e45bd95224a645be910484bb29a425984dd0e5e137412e8d9d096a16d4965425d8c4e097415784dd16d2367426e915f24a20e941fe425d84fa26942ed825d002248246ce86b714b6137427786150c2e292c2838a690762059c155855b1c6a277a12ec05b0b7a097438945bd938609f44d282bb0eea3c043948a4b09e613bc0458a252556005c05390b50f9a059c490861907623a722dad0a12532471c2ec86af0b7912ce2598a4a8b632bdc30343c9879228ea2cdc421094108ee6e8823b24790c96192801114321cdc512455f89960d8a192ca27139627f424e859913220c940d48a190a46157c82945979cb6296a2c8c1fd14b516362ea8a548b17174c76b8fbd0c31160666087168acb1ddc27c8df88a2b00a408185dd087e0dfc2f6803489531dd427b82b71bba2a848fa87331f8229345138a7f0c6627141db885b14ed126e4b38011130909ee6ab83a504f63d421b5c36b1d05125610f847b002e048c2d58893112a1fec6bf8d5d19760f943008f94879f26e48bd43bf89ee0c843be925d231610fc2a941fd83fa402c39a804505620abc0fe8627165a0efc2ac8931079e12f447e843a84771254019823a879f1cd402282af0c4e209452643bf8e6a0f3c39c83be879f0f3c00887670e6e28f45f48a54879f0f3c02282b10e6a269c0088737132d0f3e39a8627165a0f3c5098011090b1cdc50143cf8e6a126c31381230b4a224c4938e9d1a5e0ec47868a8700222952042c02f0aa501160228085079e2a12042c62709510116469808503fa4f2c0224085808a021446985c517be1594543855f14a90116042804514721ce45198bdf13cd011602282010c4e3f0c24d81fd165a145424293a50acb07f45ef8a62890b189c596820109363f0c4698085008a15945098a4d0992139c4d3802d090915de4fd85c514b915963138b2d040207f424d8fc3008a1cd428aca691422292c26484e7134a1084242c1231821011610080850c4e126c022887d079e28e421084a110ca248424284c0879f021446983438e6a11ac6a84045810a189c46981fd165a01144d2851514d1011680580450e6a269c44d8a3a810b07f499191f511f2008c31383cf00923f0c26e88d303fa2cb404285590ade4aac8e383430e7251844f443438aca284c4d388fd068502167e184dd23ea189c469849b165a02142598735142632d44d344b38a2a26921e7cfc309ba47d431388d303fa2cb438a83cf0966146e5358a131522293416789a689672b1439d84b2879f3f0c31388d303fa146c1e786af2531145628a8a10887710ec5358a13152229344d389fb1cda36621e7c4dd0bb639bc1be83cf1c1a067438982452691146e313896d0d721aec01e45199d2e2a4226aca3f1496149c51e44a987a23c3224dc1fd0952189c5a9849b09ba07142e293d5009e3cf224dc4a90c4e2d4c02781fd09aa13dc0e285c5093514566a38a9089ab189c59684a9009e1cc43138b2d03fa12a4027932309aa2a4452689a7051223f421d8d9913f5135647e9104895307f41008627165a12a426a801111a61d9c6ce86b7241209f41588f010a0e14545028999147e146443d882318d227b4a048b07247a116c0ce4519994e1564498451580221c5429b85350a4e36cc49e891b14a2259c4cb8a03136a28f400b8123011602a43e787d30f9a1f445e68855156e20dc7af867720261ea2283c9a5138629a45088a5b144a292c0918d2f002e022c7f044d58a4212a426a8627070212c2280c73514b913563138b2d03fa12a427b84dd09e61354280900b09e613dc24e87351426271461489a7144e0d9c7368123002e02a43e68ab718d20efe47e89fa82d7005c09187d1103a35fc054816b077e020c75d4501934a270c5348a111522292c512910302460a2400b808b238a381a26ac4a90c4e14842ed8c3306fa2b7a259ca5d132e280c12d828909650e061c0837d186512ce6d98a3d132e280c4da8e5f002e47140918e06895307f424180110389126e79e93d4890b0ec47868a8489074b34235c5c52141119e1d88c0e83fb189c3b98c8d0bb630cc1c181fd0d5e185c0bf85c70ccd) (ReplayFast.packedGroup 6 0x66627081988ea7176443f81d4866f0cdc7268752877b13042d285a3024a11243ee8849077926ee09491748ba3172c2e88587092d24ce039854909691c16012870501320b361668cf690cf154c21a84430cbe519c499468d85023bfa2edc17305023f5210cc2930b3e307410c432395120c8c81b45c3867a0dd21dfccf10c422d3c43343239512004439b8a56859b0ac4275918b077e170c68640f589d60adc39785db1a120f4407a9373064650d40cf82cd0d1915461e8858a86230c441b843a7a38e12c425a9271074e15424d1c07520ad268632082b51f821dd411c84f30fd600fc6e8499389ba104a4c4c4dd1e0225ee3978977856a1dfa259c4b314d10ba627b82e892df13e486f496d8eee2e8a4afca1314d6271476a8a2692b725640089298813b2f9c04e803c90eb21d42d449599d0a2a124abd4d11be925564648d5d103a38bc4358895094616ac02d90c492a716143ae494f86562f5a02bc21500ae3c5a4a6ca6b1476297430589a6885b10b4548445d82620e1422e9484817725344c780bb131525364a68299052a26b24a6c9c9053e26a2098d18111b204c24a4c58f1d9d250e5448a11134a29a46bb8a249283284479289a49277276c4d4898b13a612544e54937946a27fc4d88993142a329424a493596be1ffa499c4cd1cfe1654230865e865b139c196492f941226745298a7b1462298450f892f0a462cf46bb418d831a51744e446538c7615e462482af0ca524be4ce8a5314c23b944eb492587a242ea491c3b307c1245e2ac89159642239a487c81f15e62eb440d8bcd02e631cc0a7927d07b6179a474c73f14a5239e6e489f28def1bdc28148e58ed631b246cd181006203f4734437b825e1de41bd48b9825e13ec2e8479b8f3635da454cd5f20f5078e2e982af02b604ec0da81e3115122be2718b5c8be317c481e48a982b641aa451c33509991d0631d862114c227c44ce8edd1412294c4dd93e902463eec2918740911b27b44f1898d135627947368494910f18ec64648718b0e00f2433c5d31dee0df42c54861856213f4684485b88d20672423c5d50cfe3b8211ec63b1d8237942fc83fb004507fe1ba837b03fe08f241ec4ef164520ee27981c0905b15bc66f431394ee0c4c12488268627092453b85d5093a2d8415a89a714260e9438185f509de30a481e8a6b15220c4c16748278baa254240cc72f0e5a18fc3bf46198c321f5e1be8ef68ddf1884377884a8ae71a6c2b986e089a3139c268479f97722fac832470b898213142ad8e5e8e0f01cc08184b48e0b13dc158807501951bae2d69463238e45c2073c0e70d511a8e86e8a1285a3087c6cd866905a11a563b490a08ca737ec0114613868a0b72308c79f2311183e5008a05141a27f46668a088c1b28545158a2d145241ec6968c428abf29ac5098d77151512464e58c43139d115e2778f50885b0304830441b94fe284c4e28dcf13f50f362ed83d1099a160c269855f09990f162fb85f502ba0eb401a43838dd600f2116c5d30c4608b212fc1e702c108b636a8362840b025497a41d58bb21b04029912c835317641c181d481df08143178b8d0ed602cc2ec8163035203bc38942058c5e2e340f5c76b214106c65158737147106ae05c826482fb081401e4171806200bc188807124ea1a52077c5d9007a03bc821416383d60a9c0b1817102fa0e942209039079a01d412f81b082fb058c0b88711054e2d64346823902fa10dc221874f097201d412f8dde82fb058c0b88b590d1a40e438882a7079a00d403a8049004603bc3a7416382fa18c431284410c561a348ac85ad02c6183c03a8023296105f6318817d006610dc22184b900ea097c01180b90c4a18ac34682a70c2218340d5822d22b505f6312862b0d1a18c40b1807700ea00d401194b102fa184405c822f883600f20b8c16304be01dc03a85d9054e06c40b88035046606d401183c50e9e07563298614836311041ce8035004630520b8c5d90cfa00cc21b915b07121d3c30980230361058e2ec81630cfa4654153913d269a3eac34a86af22b5058e312862b054e44f495a8695088212e204fca911cf208bc04f8491151e115c38b862b0d5e08e4386846d0d0247ec54887ab14d6176446a88df156e1e5439b8a5d01b205c461386591d26058c94282e11e860c74216417195221cdc52e817115221cdc52e81d50a3d115e11787ab152219a42ec86af151e284c14592cf11ae2e6439b8a5d0d02107c548873714ba03645098667037e115c17a86a313c1115e0b8874a845f1abc315809f0e0e08bc38285d90cbe115c01e409f95221abc2ec83550e6e297401e87d7239e027a248c491103218ac2ec83550e161a0c41385d906aa20b401e470b8d5e1c2c384482da782428240cc6fb045e00f446c90a0892318ac3578a8f1032084411c8235045e284c1458491006a00f41a2848b15221ce44fd88270e3623843ce882d0b9a15fc850482d94260454095923729220d645dd8d72904f4d4485044918d02124438248198c561abc386848b007a17641aa4811825e13ec0c147eb8c8213dc0118d7a8fbf28ec2968a5c884f109c6cd47db8bb23fba3ecc73d0e7e29340088a3c8faf00fc9ff86d50c5605fa3e7ca570e6e2a223e2c77122c5075e0eb823c862f0dfc28b819d21ee110418b47c19cc24a3428e475b89da3d523a6d1c7297d))) (q (q (ReplayFast.packedGroup 6 0x19a40c081c30d7212f431c81c501760c8c1218ac9064618e404989d714123b748928deb07d1024e04d84850c1e23bc47888f311ea21a4407881d1afe35743ca879d1d9225c459b80932102272c4d7859f043e33fa049d31108f6320c6408d9b0b4616ac34d834d135226d44d885610125090e01289df14fa28e44e18a69144a284414082428177071405d892f064a2a244e18a69144a284424a89a4864b24bc05d81c50b2e08fc1928322847f274c4cc8a0500d208fa192c0bb064a11ec242893b224a47944788d5d1d0d070e0c080cf01f60314103867f0cd21afc31c81c2830317540c087128c1f4494306c73713a1124649a8190848705cc10f847b12aa32020c0c67f018a03fc394876b0646081c07d80cf038a19a42ea8ef706fa0e2c1cf8243030218342488eb30de6128443488ef1a25183653e89d7146228246ca91248923071430686f30942183c4328869124223bc892849083032ddc26640ff818a175407f84eb0e2606043908243048f025491342438baa1b2477b824706fe432a0c0c20701f6033c33f80c501fe13ac35c82bb0d0e090c5ad872b0d42060401e83410d9207860df820e81ff078406780fb018a081c343903d0cfe19a407f86bf03870c8c0e281c30de729f452d8a691496353c51240ff8cb2140c3b58129056e07fc07f80990ded0b0655c803d10b6118416087128d7f411c2f8c85b11c9078631c80c503c1070e8f38323038a17c456481c50e6e26d44e881c31431196e5348a11024626922f4cc431431033e06786391075033e81e80cf09ba0dda0e1c47b2806366a067c67f207a081c06280fb03861dac2f484f700e6009432d80cf0e46209a32dc67f207a081c06280fb03861dac2f484f700e646ea32ccd611cb649da2f4c66923fa196c32c86bf0bd227f235fc65b047a1afc2ad8a61136e20c44cc46bf936a294c48489968cb71bcc5084659a5c208f42e88877124e357444985e90d7e0edc72d8ac31376332a2f4ca090bd2263a11eca1b143226444fe85270bd9070e07d903d0cb6070c3b0885b0ebd070e81e865b145e03ec06282070cfe070c11e833d157200f4363875d0ab24b8432c8a7d0f97270c52589a51062289232cca2f275e1744493889328ae19644e989d10a4e337a32cc73913e2263485989aa8ba34ee42618c430116264211eca2f038640f432d80fb018a081c05d85071cb61754a3d86c70eba11845708666838740f427b86590e5103ee37486f90ed240f4342867f0d9603ec09584fd1e66009446c85d10b0a040482e40fb818a1ba4424831d0df21da410390b909c603ea062c2070baa19f43fe8245018a08f437c836d10920b1c18e81c2846f153422b41c381f62d7431c87ca81f713e43e540c58ffa091433e86870baa03140ad863b0ca617e41bf82c9058103163fe82450cfa081c343903d0cfe031403b83a5096e12e427b84f309ba00a407e80fb105621fa07dc2ab0ed607fa062c7fd0cfa081c81e82370562523c012888d01f643ec122802500e2031408a8e5b038517c65018a050ab6183a0e1ca7d14d2343c85781c281f72234158903d00e217c407d80c581320312446c2b1207a01c42758f97019e03ec2f84237840e1ff4122867d0cfe08dc35c8ff912221d0472d89f914fa29a44d28d0f063e4d623a0c96b13551a867fc81c50c7224443508741126e22344b5c9c323b626d249bcff90c7207143a0888d1b9e1ce44108795128520ae736898f051a26b22cbca31126e28b211bc2370ed62f4c7a48b8c846f08dc41589bf0b2e271c4b589f9131a226c4f1496ba70a1ce44b549c793da28144cc8cc5147d165e4df859713da29a4a098a60937f292c521901f13d1165e2ad85968dd31da442483410dd126ee293847b1b3626d243fce5b0a0d21263b487610ebe1b2443847cba5b2396c37946a1947228ac8ed89e68cfb081c850465b89ba3c0432cc5ef1cb908f6157815b047a13f46f2450fa50228c21e4c3c914d50ef62988c46808319f402042d58d320b545344301952229a453e941105ab292ca058a24840f003c028c0112599003e00783010b89003e81e80d90d0e003c9a88bb4801f0044028929b06020144008867f1ad2212481e86690baa196c00787350d4223bc5e19306801f0044007873525e5003e06c80e1040e2ed417385590022148416a8afb007a2eac00742d58a1e14842ac801105aa003c333820d26c9081e173855900220b840df86590a3a4d94290800f8e36235c46a88df17a224843ca8735166e003c9d38a8b13c229ac526820719da0bd40018ae507791a8639a874b07922b0a32dc0111c290c0681e80d90d0e0c02028cd690cfe212481e80d90d0e2a245348a8d00a228e4180d1c7176901464c0894500222a444ef89290ab203843e582850e36235c46a88df11c22f4447b8ab70f2a1e74350865b0a4214bc180832b05e233d45fd8f0b00a22a8a180c98112520b140708a1110fe0744180487f93be0a146c9825500b626ea32dc5a50b4606b423a88b705e2074432d86a88f9715644c0894500222a4449480e1050a1f2c57c871b1422269446b88d511be2f4447b8ab70f2a094c350805b137614842d285a3035a11d435447cb852e1c6c470879d11aa2adc47b88d717a20cac65b86a1229a2fec1a990d50272046c3e548499ada40f23eec2a90499010601e86c30081) (ReplayFast.packedGroup 6 0x3ee33f8a89151a1c5c46f8795040e289416480fb0ab2161453481c519bd03ee33f875d0eca1e0427280fa821314ac1c68d5281f7081c52d80c70682091a063c73f13f1028e0098a110cfe0b0454680031512081c33480a309be136426d89a50cb629a43c08a25054611ec38f88dd11be35743ca8c8319324282051c3772079004e0018207207a1a1433f80130146153426c875b025a03ea051c0030026127433f82c1151229f41038a5b13022514494903d01c219a42ef8a6902e2504434e869b018e14842928f5109be136c4d28419144a235c46e88df08f62f446ae88550f2a1b9c10881090ab2163c2d492b1022a04645518843157e0e6410d81cb039a028c4e182510256277a084c67f28221a5c71b8dad0212360a0b8ca69151a05c472e83ab144a391c641417194d2136c20c8a25154e2372063c67f151240f434b9411018e156471b8dad02121bd426641098baa1cc2063ca69151a031c72e83ab0be5031e53484db083228945b288de802719fc1608a8d00060d2425e8a8914fa081c52d8981128a40f407086850cd228e40098a690e2e071446b88dd11be2d546ae8af30f2a42840b8831d018e38dc2ac85a502121212063c3491302251449486e10dc611d40f881830b4a042435488b7018e086c4e141838dc607c437084750ac21ee4594826282e32a3438b88df0f2a235455b88dd1aba235c5aa8a39040e071481e868502e204a40c189a482e3081c52d8a8d14d219fc81e868502e2060e06389c326aa2a320b8c349151225140708669134a05c45128cdf08f6320c229856127ae16aa0b8c4e902e2277c804808126aa060c4e1417182e24d544e140138006081c009812d8ee24282095c2a70621031e62084a313be016c9a640738a5610946a94013a1423ffc5ad92b08007012c52582c1151a000c4d2820714b619fc5448a7d207a19a420c88d711ba23545aa8d5d156e1cec54889210ada0a44653808b0ca215642b884c5144a004c5088771025601cc063412b8d2e1d8c18e91c4818f04b446e8d5d11ae2d5433486e11d6a11b44e185cd0a4200a408092750c6d004e4d2808b128a038403982771472180400940738a9a1d6a025c207069a0b045258003134a328420c4003949619fc54482c1151a29f41038a5b207a031c534834d00960d2409480030e2e292c53e898112522354490856d21fa4dec0408af700e5000e5348981128a24a451c81c5000501ce46f879511ba2eb403984f507560afc89b80c90976270c00a827d0a423ad40ca86dd0b45012e1608a8d018e081c1a68a690cfe296c5258a8914fa26044a28929207a03843348a1105161c7c46a8ab712421cec2b690fd26f6530c818804b09ea0da2025ca6914b62354490856d11ba357446b8b551302251451c81c50096004a063ca4b040e296c53e82c1151a19fc343903d0d0a19a406381c9025613ec38b8a4b14fa28944c0892911ba23545798921095d04ae040834902562a244c08945056620444e183e9019209f438e88d5012205cc75a8ab704e6121639f8e2c87d3020440889c3151201c44ef829b0e3a23746ae81010e762a443b888b908da121c37392b1042244ca159c12b0566488c08080fb0ee24722159ca25076e270c01280cd04fa1e3a0e4ca4b151a0acc27d81c8856740f40958a4b151a081c52d83e905661c5c46a89210e76130c54885590ee23b4c2e5848700524ac41ba42b384fa0acc38e89c311aa05cc84c43e994962a340e4d47d1449031e09580e10cd2031c039854a818f28445448a4b14fa1c5c46a89210ada2adc46e8af31aba235c5aa8a3913022514494828b07d2004c34e87b90f4a031c0e489210ada12fc2d840c7851629f438b88d5124223745d68a390136292c4c089290986310c9bd84c10102006c27d83b1028a32ec4e1801f1fe6031c1c591d687d315c484d42c1840e42840e1c6690cfe40f40708207018a024c11e823f038618ec3428b5d0ed21be442486e909f213f418e92f9092e396c4ef8a39149625e44d241c3838a070c3e781b10582246c4e88a5b14a6293c5018a3d064a183c82f88ef11e223cc50c88691aba1e541f48ccc85832b1c39b89df0de628441a682c087d34c442b3855b0ac624f450c8c13228232021a6ca5b14d2156c52542c1a0be4df211fc23d012618ec0628207207a038433f8579058208fc0e28929151225144c089df14b628e453489a51dca21bc5aa87bd0f3a224485086b91422196c14a8c1f20a616ac088855d08f2450412e423f840e08f416081c5012618ec2bc80c50cd2428435c83e90c1a06341a6823e87d3081c11e81b0869b1cdc192ca0323ca265a160c0930c76081c45790a0847b024c31d80c5047a15e4121c4dd0b9d08f60498b61012618ec103823d09de2d74850423d812603fc0628207207a038433f8669048606343e78ac9058208f448d896713a2296c529893d143210e4501899708f60bd409183b920922ebc41b88930a6a0ca41ac8f5722810b0652589cf09aa285c4ca8a0108f6412a11ec55b0ba2249c44982c1047a2892160c55b08f641ec2d485270cb5090e103809303870ad437f90a083030c4c97d40ff8c7620ea07dc12d1fb1024e10380932141033e7eb8a908177015413b40938126081c07d80c50d0e19fc2ea86590ed64f7c35c82c0812703fc10380fb019e031481e80e10cfe)) (q (ReplayFast.packedGroup 6 0x8ac3b4809d0e5a2d7418a8183090a192c15a845c86370c6c0c1431583060c5418dc8710d92256a18ac183013a1da418a93df0e5a445c7638761268a121c4bf4315862a1ba44ad43158ed202743078ec703061a5c00883e91cb608965088a7d27fa270a0c1c76912a60c541b687690a7e0274112906f16ba1cb415780110636060c1f480110c96290c504899d122e331218dc5ff0635089618a8769013a1cb4157827d16ba0db4837853f07d218b424583c70eba156411288491422270c18f84fc844b0c543b4853f013a41bc5ae872d0c5a0db4245827d078e1d7418e8559044a451441087bb1496329c4d242258ed2027439682af002208944da44fda28a20843dd8e9e89171da429f9166862b0c543b4809d0e5a2d740c184fd056a192c245865889fb0c543b4809d16ba060c29f84fd0c82255c2da85590b0a0fa49c287d900221cfc66289968b6b1d8c97c813089fb0c543b4809d16ba060c29f80110c960c6c2c289148637396c18d43158c1e02745ae863f0ed214fc1f484fd002216d419193f30e821be43b4853f07d200443288e5b062a2842328c0110cd6089452d45b58c1e02745ae863f0ed21cb413e853f07d213f473589bd13b2053c2f288a7102e2c74542453f8ebe1d741a0887089170cfc01e8871013a122c9a28d9089fb0044528822592b61cfc37483e8813b02740c1d4cd12b5027604e83e909c61f6404e83e9002223a40c1809d07d2196418e84e309de13e427e8769002219440e185d50b6a1be496a899113fa14fc4388289103a2c8441b8a23044a221c3378a24844b26bc1128a248ca319444cf887b0116208c13a853f051a39044de45b5876e02741f484e309fa00442da84c50e7e10e22dac6590306138c04e84fd0df20fa418e84f90ed2004443d88230a7e1cfc4cb453f98d2232c96c88871391060e04e83e909f213f40088183143a29b44cd83b718c221ec473882318d21be4503418389fa13e404e853f002216d44738b210ab2060a29fc09d07d20044474801109fa13e4277809d07d23fe43b485990b6a060c2ac86bf179a2fe472d873f0eba259c50c8a2b0d2e14fa35fc09d07d200443b484fd09f216d40c1855911561b3c647890c8b6b21ec411809d07d213f400888e70e7e1be44cb8c6914050276374809d09c613e427e85b511621eec522865114f116d627186e9148a027432c83410ed221c43ae86e90d2e16d427c86e914411a86140828d131519be50c89cb142a401c4c846599092256a328ca211a7e267a04ec769013a1c3c438460f89f219145ae460d8ee613bc39946018ece50244a4803c87fb19044c98d0707f917f626e8d8c8be71de411c84931d9917463b68dc510e21d722e7d297002225622e6c583007916d64868a788b3f0e2c745459790e21d8a2b8c76f0d6e31b22b6c5a30b4a10a45a5452b8d361b647ef8c9e8a4f1894005452588c20672291c4e71e520f2c3bb88a300420ad485e450789de437a272cd7707c62252270c4ef1729136e43e8704878b08dc1e241178652045c1ab44d9853e32ea26ac4f31d8d0f8e14f80170ba62eb41f18ee71239032e251805b019512fe2918d4e81970ac493f80cb022a020485885aa895f18cc591415f8756534c24c85fd0066057a24bc4f716691256293855b1966442a242c7691be90fae27b872e87d327e41ead2cd078f004472d438d95de1c621bbc5b923e50da649094c28623114c0f983dc85b70e44337821d1a3a231c64042d59b36047490342cf9cb627e215fc53b10b90ace2f281490f0d062610f8c57211206241ee83eb1b35058e0b1901884c743fc26e819c809b0134251424794d211ec54440d3850e034a10dd49b298d0736415850683930b5454841a3893a0f520c1c4bd0ba105c613f894e82570044a3441198e6a0b3a084c5310b0103ee3608752818f16d496640a380220b6a03dc011034501ce008807a804f1b0466a4013853e1252001c2c1151a004c5088a7d0006028c07d820714b628e433f8a890cd21c5c46e88df1aba1e54013852b00e604246a98d9b0dc228941c589c30d2e504431e80c702321d743c0812b0baa00f491084cc8257121c1e383fe823315642c2842b14d1031ea0886970231009e33f8a8905822a3453e80a31472004c38b88dd1aba000c07d82070cd2428401386e30d2e031c18e81199c6e1d7c2c28780818f19fc54482c1151a29f446e8d5d0cd2004c371869b0d3a23843ce88d5156e40f4508828b1302251449480e106ae0d4406389df05e230d449c40c7840e296c2ea8d57018d009e33f903d01c2081c5468a1115121c5c46e88d521422adc42a8a5b13022514494821f043a1eb43d280270d361b748a0812b0ab2158471b811914d104ae33f8a890dba284410f871711be1e5446a8ab711ba21541038a5b025629a42c28e3702330c7439f89f9068200f4145827504e602040438601033200641f28a24804f24a44c0903d01c2284433f8a89043a009c4318669040e2a3438b88dd1aba428446f879514b625143708119228234f41d88171025629a42c284cc82e31584285847d07b2354a095c5232951046638b88dd1aba1b842248d3c81f7081c850867f15122a3438b88df0f2a23746ae8a11040e296c4c08945125240f4070866901f613842748a69038a1e044d2865b197216ac2ac85610aba11e43ae9141113d) (ReplayFast.packedGroup 6 0x477232ac181134e08245358a2703fa29344e2866f151611ec74186551e2d19be4e28a270302269c00b81fd0cfa293221ec3e7138a289c0c089a7002e08240fe8a4d087a215c337867d881a4a9c8c3466f94d62a2c23d908d1d063c5c10386558cde29fa21ec3e70baa0924513820914d6233c21e8a8b211a320c103869728de022221ec3e70baa27140c089a7049207f4513867f108e21e433086af0b810f9e51389c50302269c0fe820914ee0f9c2e089c5029e06044d38299144e005c0fe86270fb6059c0c987f7156e157a206c3b1076e103453f43e79522005c5358a8b08f6423421e885707ce0f9424bc38b076219ea21ec66b029e22942f2418183fa271430b84f70e0a278421e8a910302053c24b8a1305ea331c4098af3297a0e2c25880c714fe05cc5f7449789ee0adc3ba872c83032a1c30b843d14ee18cc24b8a130e0a27844e281fd152213dc5268a270302175433f884714fe04f443c8173076e1954663443d8412185c38289e1138a0a0427b81fd14d6289c5268a8b150e11ec33e8a13043e10f453f8173076e12a453b85d501261b442fd8089071615bc4c146d1938a284c10f813d10f2064433087fb0d2e2324351443d8cfa2a1c30b870513c213dc0c085df087919f654382090c2e1c1427b81fd15224bec162867d261a1764846841f0da2151c91f8e548da3176418b84b08cfb185c3828a8713c2271414081fd056e289c27b8a4d1a1229fc0498173076e17541d284b70bf6016c09e887904aa19563308df11025116603a845883fb07f454844a982e60a040a7868d1e7107f601281fd0caa28ec16689e1138a0a0433e86d1142612a407a90608da319f401281fd0caa28ec16689e109c60d2421e8627104919f601281fd0caa28ec16689e1138a0a042758a2714fe3cf433e8a7725520c8c0a7868d09521fe44558a130bb63a0417a83db297919f601281fd0caa28ec166895b214208f42ea8c550111195624e861786862a42242c0c1090a2a1a0fec1fd0905184e31084e48bfb29ac58f8a8a8b8f048c14f80a88aef13742fe92508a4710448b841fd83fa0c7e26e85bc83fb27144d38a27002e082453583b103fa2a2c23d83e5109e2c641e88e8083fb07f418f44038d1a22aa18fc4dd080507f654889c5134e0a3410485fd03fa29fc1988d14841327141048a270a462a2c241850714fe171c38289a7063e15da2e3c9c513c2148c5458483107a18cc53b814f0a0e29fc27787730412289c396827d0b8e269c9288017071605cc6dc45c78906148c545850714fe20f43198a77138a053c1048a2709de2a443b980e314260bd434694bd0ff222ac2ed83db1d0117062bb8a7e8303278453b862103023422291ca870a4629dc33e8a87259a42842e28541206515de4188a4c8a472a4410486d70cd6148a296c38b144e06fc12086970d8a36d453f45238bbe2a1c5138e79214217142a093c122f60f1c1c58a4d0bc6227401e8b19037e090434b86c5121a29fa104c20921420304262c39d22f511ae143835886632df4543420989f20cc4104884a8663271453b83a1029e09244b7862d152216644c2894708d60a0421e83e909c231e429182ef163a28ec4d38a4d1e32387c4ba880d011614b40898331124244847a343a1950e17644f0930f1aae0fa2104c77714262a1c2ec84f90c5a2a4430989e10b820e84342873907d2451c12282090caa171c85543a19476523c4d3862d07420e2c2c583b10796293404584c510e621ec5aa8823094231a429685768c272a441ea846b92de2a1c27c862d222a1ddc21e85df1a120c4c235443d94262a2c54889c512ba29da104c2dd087a184c10486168d9f1dcc88b46cb945e1a54445877e8d7f2a2c6418a6a8d4b0abc6f24695945e22643bf82ab056a00840af466f871612ba32cc03f033a20ba328c4f324ad183e14f8017024611ec5e388570f2a02ac78b8d7700b631d22daca4d0ade21d22c3c5d3203115ae15b83ea8abf49245264551855643ea190c2b109ee0c844d144fda82229f2271c6210aa112be3108ed08917157c51344858bb21c4c492841f07a21b4405c445d89ba494222cc3a5096d072e37086e7039607cc3c4415f875618e42798409080a11640af4417a9461a042a39032845b13a411684cc879b1d743af834116ed0f1e098838506fa138c18d813124a10c6e09884e306363c0439682af0c960f441c2c4e30b790c6e27181310b7a0df48bd86948263138c18d8b6f0262462c92e85af06fa48421b6c41714a904c609885c50636138c34a8b6e86370db418d862f063d0c6e04e84e306360db432583d1099a15f4850436d89c602745cb857906da2a441e693f486db0274271831b064615e49668735058a0f34954431b89c60c6c1afc3cd063f138c04e90a10afa15ac2a080c08637027418d83cf21410c6e04e8621038703048504183813a4282098d2cd013b256c0c187690262027439682b710961ba442481c30baa1b2ca3642c781ba0b82098c131058e1be43b4809d03061cb442584af0eba1d844bf835f07090b1e04e818302621be43b48b5d0c7618e442585850b0e29e451089bd133e20c47b44131830602745ae86390ed2212c25782c70dd221240e185d525f24b544388130858f0b1c3b4809d03062d7431d8639109623b218ac69d0d49060e0c1922d03061da418d8761041a))))) (q (q (q (ReplayFast.packedGroup 6 0x62e09e8a4d1cf20c141228b8304d609f4153805b138a157c045818a824b2a4433585e3071605b494b40d7835e015c1f688df0f2a237446b8a6b15222a2c3358b9913c205445e68a8f1912053c4e280d7024a29320a8c2fd0a6e1d2a092c9850cd632240a881871aba0d244a385e3024a109478a842b0662159c18881f324c104961eb849d130a24ac71240d795162f345438a910cd61cdc52e85e3071605b202bca7703ee2a1c02b81250baa035a092ca8f18162d540fb8a91150e015c53b85d50cd24a841c585f504124282072cb551f01015e54581af03ee2a44543805707162a3c0729101147503960fb8a87151629dc0d783a500af29ac5478a270e2e237442a847b14ee175454886730ce219a44c2892b00ae14843a48519079214c429b87ad0bea17ec25c88450a4e04f41cc89c5002e44bc4d3807513c1015e5358a8f144e1c5c46f879511ba21545d688d716aa11ec53b8ced0b5615645488e79214232f402b8a3b285a15d202bc10b0692261449589470946016c07287910fc6049403480a113c20f94182927504d6113c4e2813d00ae3a620fbca9120c229dc16a83a703ee2a3c5458a6b130a251c1dd8a27150e11ec67685d50e2e0cc42fa88dd11be002c2938d5d0f2a17fc4e286bf089616ac10a810b23d90eee10482d70be90e9e1038a86871f067428b43318e2e2d1c37342d58a3229dc2909299040e40ca0fbc1f7074a0f220fbc38b151e0e941c741af951e06bc51381f714ee0cc416a83ab16750e3e6a98a3a85ab29dc16a8a908663289c53b8a9107160b5639b8a5d252e08242ea82070be907de54581af144e07dc5488a13151e29ac54d88d711ba237c4708b55173235745e387950f3a1ce439b89fb14ba0b541988c89224a1d2c94b813d13c20b9c17c8245071e28ec9ec84a2871f09141c589851256251c60d8265134e09ac13e81231972016c2d58559089602942128575022200cc8a0944a8663284c54d88e10f3a235c5e68a9114d6261449583c90a6214dc29a833113c2533c71243318a6a14dc298838b144e26144958c1b134e0a8c09186771c490b565098a8f15de2a6a0fbc1af15162a1c548866b14ee17543348a27151e07dc51d83c9214208246aa85f48413188c00541f7952219ac53b80d78cd2035c5fb800b214106be5098a8f1516082453b81af0cd22a1c2ea833113c20b542ea8a910ce619c4535871711be1e5446e8855175a357423d8a13130a24ac4a3813d02b605744e282a1043e1a8c16881910d2e07dc4d38167074e0e3c1e48ced0b5614ac085845323d90e9e54886730ce229ac38b88df0f2a2614495894714ba1464676852b0ac215748f6438f80ea471c25c926306fa0e2c4dc8a4d07c2186c1db8a7e86632a3c38b88d717a22a4417a916105ab022485041af841229dc5478a9114261cdc52e81af13c24f2417a8b73150e04f42ea8279840e02220d7c20914ee2a3c545871711ba35741eb895f15221cdc52e85270e7227ec12281af0bae089a0d7c20914ee2a3c5358a8b0e2e23746ae83d712be056c548873714ba149c640821111be1e5446a8ab71426261449589470046269c0d781230916059c2fe85370a6a112c8a08111022647aa104ca8f14d62a2c38b88df0f2a235449088dd10aa357446b8bd117320f5c5488a130bbe1cdc335873914ba320435f895f13f646a41c5802d071e3cdc13c8209252d09e610e866b203611ec4c2892b128e0a5c17a912511c60524290853700b61ea43d684bb0f061e947fa8055134e006426f83e5149a114426185672281082609e83d7142629ac4f082450cae269c091848b0bfa14842ac91d083771ad433081bb250d07f639a8a5a83031714966407d8baa01f209bc639171500561048181002a04dc3658616826f2a4400a8181068618e41d5883f12b500560c0813713c207f430b84f304f2284c16a863f15220bd453b8a7f138a053c66394bd10260e2c5d68af30bb63a0400a83b108090b5613c8a130302185c2798a7703fa29fc4e2813713c22a2c10f84a884f32a440c081370c2e13cc1a38a8b03fa1ce49544137826e07f654381810c5a0fe456c4137830208244e28a7f026e284c0fe8245083605cc40f8bad15e6181c670845105aa10ec27f827885ab0ec414383d7097a139c26983bb109a02543d3809b0562006c71e8cbb151507f609b8a1314fe060410489c5050e07f416a83311a2a2a4216ac4e704f30ac440c41fd830207f485082b101821d3403a891f207507f65268137142627141438a7f02e629dc0c0820914d624ac4a38021134e048c045851b018213cc548843b03fa2a2c16a846d091e12248a383a7063a09e44108bc70f2a07743ab85aa874f0b741d381b900790b5631f8c5f018107f6045828702e6087c33590990f3e501c4628833029a1a7416a413783fa060453b813709ce484c54382ab0e5e29fc85084850b8222ac5e687508b83181434b86ea83fb29fc0b989c4826f04dc5488e7925720d0a09bc1810412271453f89a7051a05cc0fe84f3149a0aac3978a87152241842e08559026e15d4705825f285917060b983e781160a3473a41fd949a022c060856f1ce906064e28a2703fa06044d383e713c2170421eca870bb2355c96643e7950e0f9c2ea89c50302269c14c8249144e005c0fe843d0cd2195442c88010b82188430c85f702ce) (q (ReplayFast.packedGroup 6 0x29ac124801501de2a2c543847b07c20e2c0508045201a12e2050ca6b14ba146483d4089814212742798c290112289a050c9a7050603044a64089897a29fc4d38283002a0ad41eb83b70a060b0c406884f04aa094417380890eea08e44d0818106e5022602d8a6b151611ec1f083e5071602842da8045097101761a184f7134e0a0c24e8c2909ba063c5138a6b049218ec2ef892b130a284c17a8903059604644fd832903361dfc5438313040e02240c2813d14fe09441db8283101a205455b8921178e236c02e81dc83370e9445e418f89e6139c27f83c9149a1ce434589fb10ca1714490856f2739060610687ea8113175404441698ee21bc20b1c75f0eba0cfc438415da09a4f7c09dc6d50d25049612486a11eb503be7e08641056a08e427b84f31bbd035e1188779025e0dec1bc8029248d031e019802f0aa901e638b88d716aa2b5c6a98f8120890196008804500ae004453f93510a822a440088a3b008a2a3c290871711ae237494b8d1d15e601861c583f0808b001c0088015008a256c2b48061151629dc1748a7f152219ac0328d890bc60e2c45683f1238d0196008800714ee011454580150ad20184174877d13c213dc548866b0a8229ac8e381c712b61484284849b112623244779125142608cc0328a4d1202289c641869728c501965098a7f14d62a2c00a81870a42251c0328a2708f6035a032c645003e0dbc01f861080c300440228a8b000e29dc2b48a910cd6150453591c7038e00540c38521128e142424d89a700c229fc0328349056a01e452680c7144e039e2798df681af168c37086e70ace1a741889260818f11ec68b83b70d3a1a6c665856707ba20141108c811192249c630407980220054284849b0a42001c0228569238e15040308065056a2a2c53f8a6b12b613746fd8a271b1e0c7c23d855906fa168c44988ad07e1019653b8a8b134e29ac548849d002a284c0328c29149a0c7c12c837d1365019609182890cd6071c00a89470116240c4fd8c1713c244940b49049175e23bc478806508ea11e41948d89103a35742f540618022269c0228a8b000e29dc2b48a910cd6150453580150a4218bc0308a130efe048c64684d513c2289c23d904880c3004400a895b0ad218bc54891c7056a08cc47c8023036a079c03040458ad200442a48015008a13cc06382b9055e0e7403c84b6818f004400a84f30c821cba022c0110a82005400383fd149a29ac8e38a910f1a284c02282b9134e240c87489fa808b004400a878d142608d4548864107d6269c0118903036a27ec0f3942d2531001e0088a9100220b5c0228011000e031c07380c1150e035c8e340e7802203ba063c011002a015c10a935080c350b46a8404580221ce409d89fa800f00440038509093601140308a8f01ce29ac0d786d702ba04940638a3a824b27845488a13128e1c6c46b8bd1293e0fda073c011008a01845478a13000e177c290892b128e142424d93510a8204940e38a911476278407389c502c6289c185838b1a95058e17a871d11ae238c8978b5517a201ac0a08c1304ad039e9a881590022174c0fb808880c3174c008801501ce004400a85d30c76058c24191c70a9201820b1c011002a174c31d877f150e477c103819a808b174c008804502ba005431d81630c2d05760088a8f024a174c0038a9100ae187c3f791c70e36235c5aa815d0bea0e2c950415d802207da092c5d300224d440ae8124827f1e3400a4045831e004402289a713c209e40c091c700ae1a5400a863b056a008c09f41818022278402289a704f200440c0805684f3001c29080110a8209e4547896d002909e60088cd7147501160088045002a063c02b801126a22a4410acd51150e081ca1641f7840e4a620c7c01125f604ee4b981a4808b174c0088625008a471c2a4854105d20564587805681df015c073d351150e035e0ac8278808b011400886251476035c04f929881af0044547852100ae354c9a8838b07a62a1a022c0110c2d001e0038011074d001e008800713c20114073808902b2471c54880ef01ae2a3a077c0110b8a3542073c01105ad011600a89c505362a3a003c27d0022001c022815b002a27141478a8e808b49a413680290111001e13e801101ce2a3c00a863b0e561a942df84ab000e01142e9813b150e03bc3bf40e78202004438a80e702ba00d49a88443087e015c005842e81cf09f400880e704ca1c44092c3a70111039e01485d70111035e008824925e5002e30f800a810718ac0054057835e0d245478a8b14d626144958a9100ae19ac1f688d7179a2d540418a3b07920424644873906ee074425188851f35020e54581af00ae0fb446e8d5d11ae2e645e68a910cd62a3c1a48a6b130a24ac06b8a2708f6020c4f081511e6e31ac63d81ca81072a4454580570cd606bc1f688dd1aba2a3c06b8a2714d6320446b88df178e2f340738a8b152219ac79b85e318f60e2c92e89a71aa204f44c28947060a09145c1826b04fa0a9c02d89c5031e2f240558083023e252a073ca911516015c33581af07da23746ae8a8f01ae289c35f8a6b190207cc23d88d71732237c3ca8bc711aa2adc5e68349128e293479b85e30716511c2908ced0e9616ac0c5844b0ace039a06bca911516015c0d783ed11ae1cdc52e88df178e235455b8bcd151e035c092866b1e6e178c1c58c1b134e) (ReplayFast.packedGroup 6 0x481206bc49324f6035c2e6418f8076270c01d818f00221cd44e2418f8e6e26d20acc2c5137a175c34284152285055e4a2815702b2251a0c5c2b11a1218845a788610402174c11381e316b2161c0ad8245017a0dfc220913d01fe1dfc0ea86908307183c3ff41818ebe1d7496a8b7682fb1ac45ad8d6482db0c141228d0528562dda0acc0110e6e24f20abc735128905561f48e5b0e7e296a09fc7370c06294a059c62f01661a2207fc37d0bf103be5348a5b142226942f68a4a81b714e475b40a780ba00147d7801c801b0174002800d0f6d028e13f8bae81430f2c116409f8eda17446e2822a80f301d432b81570a9501de0b387da80cb1cd400a405d93021cdc39a849a80930e7425b40458bb20f4491f861c80631f5c85f400b9cf24a5c850800b005a428494b82071cf2002c01887ab008a0c1c58182d316e9011600a8a8f21424a5c1038a771cf2002c01887ab0cd2011451d8947130a012412289e126124bcc46b8c87179a2d545e885e3125a094c3a3920c8093012484e92ff037e0cec16e4049883e518ca41833b248a00f428b86c300c900c68508545060500b62ee841f20664da49a8400b808a28ec79e90a1252e0d2400a8a6b00ae0f24024800b002a015c85090330aae4bb40aa400b86924a5c8508f3d008a28ec535801500ae0f240248a8f1aa60e2c01685d5001617d2016c045079228ec00a8a8f14d61c5c46b8b550946016c6a992971cf242840188309005e0d2479e805700921b5c4a3898514ee00b402e89e1048a3e64a51817d25da122495d405d8e2e235c5e686790bca1d148974049802a2a3c4958947130a19a410387ab14ee03846448d5302120e4c0e882ff029201e2022d0a1252e39e400a917f008a40bc02b4045802a2a3c38b8e7921424a5c2a093c1007a0cec0df81ed0b3201244e28045144e0054547917f040e29dc334849d069224ac4a3898511ae237446f8bcd17322f446ae8bc70bca178c63d813d071601744f0809f134e01dc54588b50f5603649ae409f8a82197203bc737053a392c6258881157e072c3a5847307be093c55180a7020e02aa02ec2a71705012600a8a8f21424a5c73c917f040e29dc3348c6b13c24ae41828245134e0a9438f8c8911ae235446f813d179a2adc5e3826b0bc6062c03b838b0f56258c02b40459cf24a5c850917f0cd200545478045138a012453b8c6b13c24ae44d382a50e32235c5e685e307164d1c70687ab00ad01262ea820704122fda022d0a1252e011453b863d0baa081c5fb4045a1424a5c73c8015151e011402b86430472027c53f804906764bb401e84890e2e1c2438688d70cd20d84a0b8bcd1c361792024c015082e4c2446e839d02da107c33d8af307820fc48e3838e808b428400a8a8f008a012438c88d7179a178c1c59346809300546048a8e808b19a433585f315150056022804909f2028400a8049152201745458a8701fe29dc33580450aca284c051827f049213e48508fdb22f6016c1c586e507ed028e00a8049008a13e45de89e08093120c0228049030502262fa85f7075a056411b803480bb01142778e23002901260248a77008a150422b4049808a45ec2a084ef12b60dfc9e093f727b600f4526852d0cd240ca022c01500920174022862f217a25dc394404581122a1c00a804514ee18ec11e85d506c90116850805d15162a443358a7f01462934044804914d60114258838b0bc6229442b8d5b073a289a051c08900ba2a1c545804914d600544c4863b0c8a2a4453b8a270cd6428402284b10b5a3c8434b8aa88143005405190a081130224024801505b21cba044c0150c5e10b202ec483150e428402480151f82017431a89a680bb011402484b5002a012404d804508264032024ca6b002a120c24e84f709e630a44d38a27009218bc0508a130112278402e8a91023201144ad91d10fb610342ac905480bb02244f08a6b090613dc4d380a11426048c02484f3144e137400a8a8b150e11ec2ec85b5008a1c4c548805d062e12e420f87c0814301241d080a10422012400a82b50c5e2a44241813f151613cc51384f70046269c24e8c2914d6092406d8a7702ca19ac640816711922074045828304ed036e0248483150e036c1d284ae81b7081c84640a18092120c09f8a870bb2005415a862f151613cc51384f70046269c24e8c2909ba06d40d9813d02ce022c04489e1050609dc40d882117a21e5412a80a100b6011425c83a5062d022621e8049890613cc27b8023002a012415a8089047214344d0820b0fd5022602483490906127461484f3144e29fc1db84f70046269c5358015030e24ac4c28a8b150e11ec548808913c2312453b866b211a01148e885591e8a332c43988770a6a14dc5e68d5d03962ee2024c48309ee012404489e0809329ac24184f7134e284c0918a7f09e6289c24e8c29002a2a4424a8a5d008a01245438903077227ec4498c17242e15642fe404995220054320848309e613dc01182af009229ac24e8c29144e269c509812314fe125452e804509ba069448189fb242e339420b408994fe269c24e84dd09e60d9c6148a270586223c419880d0f9a213c06d80891426331c54840db876e269c1418a6b049200540c3892b128e261409e80ef1426048c0ee8c6718ba3d5c12782cb06b20c9c19480391546202455f822308ee036c6bb40ef876e))) (q (q (ReplayFast.packedGroup 6 0x265a092ce41136a07dc04e8125143204ec529815d14aa175404986b9147a0edc0b982ff0607149432f42ff8ab21a5c304415d83ee4f7c52a413b83ee174c310815d14a904de09d904c824b07dc7208a2f1e6604dc31c8997147a15444e881251456027452d81c510da2b9417785591a0a0fa20fbc50114b505164188a3c81af261c621408da14205544ac8a030dae00f40a2871505161e0438c828b21422564363844714b626d446b88d516aa2adc13a82730102059c92c8a5303ee2e140cc81b11432304c04683b109ad023646a8ab704e6294c0bb88e10f3a3bf413a88dd15e6246c09f82ff014201fc10d808d01ad0bfe470879d1df61b6c84441f78516246c0fb8a3c828b1b1c2ea891b079a1d7451e855908c2119432f92670582294c52c828b0e32235455b892104e6051426042dd9cb6256439b90a105ba2eec16f82e113a21c440df8285007a0e342cf923085bb0b9c2c042d9848a425216bc03f03390b56230846501f50b4e15a86fe859f36f48b8805b117e0fca11dc767160e08ec22d923c859b05cc5739075063a394400a42cb89ee1162042c03301090ab6156926485670b34102c4dd04090aa60458e731a5d0a9e0ce803d26961d8214ec7290ee636740b5429b81662a1213fc5d31ded09e65128a4b28ea24344828f7884c3081c542414b82960bec897425d837a4d7212cc69d0ce9095e75589dd138108de5278119140508d6346881a84671b2c24142318bd2294a116c0d700fd08a6061807e844f1904157860c80bb017475f41cb80ba072a0abc05d02ae14aa111c15700ba15b210dc15700ba0c5210ac1570565062602e81570311083e02e81571ea5082e02e815723d908260ab825c840701742d841ff80ba48ea0a2c05d028903c60ab805d01e1034e02e815701a507ee02e815711fd07de02e8eee83cf017410d41df80ba1e220eec15700ba45020ecc15726dd075e02e8157125907560ab805d193d071e02e82fe8373055c02e9020836701740ab85ea835f055c02e8678835701740ab9154834b055c02e894a83370174483418f82ae0174616416180ba22020acc1570d5104b60ab805d154904a60ab88b6820b055c3c340df82ae1e2a06bc1570f0503260ab805d1545031e0ab805d0f71030e02e815707b902de0ab805d0f2502d60ab805d0f5d00e60ab805d007102c602e8790815f01743d840ad80ba1eb2050c05d157d01fe02e87a880e7055c02e8e2c80e3017457b4051a5da3a52024c9c314fa51d469440418a8201ca017c6310bb20102015c02b005e13a4024857d1c250126154802b005e01440aa83050091014609784e901ae455a024c12d025e13a4267803b0552031c0cd402f80a200bc1828154805f00ac1e182a9009209b4017802b09d2134c057839b080210c40d54049805e00cc01584e9031e00ec0b080a107520f0c2eb8389082a1c6446a8ab709a6355c04089f304ee29e40b98158805f014401584e9015a01c4061807f005e165475180b109a500be061802b09d2134c03f80c300560144056807109d200ec15485951d46116c05783ff04da02d4154826d00a200ac01781df03b203741b8804905c64ca203fc07f005501c61548b7b16ee0cfc0388129006a08a41b9876f078613a426980b1066901c65bb833f0b1e13a401d82a906ea0dc43b78229093200d403880c904da132c1ff80b5873e0582056c02b031e02d405b807f025200d41548b7704520cfc1b987550e32235455b83c304520aa427480ad09a607640408e33041d02de02890a0815b09b405684d2816b00ac1e180510056133c274803b1c26153c154871521422ddc19f837506e202d43aa8229243e00d40388105248219243ee80de816b0dd4380837080a30aa405a80b7243200ac0d2803d035e01420d2c4e90b12384a061c3c3005502de05a8715002200ec1548033016e1dec0ff8305259902de019802b09d20aa438a80c3091e014418281af07864d941ff843f086502d605b802b0e2a030c02883c3016a4d940d240b5848a0c14154833b1c4206e40df879904ce123c05a8202816f00ac27480b71c25069627484cc816f00ac9b280110e2a1dec1548051060a0914a15404989d21c441228e130b2a129c961402b831e00ac024801100760aa40d280b702aa1dbc00882a9170e0cf43ea80dc816f1c6c46f8795002207140d980b7059e0c14122833d05ba071c1b881150b4a2b220e3c1fb03ad02de008834d23ce00440e281c71956016c05b83e8838f28ac2ad8a2c83670b140aa41a580220aa4097877102aa0c142e140b7860a02da015c02b009313d4024402b834a063c01d82a9013606cc2318e1702ae01741eb83490e36237c3ca88d512422adc47b88d716aa2f3412481c727422e3c39a8ac5220a4aac4e1802b0a5e14cc1b48337011e075403684a503ba0f74354884110be1ea42d48397029a368c23f41dd888e376401e8115035d07560ab805d0f861f1c1ee87e11e99071e8828cab048a328a0d9c00b15210696850812f036613ec0d2818f24f200f424385c90a420aa4130805b195638620d2c1b3055204bc27d81a5243206bc96641b38afe00f40d98a8515221cf44fc8305067606fc71041b38e6a002a0d7c33b1c4207ec1b8418f851e063a0d2c48d0a861722024c0750091031e06381fe833704bc15485cb1172160c246803d2432) (ReplayFast.packedGroup 6 0x46c09080a10435049626e9171023b39742a9411980ce28ac0108a51055e2f0450c811d0232264c18d8b9314b6295c5278735002a1dac50181251aee265c190925d00ea50740d3843f0aa6040c1364125912622446c48b99177242dc72d813d05ce512208cc11d00ce28ac1578a3d024a190411387750ece296c1f58a4f140604644cb4125822e28f452d811d024a280c3b58064824b295c0928a53023a060e1a4815b0efd04960338a2b17822864527847b023a0abc0108a5112360edc32780150ed6296c501866b1996345c2b38a550d2e086c092872f0306265c1908075034e12b41369269048a1c1c0ed41838cd6048c3cd81fb043a2f345cc8c7b216e0be405041258042294408e806714562f0450c864f002a296c335876b14060abc48d84f70e42265c01181230f3607ec1088bcd12c206d208ec06714562f0450c82af172206143968dcb147a294c27780f994b600845288a4f14ae193c00a83b70cd6332c6488c5880cf00845288067132e045c527818311d6286408e89d101f2372c67b8a53024a295a08ec11d140607f400a802114a2019c4cb818311d628641c88a5b03c628f4250886512421ce41f48a55034634120f1c11d140607f400a86b912b504760338997030623ac50c8a5b004229440f184eb192604720f1ca5b05ea07f400a802114a2019c4cb818311d628641c88a3d09422194434892111de42dc39c8a5714aa05740d1c0b30ab208c20caca570ece01920c1c18314ae062e3b381808307296c08b8a4f00ce265c0108a510cd64684a688a18824b369451e4117813a0602033ca5b022e2744157802114a2049450c8645177a13e42738a4f147a019487d804f1406295c0af8a53113619ac091891b0ace019c44988c911de16ac12c90b720820be409440678ac6159c335809b123636244348927115a179497484a300be019c0f3870b028e529c0cd415f80ca056e0598a54824b045c4e8812514ae013c850412580423684528411d9b42295a08bc0690042294408e8a191a6204945018a5b10d223bc0108a51022e0bd432090b714ad04960108a5100d2047450c8d3110d62bb43c68a571afa296a08eca5b0c8a01a4251811790de21a440b88ef018a1e349578a02818b00845288a570cd61cd4892801514060ad487d4021824a008405ec1eb1405024e6f981de806317543108d571ea20e944338101219e1172010c1250e2a416400a809d0ece00c44e88093143218e4a4780c5004202f46d983ab06b502f60929059002a1d9c062803113a2024c50c948f004218e404e815b0e4a045c1c580bd02bd045e48d812520b2005452d809d149e1d9c52b803113a2024c50c948f132e03144da81c51456128414f821f024621bc5aa879d11223bc408e8117121616ac17b812882bf34642fa840902be30dc348415f8bea102420286851f21056e82c8015013a293c01889d10126286451581c50c72163452a815b16aa068c250815500b60e2c12285f504ce0c3481e415b8126286431c8ce7147a416400a809d149e00c44e8948f132e04940e280c5136a0a7c3b38a57043e048c52d891b106a2244778811d0b5652ac17b890b0251031601889d10126286431c9059002a04943b38349177a056c11583fb0bf202f62ea895a812700c44e883d701260b2c01180bd1892049482c80150ece295c05e8a53013a293c01889d101260b2c4cb89b5053e005c10f81730306065205ed059002a0274527803113a2024c165899707ae008c092876714ae0d2431081e3136a005c1f187d30b8e0acc21c409387ae00c44e8812520b200543b38a57013a293c1a481c5008626d404989970026184c5294093824a416400a876714ae0d2401889d107ae010c4da821f013a07145278a550baa0094515847b017a18843908a53012603141bf85fb027a05cc143849102e60a1c06540c58692049482c80150ece00c44e883d70086295c4da809d149e295405e86210126294c2ea865f0d2e03da05ec12520b200543b38a570062274404e81c5149e29542ea8a2b099228f402985f507160dfc250802710d64eb452940538562175406286870d0a06a43608d67049a014a021c63b055e056c352822b004602f40c5926904da3e242fc81e9074603143484031a0b2005404e8a4f14b6256c2ea815f145600c431d80b30582010a08ac17f1acd00c64da811520b2005452d809d149e057c515895b0baa09243fe80310126010a08ac293024a416400a876714ae087c52d8349013a293c0af8a2b064a071417a86390e421c8c50c847b054e045493f805b1e610a9e7d685aa82bf049482c801512b6092411e882702be1c84153423d8baa18ec059823d06c9057e4cb895b0baa09240929059002a1d9c52b809d149e296c4da80211226057c41b883914321fec6bf8d5d08f60b42153c95b024a416400a8a5b049202741a48b61136a0a4c41386210c721c8c529802502e6234493f80cd00b6020471f91b08457056c31d82af03c63c4a092c125030307f400a415d87d25024115875c827732fc51e41379b6628aa092ca55026e0b042ea81252472060209bc5d50c4204dc6c04125813a04943ae86c7054d04961608a53147a027452781251406296c2ea855906061a5c3588a57027628641db847b16ce2acc10f821d111e213c77c87b4827728f45278125140628bc7998a2b1136)) (q (ReplayFast.packedGroup 6 0xb4c50881210512174c008802100d228e404e8a69038a3b945aa860b112204f44a180ff008d048631d811f0af226940348a39013a00440e282d3142229a4010865313be3b944378b55102e22444a18601139a0fa208fc01100d2289404e8a69038a0d3414d937b10e6249c5aa889319be2a24027876719e218da034c23d1509013614a818707ae027453480110042071451c905300d23b942ae8561009a21bc00e879d0f42242c06141158baa18843608133022901ae30291971e11018e031806b0459046605081d4818b175c6a640bd815e2022033c0210e2e2962032c53f2141008652d90a1018a00844e880bd02a900860aa8a55214203140338a5700ca26d40108a51058a2394360818f14a504169ef855105562f4c05e84f30c960b5413140fb88c203ea062d0a114aa019c04e8a57149e01944da8a0302aa03144cb81051226045e5be89d0820b019c52b8065136a0084528866b106e40444e8815516fa2952062c0c5106e01944da8a0300ce295c0108a510cd6428404e80c51192366c527821f1902286408285a10e8e11aa062c0c502aa019c52b802114a219ac03289b51b1240442f289d1027a09141588a98818b019c52b8065136a280c10f802114a2428404e8a4f1456071408b80c51431045e3358c810722347446340c5a14202740e2810510d20312082ca0300ce295c0108a510cd6428404e8a4f00ca26d448d88ef224a274443e81d914a50316850809d038a05540338a57004229443358065136a362480885e513a204f412282b104d2016c35e40bd85561dac04e8d0502da17c2033ca5500ca26d403389d10146280c149802114a2053c52d90a10ece1ac4590873907d23714a3b845b247a331c313880d14a62adc16640a394b6428452a8c8507a9019e52d90a10ece02740108a510b22294c03385510c7e28640518997105233dc51581c5147a2b3c2e7855927bd028e85080670aa218fc50c859114a601944da81452142019c3b3817d14a9019e50180bd07d2028c31f8a190b22294c52d90a10ece02745278065136a019c5b68997076e33dc51e40bd814618fc50c859114a642843b38065136a0b146e2815d0ab22ddc09d40a38b22294c52d90a10ece02745278065136a1c545a78729132e019c1f4815d0c02156451e813b113604da033d32f1a3d01960338065038a02741a18a5a80cf019c0c080a3132e30043208a57004229441748a5305720614032852114b619ac05e8c59190628f446488a122e102f605189971802190452b802114a2313c52d866b00ca14dc29a876b14060ae40c2847b05d2294c290818712361a5c4ad869d0d3602f407c8a3d076e03142b380c303ba1e84640801912c903e62d69170818b11ec1db85a9230a0f9408d80190f4a031a05ec02114a219ac48d8893112a36244938d5d0bc632041c581dd22e228f42b38c428147019c05e8b311432031452980a3055e372c5c88a57147a11ec07c8015020a045c34b8d0114b61d742ac81191406048c06b4119867a0f5208bcc5914ad04160108a510cd6296a051c02113a2294405e8b311432031452980670136019429081871236028c52b847b0a4628f41618105113a231440687cd109e16e46ad838b1f460a0c88c8255023e17840e54105824611ec141809b1cbe0b0c44e888f10661f34a6785b91eae16a44858c670152159c00640a3818a294c141802114a202f45988a1900ce026c03286410f1a296c7808a030a6a14dc51e843902460b0c051889d111e20cc3e68327065219dc7ab800d0151031605e80670c5e2e8c7808a03022e28f205ec09b00ca148405e8523147902f60108a51017a27441578185018a294c03380651236296c29a85370a021dac0278a0314ae048c1dc847b0cd6224c4648f5719024ea40ee40c582be296a05ec10514a6031451e8067017a045e6a3815b0029041603380c5147a01940108a510316295c07c80150ed6296c50185350a6e0bd414a8123147a026c48d843901460c9c1948105106e23241ac821d03ba04a434d8fdc820b36243e88927299e02a4671800c81f3019c3278185056a351c50140c580ca14848b88dbd14b60e2c02d81950042294433587350bc60054453876b102e280c14a91b080cf045c52740658042019c515811913a201945988c4f1432265c0628a57020a18bc52980f9149e027427783c7002a1cb451e8699056a243412d8af481f3019c515806516622864082862f14a6031408c812101f228f2090cc4f048503e62cc80f8820b019c5158065166228640628a57189e265c08c89d11e021ca43958a3d09de0ad45278a031a8e35dc00a8893103a0ee44658a53063a413452a40c580ce28ac0328c4f132e19043c68a5b1e021ca45018a3d09de08dc527890302ba156465a40658316296c0628a4f013a0192062c067145604644e8810514a618bc06288f30f2a295c2cc812114060ad43b58185172620b2090c599020a060c529410594ae0084528866b023227440338a2b0e2a246c39a8015013a1dac5278a0305ea449447788f111ea2e646c4880f115a35743ce94cf1772178c12c81490716048450c8db3030a2b4413e89971fea32b408283290ae60322090ca570042294439a8015013a293c335891b1906048452a8697147a45c40928085256a10d432641858e2a28646d98df6824319ac0fd8c7b121a) (ReplayFast.packedGroup 6 0x11c4d2804309ce13cc026c34d00a6292a021c0471512010c01980130022008404e87290e5e1dac13e804d16a6277c196865b142226945348929069a292c0778d2f0a5221d443d86dd0f3a0822026c06900661ca43b5872f008e29f453a8a89150a027453489c3009e0aea023c0690066004c04e8046808701a40198013013a010c4d2804789fe5344394872f0ed60ac402340439512029c04d809d150a1ae432d8069002629a453a8043142200cc67382af13be01340c3827d0022008449480950762233445588b1116622b45e68bc70f2a1e7446494cf1216021478a85590aba158426880c90102319c0504085813a29a4008802112520ce42d48129010e3dc404240958136025459340a794ea01a453e809d14d20044010834d149634bc045887310ee21ec4938bcd1aba2bcc3de88931e2a338419c808500a707140298a38810b270c04d8a7500260f5c04e8b3117821dac4ef818d0cb6533c05380a880d3004c01981a11509014e019809d14d2004401085ed15ca28442a889de80672a140098645138618fc54480330c5a29f431c8a75013a29a4023804f96fa2844143817307d24fb48ae4047938628441438a89043e29f40b98a7514d224a44ef93750632419410c869b0ff21fdc5d68bcd17a22c6455b883919f232dc12a827718ae19b4179805503cd010e4e18a11043e29f453a8225063227e45be93748067004c32289c30c5a29f40b9809d14d20044010876b0d720d3452580331b222d0415b82a9134900ce0098645138618b453e817309fe0f9c4d24013813a00cc5258011069a004c3b38043008e013c0298a7d26f651d4395887b1a6a0ae441186971a064d82029c29b008f010c0098767008e014c4988b9d11a64ac41ae8ac080a700cc009876714fa1cac15b87ca808f010c04e803300220d34009804714fa4dec43b8af30066270ca3a8c72808f027435b893105ae08ea021c09d144a00cc5258011069a004c3208627138632fc53e403380262f84009876700220f340aa40138066004c53a80431512289404e8a69134a091c008802112b205540238a110cb6014c0348697079a02cc35d85a90362224c07c881d010a4ad40658b770eb206fc89f8663086a154a065ce3716220c74040828904e902ce0348011013a28941238033134a010c00980470cb6014c50880210ab2142c71b8943063a224c1448869103a166c13a8f07036101a6008809d144a091c534803300862a240098a75008e196c0298a11004201a42ac850b128603dc44981b1115a2f6490840698022008435d85a90362224c26e88ad0c060ec42de405394d20d3406b8a4a808f00440aa8959013a1dac35c833d069a292c6808d36808729f40218a250066004c0238a8500d2148453e80430066004c53a8a89013a004405986c10fda16b48b8834c808f269404e8a69002200843b58a850d82011c43b805280d329f40348a8480a7458c3ae8b7700a501a6021803300262694512809d14d20044010804710ee22544a186b900a734bc52540478166270c00b8a8914ea02741238bad10aa0f941d8912d02ce011c08284d91421011e4e189df26ea0a640c94043944a00cc009809d134a091c00881c51472166c210886b10aa3c5c03440339512289404e8a69002200cc508876b10520adc0e28a39008629f48ef8a750b3621ac42a8d1b150a0ec49ef86c1209a239407d92b0808700440108033142220a451c8a25013a29a43b58a891bba12fc52540339512289404e8a69002224a40238a7d0066071451c8053008629d42cd8c3b05b62d54336889102ad010e0298697150a011c53e8a25013a29a45448011004200cc51c84bf149613ac0e282470086175411f89c3004a198432f821f050e05cc1bf85fb027a21e40c889350195014e0238a7d144a02745348a89002200cc51c81c5048e014c07bca2514ea166c2108c3b05b621ac3368d5d21ba0baa029ca25013a014c534403380662a12029c04301ee270a019c05301fe177401982c90b5900ce04e8011024a45c40198435256a197c9cc933e81ff014c27b8047013a004416585d5047e0e947a8808515a5014e27b8a251512011c53e809d14d200440108a4b221621dc49388551126356c83d838b0a4212c2023c09d15120d2451282470022014c174804709ee270c0128a750642277c9ba8a850d8216b407f8d9b0cd2009c258809d002210d408e40ff95122a142ec829311921fec493906502ce18741d8924b069a1304525405380a601a614d89c280a7289404e8a69147200440e28a89048e061c02985a30ab201a42cd842110d621541f08a85076244b46e18e3a80d3289404e824714d22a2400881c51472014c2d18559030e04545424053912622544348d5d0942166c6cd838b0cd212ba009ca890086270c512809d14d200444d280531422196c0098621008e07142724013853e02745348a251512091c008802114fa004c1b58521038a292c16791710fa60e2c9e84053813a29a451289a50086270c54480110042014c53e836b14961ae4542405380861dac04e804709c61bba023c6210ba6010c4a886210086009404e80110aa2011c16582b30399011e1008a890c42154450880431386289404e8a69002200840e284e5134a132452588a90d2e256c0298a9f095d010e1698121008e277c1008042808f18ec08f8579134a)))) (q (q (ReplayFast.packedGroup 6 0x6b41a94031a1423a143b686b100c9001601982a1043e1c64470879d001223746ae80050e86326a004c2f901d10016150871911ba3574004821f175a00141948030801319c42134005800a00240cb403183f20c74150871911c21e7446e8bad1aba087c0868737008602d405b80c30fc6218c03f867305ee366c39a835908fa082c09381730061010e0e284530d361a7c228850f0fbe358c1b68e3b0b0a28f2020c1730d5900ce150871911c21e7410f874706a100c61528f1c80470a2c46b8bd104a623843ce88d5156e43548048cad015a01547c3401780722022009c0430026008c01984f301aa18fc14e4013804600cc512803109ba005c14e8641144a00c40198023002e004c4e14017882215da009c01714fa05cc01989a5051a289401884dd00262a44508816b20ea207c1c28af31a5500c600b8a7d0066269452580311062270a018c0230066004c3c68641053a13bc25940178062005c4e1403180461e3401840178046189c0188b2d002e277a018c0230a0e189c0198013053a13742594017806229d40a78033134a0a3401186270eea03547808a251496005c045804116fd008e011804500660812011c02309de004c548804500662a142ec873b14b6403c6ab804e8047004c52580450066269401892ab008e270c3178049056a039c011808b009e23f44ef816505060212024c033002612ca023c01314964aac00990a1006229d40c38033134a004c54880450e7a2a144fc8ca711fa21cc9ba8bcd0bce17941c58669221e1112022c0132142004c548804528a613cc0238049166219144bd404980262a44018804528a613cc53a8a7d09fa270c02489df08063382024c9c300262a4453e84fd00662694542828d02e63384459882319e62df44fc404780262a4402284c528a501160188a7514fa004c27e8033134a0f5c0228acb078e45eca3a838b04f2270c48c917b09de19a4735819f16a6403a022c01307ae29f42cc807b09ba00cc544847b1522148c290831f07622fc445887950b4615646c7403380662dd44ad4033802642840198c010c82534451282e9006201140098a7d00f629a43888a7509fa2a244ad80470c060ec49b9841f273219a464188c9017236247904047951222ac4568bcd11923c846418669025501160188a7500660ba453e80131802190427e94d1144a04c452590a1121a45eca5a88aa8067270c27b803114ea004c548804514fa05cc01980e30eea2a245f688ab21421df434689de8067011401980131522011c382863f27e9011e50889c314fa05cc0098a91006229d44ef827110a618fc4878a24808b136c4ef89c3050200c453a937509ee33ec26d80131522011401986271fc618b451282470692277c4e18281151213dc04d881b10a222444638f65008e03d4850404794d2292c9558f7b19be16a429081ad096205641c58922808b136c4ef89c3050200cc3138a89006229d49ba8013152213dc04d89291422033c542821f02e20bc417980470ff2206c41a88c711f641941ab816702de06b40228a4b211606240694047806233ec53a403387d60ac44ef803109ee09f4009856b019e270c53a803314fa08d4573403387d60ac427b801315221ca42b5803315123cf44fc873b14b624cc54287db0f56443c0bf404180ee2a12019c0130dae1dfc5428271214217648bd854127820df41b14031806600c431085d3008601044308b6112a1010601880330086014c310804109de34242e980130576472c13083c4808300c401980430ba618840098a9101121cec1308a5a80632a1416080310066011c02090328067014c01880130966004c03480490066270c60084828093004c16584828067014c0c38069002600cc53e83bf0efe0e0413f403380a62844143818700262a441958031006617fc03d8049150a1a5c2ea804b28de211a029c0132142010c029807d14fa01a42b580330046025415a8481074a111204ac07d14fa010c02980690ad6269453480311496004c54889c3051a02544be937908ce162a04ac5d300d22542042c1671ce901f6021805300d215ac0188033002601ec3c687ca80f707245444069806200cc00986330c420c02029c3cf09c100c6018805309c500c6018863316d2004c548806909d62cd439d8a8514b6175433f86ed00f624cc0dd803c80d300cc5128053138629f40188633134a01a43ba8b2d1e02277c0b98a39173e04f44238a8480d300c4319806880a700c43198d070f1a014c034c013053a137406091ca80a7004c018863316d21e346838201053a13744a085c52395011e00991ca8063004c2418033008e00c48388131048500c626e804700622e4c2b582ab0e05013e00992ca8063175c00992cb00262a141d2862109ba00c4103812a808f137400980470efe1ca44258a8521421754103819f0255011e26e8033002604c402386210c76148c1388a850a9a175c13d404d8b5e3d42023c4dd06bd00ce019863909ce0ebc021c013090500ce00984830ca2004c548803309fe5344a47888b04e21b3c39d8a5b00f624cc34780c48067004c019804309e6070a021c63900860d1c11940438eee4432019c0130966120c7e290a08027027400980690086011c0198a85009601f2023c043002601a40198a85047e01f2021c013013a00440218767066648246e0804d1349010e009809d0022) (q (ReplayFast.packedGroup 6 0x2864097830516f21c5c8738a56813700840458a5880fb008452c807d01170a3c4da407d8042011452c807d14a20a2c5018e051cb5021e0108a5905160a44501803b132d01f60108a590516293c01080871456296438b88d716aa071402282491406022c0848c891a3a074403e408b808a09f43358a570472396c8508305067a1dbc1b940878042011452c828b0522280c4cb92b902a901e623d866b1fba32040f9822080d70a444cb40678516280a022c02114b20a144e8401b811e066a000c02114b20a2c48d866b00d600dc004871915da3574579817711ae23542f185e5199e181c5cc8ab7028e09cc194821b1086006c85b80450b72000424e83d90729006e17c834b0142109437340018cd6008452c806b1aba366c4da86e700362bb42f2814723fe017c4e88001027a2bcc2b9873514ba246c03388d5156e1ce44f58245051609dc1398081021e0d2c0f380450a6e195c5278b85087101ae0108c0714b1006e0108a5900be274400d85210b7214e429a8aed1456293c46e8cd327ba265a02fc66b052e0524643401b8042296400d8b9b216d006e335801b0dce23245e18066803719ac0108a59069e0d2c38c88d711aa2f3455b80788013008452c866b1536235c5e680370bca23746ae8af30ae6178c0f788d5156e2e64145891b0012366c373821d00be16e485b9125001a0d2c4e88153003609d43f48997010e030a02fc66b1536235c5e685e511ba07bc5798d5d17320a2c03587470066010c02f81f480d719ac85b912505f207fa004c02114b219ac54d88d7179a00dc2f288dd1aba2bcc2b985e303de235455b8b990516246c2128009216e410489282f903fe0284573832901910026335802114b22a6c46b8bcd006e178c21285e511ba07bc470879d15e6357414587470066010c3f387f100be274403580450dba12741ac80090b4214f202fca9b11ba35743358af30ae6235455b88d7179a0a2ca6788e301da06ca01bc02114b22a6c46e8d5d11ae2e645e6891b051619ac01b91970dc63f7410b85e50bc6017c21289d105ea238c892803303ae03b4094816080bf1b5c0108a590cd61ce44f58a53153623746ae80370dc6017c10b91970116235455b88d7179a0a2c1a485e51d0a4284360809c80bf008452c8a9b11aa2adc46b8bcd05160d248ff80790bca41d418e814914ba274452a82450bb21b0404d40378042296454d88d7179a1ce44f5866b14aa00dc2f28149022d00de0108a59153623746ae866b00be1134373821d12361ce434f8a5d14aa00dc34b808b14a6235455b88d717322f344f5828b06921b5c2f285e3013a274417a88e3224a075c07685b902c2008c2cc831d0f02413204ec5d9049209140a987e90fca05ec139831d01371d946f3904d037e025643887808117008452c8a9b11ba35743358c9b1b36113402fc02114b21cd402f4079a3fe09ca02fca9b11c21e7446a8ab711ba357446b8bcd051619ac84086ad0416230c0d683290fea0d5c139821f23fe05ea02cd0810e4e082a00dc13d00421ce44f5824506920b9c00d8a2b00f246fa006c02114b2322409e805905ea274417689eb05ee0be4527802114b20b9c48d871711ae237446f8bcd16aa357457981ef178e1e542b9800d145607146be83930036128c050899700be1e8c06482a3034a202a006c24512360994135827d00b601d44cb8123015602940438129001a16e42d540598e6a29740108a5905ce01644e887171e6e235c09e81d116aa01f472c8089940609145c3915304d501f648d8a2b038a0e4c39c84a301d6071a02cc02114b2322439a8a5d14060bbc4f5833d00422964527888518d60bec17e891b0496093c38c88d711ba237c4708d5d15e607bc3ca857300fa01643738c81084a021644180ac80b32f34635822103be1b7440288070b72030c10a82dd01a2016408381110b4d01f63718fa903bd01de31e81c0806300c472d406d80421c6c52c404180420a2c52c401b813609240e8802114b2246c335871711ae23745aa90e51aba2eb450c80db005601dc50182f900fe028445d87a3003601b464d8d9b19761cd42268fbf008101b606d81d101621f240ff800100da1d1c251407b8042296403d89d1049e1d1c655407b940607440108a590e32235c8728a1916aa246c124802b132e0afc06d8739038d01de5e6802114b20a14148828b13a2265c501802b188a2862025c02114b228f438b88d716aa036c335849d12360a3c02580050a76280c643802114b20a3c38b88df178e23544908ab711ae2f3448d8143029a053c4e88c450bc6286424f802b01e2447c4cb404b851e1c5c46b8b5501b623544908ab7173219ac2518c890e9603ac0a1814d009603c2034c02114b2019c46b8b55173201ec3358bcd01b6235455b88dd1aba1274145807700fa1cd482082f7299e297403489d1008a014a03ec28b009606ca03dc53b210642da03bc8d5124223746ae87bf0896375c80e40698cd600446228a55005e2862032c73914b501560b48a5480a729fc0088a52809f29440088a768097024413a81131fcd0126252939f00d9011e4a49476808b1d0c0108a590e32235c39c89eb11ba357412c8af3179a28ac29d8539123604347428033008602848cb821d0d361b9c061885f08fa35f46b48a50808717fc10d80c90dc2112409f403391c21e7446a8ab70652) (ReplayFast.packedGroup 6 0x8c00c801f143200bc4b4800d0ab200cc0188a531c76009c18e845f229a059c8964031826a02d401c8889118215ec48686ab0ce2055a006c023000a280c0108a590002293c020871b11ae2e6489286690032007c50c802f05ea2dcc0e98bd104a6237c3ca88d5156e1cd448d8ef91f4e088c67681af026a0032017c4470079008e85082c91d09007e0028a0305ea01040108a590002293c38d88d7173244943348bd104a623843ce88d5156e246c00c801f063a493c1a88969023637cc8a68f41088e43b4096401f800a280c0108a590002010438d88d717324494334801921423a1400f8a3d16ee073a00fce85000a280c0108a590002293c020871b11ae2e6489283d705ea2dcc0e98bd104a6237c3ca88d5124242840e7875f0ab21e042d184c10dae10a410940199d0a006472d401d9936366c2268058803306fc33183870cc100360108a590002293c0028a03052e1c6c46b8bd10cd22f0c52a82f500ca27ac52e891b14a61b04013910f0816331c011803303a60c7419380af0142073c3af80c9118215645bb878108e228f436b83b30d4e1152002ca5514b6003452980050e7227ac8508017867a38ea002d0a1001a294c00b85590042000452d804114b200144e88349149e246c5bb86cd0032177c3c28f6d136a286438e88dd11aa237c39c814b10aa2adc3ca89eb1df215c452b8ced08f62c7c2988537035a02b402e88452499006652d8739001a294c00b8b77067e27ac2b88a550bb206fc88781e51992037421b935c802f00840008a5b008200345298a59000a27441a48a4f1236164c16b885b033a1c6c232846111ae23745cc87391aba27ac2b88a570032294400b8c4b0cd6061c0a88a550bb200bc72a8a19084602f403c401988ca00349338a52802f0034529817f225a2952006ca5b1cb242840068a57190a2562006c0210002010452c800513a20d24527871911ae237446f8b551aba1e540068a2b038a039400b84790092168c2d5869b0d3a042c1de8158802f008452c8001149e00144e8800d14560064020871911ae2d540e280e511ba2bcc5d688d5058a246c00b80af136a200c00e84a3049e3cb40db87b300c5007648d802114b2000452780410e32235c0728b5515ae2f44107825080330bec3398108802f008452c800513a20104000871911ae293c0068a2b110a07145aa84a109460ef40c380e511be1e5446e8af310aa35741a4891b015a1e9400c8063015a21140508175072e077c1da8f9503aa3202006c00513a2008452c804100021c6446b8b9911be1e5400f818714aa00c401b869d0d362f1c46e8af31aba0d24527804b05f61d143a3800d14a2007423c86e70b56168c110810b002d00760c380010082293c48d80ad0142077c3d280431902007450c927300ee13d44cb400d8082008452c80010e32235c5e6800c809700144e8802114b20104000871911ae2e6446f8795003e061c0188037093a23746ae8bd1179a0d24527891b164a094402d804b0e96148429a81cb08f628642378a51299e02142f1404b8d36008452c804100021c6446f8795149e246c33886730e86046201bc0210002010452c8a4f02a214dc17e86d9009900c600f818714aa008452c800513a20104000871911be1e5446a8ab711ba357446b8bd117320d2452780310092012c01b81510a6e0bf436f804d9c922c92025c2fb17e5012623c8f9c806f010448d80928063000452786e31f2a19a43358a1914a2175437e401f858a26d40108a5900821c6446a8ab7069205cc1398277021e01cc84b40058146295c0028154801b00342f1400594b6008452c80410e36235c5e68a5506920c146b48a510e6a2ee40028a5d027a022451540058082008452c8001149e19ac5dc807b021100060fb800514aa000416487648003007c4e880551406008452c829700621c64002806513d607dc52d800114a20bd4470879d063a0d04779808c803f0154501803114b6007c52a85d514b61ce46ab89ea806300c452b401f80022942002c031000900260df85d51bcd00160108a5900aa280c52b807d147a156448d828b000a286438f88dd11aa2bcc00f800914a200dc52d4009804229642ac807d00aa280c145871f11aa24840048066803f24841db8ab3098e1a6c101400980aa280c2ac806d00fa295c0fe8a5d10e2001400484f100ea01b4026875e8013286451e802114b20a2c38f88d5124223745d688d716aa07b448d8a2b194e358c7f3823107620ecc048808f0ba61e14063861d136a1f1c06f8167043e32ec0c883db02820122002c0551406295c52d800114a207f452e806d00ea00142768f550b5e1d7a000c02114b20004004805f13a100160fe8a5b0042296452b805514060a2c52e806d00d61ce44f588d51242235c5aa807d147a15645158ca71ac63f9c4cb83b1010213ec29f85b70b76007c4da80050096128c5288a5500b617546ab83ee803f13ec02a8a0300d2007c528863d080d01f62c281f680eb01d40fb834102a901d602a8871068901b682c8a5d10e21b2452a40318062296a035c04100d9019e51e8ca7132d015602a90a0808b1dc43e2893f02c501060108a590116011403e806714560104501802114b20a444cb80750a960c3c156406782aa01140108a59013601ac5288e0500cd01ae0108a5900d6011403e809b0042296414580871406))) (q (q (ReplayFast.packedGroup 6 0x321c05f88d711ba235409c8bcd1aba2adc2f1908104ea02040078a4b0122002c01c820b0fe645cc0bd400f8026000439b815521420f343c08b850332003621081b08017004c5468a9b11aa2adc49481b8800f004c3418681000a000439b8a8d02aa4284003809f0ae217645618a110516002c4e190cd22b20d5478683b11672059c00280010e6e428455b892104e6442418e8a4b16ee38ea005c013000a000439b8155214215c4508868114ea19a45468187232629c412f88d7048a451c8df8bcd0362178c21086290341001e00280010e6e29f40038013000a000439b8a8d0dae0554850905918e228441458a9b064e0ca446a8921001637545d884510d5602dc461400b800a0554850831d013e2b0c000873702ce09bc00690fd1495001e009800500021cdc5468a7d12520554850800718e228441458a9b017e237446a817902ee2bcc55b892104ea02040058341007a111c9138a4b0122023c096400b800a0554850800b001b011c3b286fb03c22dda005c0010e6e24a45258b2f00e1001e009800500021cdc54681552142059c64280bf142100160098011259a001406c8509083e003c003800b001a2a4400f85170e2e235c5e680210d2e4bb41918057005a19ac00c85e300a60e2c362844480431774a318b12803f004c008800b001a14249668005001e001c20f85dd01b2144481987ab00ae4bfc0df81e50cce29fc34b8717003319a420f85dd11ba007c57980350c0611047c7400b8a1200449668005001e001c20f85dd01b21cd400c91d1206619a43d583230016235c46e8bcd15e6178c1c583891d160ec401e8bf1037e079453e400b80261062003ca750e6a013a002c011259a00145b8841f0041001600880050e6a003420f851d000e29dc9668023048a4bcc38e88d713c224ac2909351238e2b0c51d800b110a06ac50940238026008c00880050e6a107c28e8b710ab2177496682e505be408c0df851500524d449b283890cbe015c52683b10d2e1abc69a8a7e804700440028735001a107c28e852116e2177496692450cce394c0df8a3b007a167c6a94005883e001428e4021a8c611a42ee81bd26d207a492182e08033004496680d90a26177400c401f91ae23745e68af300c2178a002c011259a177420f800501b20066028801300224b34002800f0a22006420f85dd0a422a3438b88dd15e6007c9a885411472354c1c5842107e21d3c53e401f80260044546871711aa24845448a4b14d24aac67684c1144a0ec433d839d1899001600c8b710bba0044966801f28c6394c9a880050339007e42d935125fe00b40de81e9041a0b8200cc41f0bba0044966802100322dc49b281bf2732199c014801f05c1008620f85dd00224b3406c800f00a20082007c0d9083e17740078665273200d4207803c8043004c5448011083e17749668a91151a29d438b88d711ba2f3457980210cf60e2c21f85e3006a19a49b4402187620f445f88a7c803300449668bb50042471c00c854704b900865da85211472004496685dd083e2dc400287970042009c9b280231495009e0df939908864d72010c011259a2ed4002879716e2008417281bf26c9008e0098a8d048a277c5b882850ab2358c24b8d4a8043004c5da8a4b00224b3454685dd083e2dc42ac80050f2e0b7c556851507120ec40108d62800b2dc42ee8011000a15fc87a82071a85008600994871519001600990a115224adc36b8a8d1252111c35986ed083a0fd40108a750a3e14844e185590afe29a438b88d711be2f343ca85a30bba0cbca268e5301c219a451c8c89188a0ddc0a6800480432a4495b85dd00262a4495b90a1151a4b3401f8021083a147c2bf8a6908ca156452586ed14ea0fd4197944d15c6394c08186691472009ca4c8023068a020404b8ded1fce21cc1428bcd13be311401d8a24804f004c54680b90716469a011c0131472428454892b707ea0cbc07e810102065134041803f083a147c29092cd0dda2a34a4c83451d1608e41c586d31582352c1b082910a0a2692010d3650bba473a00ac5d9037e443c0d481e48027005400087370025007e16490c880331e5c1fa841d0a8e471c28f91fb037a491417187110c8d005600880150e6a004a006c015151d00060008a5a800b02848d64001800227447428b7d1cb500067428e5b0082008452c8001000a280c17a871b11ae2f44129805b001a14840e28019088e007c01e81bf048212e200fc019001a1d0c0108a5900820004527871b11ba35748508e850d2e1ac479f8a568033008452c8041000a280c38d88e10f3a0bd400c801f00460d6492781f10066030a011c91b0002293c00685350a6e006401180ad0f8e007c298800514060bd4020802114b21c6c46b8bd104a623843ce88d5156e046c09180c300de43ac05d4023800200340e28521000a280c17a80410042296438d88d717a2094c02d8c4b1952294200fc001149e003429a85370a620714290800514060bd4020802114b21c6c46b8bd104a6016c470879d11aa24845b9891b0f8601fc62e8123132e01bc7cf8f59147900660008a4f001a14d429b802114b201040028a030e3623843ce88d5156e0bd45b9891b0b3a0d649278c5d1be60ca4114400d804229640208001149e0014501871b11be1e5446a8ab711ba2bcc46b8b9905ea2dcc8508e850e6a246c892866903a6) (ReplayFast.packedGroup 4 0x44fc16c935d1eda17bc12b80f3144a12e40e2889680172ddc93384650339002600980052142000439b8007000619fc0aa8009079a1e042c2882f07a2499a004c013000a000439b8a4b21420554003867f000640f45468a11051617fc19180e10cd2416438c88dd11aa357455b800b06821e1432c8015240220bc00489c30b7616cc31182450132007401282bd019a2692005c01300021cdc546871911c21e7446a8921156e28448508323001e499c18e83b1017e09d4575803d2212059c048844724b2034c4e14007801a00f40028669000e002c6648155037e0b1c2ee8acc801b19a400380050016428401f800d16ee1d92006c0130cd200140008737151a29d48d380130cd200140008737151a29d40aa80110bca2bb446e871905160a141488a1113be269495c802b0019004601f8669000e001400590a1002200643b885968033004c1a4800500021cdc525803f151a0c8c53a892902aa4284561834d0e2e237446a88df1aba2bcc49087951a5e4424a6190fd085626941d8801914fa176400b86150706061c3188a25048e3dec0e540198026292c5468929294e51d400d802b0292277a008c005007e19a4003800b2142003e009875f012a1d92005c013000a000439b8a8d064629d40aa90a120b20c741a0833d007a2844223828b1536)) (q (ReplayFast.packedGroup 1 0x14000865f02aa19840df822e8003004c00290a100021cdc003800302aa002400b85590cfe0114561833d06461a1481e8a8d001606fc3c28659002a) (ReplayFast.packedGroup 0 0x12b6001485082c90bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h79 h91 h97 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2613⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,⟨(R u27 Z1377 27),(R Z4158 u53 53),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2035,Z2782⟩,⟨⟨(R u70 Z677 70),Z3885,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1505,Z2270,Z2903⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R Z4011 u126 126),(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,(R u97 (R u65 Z1676 65) 97),Z2411,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3578,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1184,(R Z4108 u53 53),Z1184,Z1184⟩,(R Z1902 u69 69),Z2675⟩,⟨⟨Z538,Z3778,Z538,Z538⟩,Z1393,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2815⟩,⟨⟨Z755,Z3927,Z755,Z755⟩,Z1536,Z2329,Z3095⟩,⟨⟨Z987,Z4028,Z987,Z987⟩,(R u97 Z1724 97),Z2450,Z3351⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u79 79),Z3632,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u79 79)⟩,⟨Z1214,Z4125,Z1214,Z1214⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨Z570,Z3824,Z570,Z570⟩,(R Z1425 u91 91),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2843⟩,⟨⟨Z847,(R Z3969 u53 53),Z847,Z847⟩,Z1575,Z2356,(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4045,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u97 Z1773 97),Z2475,Z3410⟩⟩,⟨⟨⟨Z428,Z3690,Z428,Z428⟩,⟨Z1307,Z4141,Z1307,Z1307⟩,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,(R Z1478 u125 125),Z2254,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3994,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1620,Z2386,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u44 44) u52 52),Z2560,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3550,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1153 71),Z4096,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,⟨(R u27 Z1381 27),(R Z4163 u126 126),(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2043,Z2791⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2276,Z2908⟩,⟨⟨Z952,Z4015,Z952,Z952⟩,(R (R u97 Z1687 97) u105 105),Z2419,Z3320⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1191,Z4113,Z1191,Z1191⟩,(R u6 Z1921 6),Z2679⟩,⟨⟨(R Z552 u44 44),Z3784,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1413,Z2154,(R Z2829 u53 53)⟩,⟨⟨Z777,(R Z3935 u126 126),Z777,Z777⟩,(R u27 Z1540 27),Z2333,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z995,Z4032,Z995,Z995⟩,Z1731,(R (R Z2460 u44 44) u64 64),Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨Z576,Z3828,Z576,Z576⟩,(R u61 Z1443 61),Z2201,Z2847⟩,⟨⟨Z854,Z3979,Z854,Z854⟩,Z1587,Z2362,Z3178⟩,⟨⟨(R u6 Z1060 6),Z4050,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,Z2483,Z3417⟩⟩,⟨⟨⟨Z437,Z3710,Z437,Z437⟩,⟨(R Z1319 u122 122),(R Z4145 u126 126),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u6 Z648 6),Z3873,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,Z2258,Z2887⟩,⟨⟨Z899,Z3998,Z899,Z899⟩,Z1628,Z2390,Z3296⟩,⟨⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R (R Z2566 u49 49) u58 58),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1163,(R Z4100 u126 126),Z1163,Z1163⟩,Z1880,Z2630⟩,⟨⟨(R u27 Z493 27),Z3759,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u27 Z1385 27),(R Z4167 u126 126),(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2051,(R Z2803 u126 126)⟩,⟨⟨(R u7 Z704 7),Z3911,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2306,(R u121 Z2943 121)⟩,⟨⟨(R Z973 u52 52),Z4020,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,(R Z2430 u79 79),Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1198,Z4117,Z1198,Z1198⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨Z558,Z3791,Z558,Z558⟩,Z1417,(R (R Z2164 u105 105) u122 122),Z2834⟩,⟨⟨(R Z786 u79 79),Z3947,(R Z786 u79 79),(R Z786 u79 79)⟩,(R u27 Z1545 27),Z2341,(R Z3103 u123 123)⟩,⟨⟨Z1001,Z4037,Z1001,Z1001⟩,Z1746,Z2466,Z3378⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3653,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4133,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1977 7),Z2699⟩,⟨⟨Z580,Z3832,Z580,Z580⟩,Z1459,(R (R Z2219 u105 105) u123 123),Z2856⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,(R Z1609 u64 64),(R Z2378 u126 126),(R u61 Z3227 61)⟩,⟨⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u97 Z1786 97),Z2487,Z3434⟩⟩,⟨⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R u27 (R Z1343 u25 25) 27),Z4149,(R u27 (R Z1343 u25 25) 27),(R u27 (R Z1343 u25 25) 27)⟩,Z2016,Z2767⟩,⟨⟨(R u70 Z661 70),Z3877,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1492,Z2262,Z2892⟩,⟨⟨Z905,Z4002,Z905,Z905⟩,Z1634,Z2395,Z3300⟩,⟨⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1834,Z2580,Z3498⟩⟩⟩,⟨⟨⟨⟨Z162,Z3572,Z162,Z162⟩,⟨Z1174,Z4104,Z1174,Z1174⟩,(R u97 Z1889 97),(R Z2644 u123 123)⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u79 79) u91 91),Z3763,(R (R (R (R Z526 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z526 u67 67) u73 73) u79 79) u91 91)⟩,Z1389,Z2061,Z2811⟩,⟨⟨Z746,Z3919,Z746,Z746⟩,(R Z1532 u126 126),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z978,Z4024,Z978,Z978⟩,(R Z1718 u33 33),Z2435,Z3335⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1207,(R Z4121 u126 126),Z1207,Z1207⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨Z566,Z3817,Z566,Z566⟩,Z1421,(R (R Z2168 u105 105) u122 122),Z2838⟩,⟨⟨(R u1 Z795 1),Z3957,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1558,Z2346,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z1032,Z4041,Z1032,Z1032⟩,Z1763,Z2470,Z3385⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3660,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1468,Z2250,Z2862⟩,⟨⟨Z884,Z3990,Z884,Z884⟩,(R Z1613 u64 64),Z2382,Z3247⟩,⟨⟨(R u70 Z1089 70),(R Z4058 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,(R u121 Z2525 121),Z3443⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z3722,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4153 u53 53),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2025,(R Z2776 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1497,Z2266,Z2898⟩,⟨⟨(R u27 Z916 27),(R Z4006 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1638,Z2406,Z3310⟩,⟨⟨(R u7 Z1130 7),(R Z4088 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R Z2591 u122 122),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3524,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3749,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u27 Z1378 27),(R Z4159 u53 53),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2038,Z2783⟩,⟨⟨(R u70 Z679 70),Z3886,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1506,Z2271,Z2904⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R Z4012 u126 126),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u97 (R u65 Z1679 65) 97),Z2413,Z3317⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3579,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1186,Z4109,Z1186,Z1186⟩,Z1905,Z2676⟩,⟨⟨Z544,Z3780,Z544,Z544⟩,Z1394,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2823⟩,⟨⟨Z758,(R Z3929 u53 53),Z758,Z758⟩,Z1537,Z2330,Z3096⟩,⟨⟨Z990,Z4029,Z990,Z990⟩,(R u97 Z1725 97),(R (R Z2456 u44 44) u64 64),Z3352⟩⟩,⟨⟨⟨Z315,Z3633,Z315,Z315⟩,⟨Z1215,Z4126,Z1215,Z1215⟩,(R u70 Z1951 70),Z2692⟩,⟨⟨Z572,Z3825,Z572,Z572⟩,(R Z1426 u91 91),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2844⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,(R (R Z1581 u79 79) u91 91),Z2357,(R u61 Z3166 61)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),(R Z4046 u126 126),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u97 Z1774 97),Z2477,Z3412⟩⟩,⟨⟨⟨Z431,Z3696,Z431,Z431⟩,⟨Z1312,(R Z4142 u53 53),Z1312,Z1312⟩,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1479 u125 125),Z2255,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3995,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1621,Z2387,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3551,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1155 71),(R Z4097 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3756,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u27 Z1382 27),Z4164,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2045,Z2792⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,(R u61 Z2279 61),Z2909⟩,⟨⟨Z954,Z4016,Z954,Z954⟩,Z1693,Z2420,Z3321⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3608,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1193,Z4114,Z1193,Z1193⟩,(R u6 Z1923 6),Z2680⟩,⟨⟨(R Z553 u44 44),Z3786,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1414,Z2156,(R Z2830 u53 53)⟩,⟨⟨Z778,Z3937,Z778,Z778⟩,(R u27 Z1541 27),Z2334,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z998,Z4034,Z998,Z998⟩,Z1733,(R (R Z2461 u44 44) u64 64),Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1280,(R Z4130 u126 126),Z1280,Z1280⟩,(R u7 Z1967 7),Z2696⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,(R Z1449 u25 25),Z2214,Z2849⟩,⟨⟨Z856,Z3980,Z856,Z856⟩,Z1589,Z2366,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1069 6),Z4051,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1780,Z2484,Z3425⟩⟩,⟨⟨⟨Z440,Z3712,Z440,Z440⟩,⟨(R Z1320 u122 122),Z4146,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2005,Z2764⟩,⟨⟨(R u6 Z650 6),Z3874,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,Z2259,Z2888⟩,⟨⟨(R u27 Z900 27),Z3999,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1629,Z2392,Z3297⟩,⟨⟨Z1105,Z4081,Z1105,Z1105⟩,Z1830,(R (R Z2567 u52 52) u58 58),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1168,Z4101,Z1168,Z1168⟩,(R u97 Z1883 97),Z2639⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,Z1386,Z2054,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u126 126),Z2311,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z975 u52 52),Z4021,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,(R Z2431 u79 79),Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1200,(R Z4118 u53 53),Z1200,Z1200⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z563,Z3792,Z563,Z563⟩,Z1418,(R Z2165 u105 105),Z2835⟩,⟨⟨(R Z787 u79 79),Z3951,(R Z787 u79 79),(R Z787 u79 79)⟩,(R u27 Z1546 27),Z2342,(R Z3104 u122 122)⟩,⟨⟨Z1002,Z4038,Z1002,Z1002⟩,Z1751,Z2467,Z3380⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4134,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1460,(R (R Z2220 u105 105) u123 123),Z2857⟩,⟨⟨Z866,Z3987,Z866,Z866⟩,(R Z1610 u64 64),(R Z2379 u126 126),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R u121 Z2516 121),Z3436⟩⟩,⟨⟨⟨Z460,Z3718,Z460,Z460⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4150,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,Z2017,Z2768⟩,⟨⟨(R u70 Z664 70),Z3878,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1493,Z2263,Z2894⟩,⟨⟨(R u27 Z907 27),Z4003,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1635,Z2399,Z3307⟩,⟨⟨(R u7 Z1120 7),(R Z4085 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1835,Z2583,Z3505⟩⟩⟩,⟨⟨⟨⟨Z163,Z3574,Z163,Z163⟩,⟨Z1176,Z4105,Z1176,Z1176⟩,(R u97 Z1890 97),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3764,Z527,Z527⟩,Z1390,Z2062,Z2812⟩,⟨⟨Z749,Z3921,Z749,Z749⟩,(R Z1533 u126 126),(R Z2326 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z4025,Z979,Z979⟩,(R u97 Z1720 97),Z2437,Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3618,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1210,Z4122,Z1210,Z1210⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨Z567,Z3818,Z567,Z567⟩,(R Z1422 u91 91),(R Z2169 u122 122),Z2839⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3959,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1562,Z2348,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z1034,Z4042,Z1034,Z1034⟩,(R Z1768 u33 33),Z2471,Z3386⟩⟩,⟨⟨⟨Z421,Z3663,Z421,Z421⟩,⟨Z1297,(R Z4138 u126 126),Z1297,Z1297⟩,(R u71 Z1993 71),Z2739⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u79 79),Z3861,(R (R (R Z627 u69 69) u73 73) u79 79),(R (R (R Z627 u69 69) u73 73) u79 79)⟩,Z1471,Z2251,Z2863⟩,⟨⟨Z886,Z3991,Z886,Z886⟩,Z1616,Z2383,Z3257⟩,⟨⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,(R u121 (R u97 Z2528 97) 121),Z3446⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z3724,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4154,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,Z2028,(R Z2777 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,Z2267,Z2900⟩,⟨⟨Z921,Z4007,Z921,Z921⟩,Z1639,Z2408,(R Z3311 u126 126)⟩,⟨⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1840,(R Z2592 u122 122),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1150 71),Z4094,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z478,Z3750,Z478,Z478⟩,⟨(R u27 Z1379 27),(R (R Z4160 u53 53) u126 126),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2040,Z2785⟩,⟨⟨Z682,Z3895,Z682,Z682⟩,Z1508,Z2272,Z2906⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u91 91),Z4013,(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z950 u67 67) u81 81) u91 91)⟩,(R u97 (R u65 Z1682 65) 97),Z2414,Z3318⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3591,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1187,(R Z4111 u126 126),Z1187,Z1187⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨(R Z550 u44 44),Z3782,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨Z760,Z3931,Z760,Z760⟩,Z1538,Z2331,Z3097⟩,⟨⟨Z992,(R Z4030 u126 126),Z992,Z992⟩,(R u97 Z1727 97),(R (R Z2458 u44 44) u64 64),Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u121 Z1249 121),(R Z4127 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,Z2693⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,Z1428,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2845⟩,⟨⟨Z850,(R Z3975 u126 126),Z850,Z850⟩,(R (R Z1585 u79 79) u91 91),Z2359,(R u61 Z3167 61)⟩,⟨⟨(R (R Z1055 u69 69) u81 81),Z4047,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u97 Z1775 97),Z2479,Z3413⟩⟩,⟨⟨⟨Z433,Z3707,Z433,Z433⟩,⟨(R Z1317 u122 122),Z4143,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3867,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1480 u125 125),Z2256,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3996,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1622,Z2388,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1156 71),Z4098,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R Z1875 u5 5) u33 33) u53 53),Z2626⟩,⟨⟨(R u27 Z486 27),Z3757,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u27 Z1383 27),(R Z4165 u126 126),(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2048,(R Z2800 u126 126)⟩,⟨⟨(R u7 Z697 7),Z3905,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R Z2298 u41 41),Z2910⟩,⟨⟨Z957,Z4018,Z957,Z957⟩,Z1704,Z2422,Z3322⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3610,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1194,Z4115,Z1194,Z1194⟩,(R u6 Z1924 6),Z2681⟩,⟨⟨Z554,Z3787,Z554,Z554⟩,Z1415,Z2158,(R Z2832 u53 53)⟩,⟨⟨Z781,Z3940,Z781,Z781⟩,Z1543,Z2335,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z999,Z4035,Z999,Z999⟩,Z1736,Z2462,Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1283,Z4131,Z1283,Z1283⟩,(R u7 Z1968 7),Z2697⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,Z1455,(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨Z858,Z3982,Z858,Z858⟩,Z1595,Z2368,Z3211⟩,⟨⟨(R u6 Z1071 6),Z4052,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u97 Z1783 97),Z2485,Z3432⟩⟩,⟨⟨⟨Z442,Z3713,Z442,Z442⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,Z2765⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2260,Z2890⟩,⟨⟨Z902,Z4000,Z902,Z902⟩,Z1630,Z2393,Z3298⟩,⟨⟨Z1110,Z4082,Z1110,Z1110⟩,Z1832,Z2570,Z3491⟩⟩⟩,⟨⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨Z1170,Z4102,Z1170,Z1170⟩,(R u97 Z1884 97),(R Z2641 u123 123)⟩,⟨⟨(R (R (R (R Z521 u67 67) u73 73) u79 79) u91 91),Z3761,(R (R (R (R Z521 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z521 u67 67) u73 73) u79 79) u91 91)⟩,Z1387,Z2059,(R Z2805 u126 126)⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,(R Z1530 u126 126),Z2317,Z3052⟩,⟨⟨(R Z976 u52 52),Z4022,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1715 u33 33),(R Z2432 u79 79),Z3331⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3615,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1202,Z4119,Z1202,Z1202⟩,(R u70 Z1940 70),Z2685⟩,⟨⟨Z564,Z3810,Z564,Z564⟩,Z1419,(R (R Z2166 u105 105) u122 122),Z2836⟩,⟨⟨(R Z789 u79 79),Z3953,(R Z789 u79 79),(R Z789 u79 79)⟩,(R u27 Z1547 27),Z2343,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z1003,Z4039,Z1003,Z1003⟩,Z1752,Z2468,Z3382⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3656,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4135 u53 53),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1979,Z2730⟩,⟨⟨(R Z601 u5 5),Z3858,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1465,(R Z2221 u123 123),Z2858⟩,⟨⟨Z868,Z3988,Z868,Z868⟩,(R Z1611 u64 64),(R Z2380 u126 126),Z3245⟩,⟨⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1797 u67 67),(R u121 Z2519 121),Z3437⟩⟩,⟨⟨⟨Z463,Z3719,Z463,Z463⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z4151 u126 126),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,Z2019,Z2770⟩,⟨⟨(R u70 Z667 70),Z3879,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1494,Z2264,Z2896⟩,⟨⟨Z911,Z4004,Z911,Z911⟩,Z1636,Z2401,Z3308⟩,⟨⟨(R u7 Z1127 7),Z4086,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,(R Z2588 u122 122),Z3506⟩⟩⟩,⟨⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨Z1178,Z4106,Z1178,Z1178⟩,Z1892,(R Z2646 u123 123)⟩,⟨⟨Z528,Z3775,Z528,Z528⟩,Z1391,Z2117,Z2813⟩,⟨⟨Z751,Z3923,Z751,Z751⟩,Z1534,(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z981,Z4026,Z981,Z981⟩,(R u97 Z1721 97),Z2439,Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1212,Z4123,Z1212,Z1212⟩,(R u70 Z1947 70),Z2689⟩,⟨⟨Z568,Z3820,Z568,Z568⟩,(R Z1423 u91 91),Z2170,Z2840⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1564,Z2351,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z1039,(R Z4043 u53 53),Z1039,Z1039⟩,(R Z1769 u33 33),Z2472,Z3388⟩⟩,⟨⟨⟨Z424,Z3683,Z424,Z424⟩,⟨Z1298,Z4139,Z1298,Z1298⟩,(R u71 Z1994 71),Z2745⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u79 79),Z3862,(R (R (R Z628 u69 69) u73 73) u79 79),(R (R (R Z628 u69 69) u73 73) u79 79)⟩,(R Z1476 u125 125),Z2252,Z2869⟩,⟨⟨Z889,Z3992,Z889,Z889⟩,Z1618,Z2384,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1806,(R u121 (R u97 Z2531 97) 121),Z3469⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u73 73),Z3735,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1375,(R Z4156 u126 126),Z1375,Z1375⟩,Z2033,(R Z2778 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3883,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,Z2268,Z2901⟩,⟨⟨Z931,Z4008,Z931,Z931⟩,(R u97 (R u65 Z1670 65) 97),Z2409,(R Z3312 u126 126)⟩,⟨⟨(R u71 Z1142 71),Z4090,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1842,(R Z2593 u122 122),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1152 71),Z4095,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u27 Z480 27),Z3752,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u27 Z1380 27),(R Z4161 u53 53),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2042,Z2786⟩,⟨⟨(R u7 Z691 7),Z3899,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2274,Z2907⟩,⟨⟨Z951,Z4014,Z951,Z951⟩,(R u97 (R u65 Z1685 65) 97),Z2416,Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3598,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1190,Z4112,Z1190,Z1190⟩,(R u6 Z1920 6),Z2678⟩,⟨⟨(R Z551 u44 44),Z3783,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1412,(R (R Z2143 u44 44) u58 58),(R Z2828 u53 53)⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,(R u27 Z1539 27),Z2332,Z3098⟩,⟨⟨Z993,Z4031,Z993,Z993⟩,Z1730,(R Z2459 u64 64),Z3359⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R (R Z1263 u73 73) u81 81) u91 91),Z4128,(R (R (R Z1263 u73 73) u81 81) u91 91),(R (R (R Z1263 u73 73) u81 81) u91 91)⟩,Z1958,Z2694⟩,⟨⟨Z575,Z3827,Z575,Z575⟩,(R u61 Z1432 61),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨Z852,Z3977,Z852,Z852⟩,(R (R Z1586 u79 79) u91 91),Z2360,(R u61 Z3168 61)⟩,⟨⟨Z1057,Z4049,Z1057,Z1057⟩,Z1777,Z2482,Z3415⟩⟩,⟨⟨⟨Z434,Z3708,Z434,Z434⟩,⟨(R Z1318 u122 122),Z4144,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2257,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,Z3997,Z898,Z898⟩,Z1627,Z2389,Z3295⟩,⟨⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1158,Z4099,Z1158,Z1158⟩,(R u97 Z1879 97),Z2627⟩,⟨⟨(R u27 Z490 27),Z3758,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u27 Z1384 27),Z4166,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2049,(R Z2801 u126 126)⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2304,Z2911⟩,⟨⟨Z963,Z4019,Z963,Z963⟩,Z1705,Z2425,Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1196,Z4116,Z1196,Z1196⟩,(R u6 Z1925 6),Z2682⟩,⟨⟨Z555,Z3789,Z555,Z555⟩,Z1416,Z2161,Z2833⟩,⟨⟨Z784,Z3943,Z784,Z784⟩,Z1544,Z2340,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1000,Z4036,Z1000,Z1000⟩,(R Z1745 u66 66),Z2464,Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3652,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1286,Z4132,Z1286,Z1286⟩,(R u7 Z1976 7),Z2698⟩,⟨⟨Z579,Z3831,Z579,Z579⟩,Z1457,(R Z2218 u105 105),Z2855⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,Z1598,(R Z2376 u126 126),(R u61 Z3225 61)⟩,⟨⟨(R u6 Z1073 6),Z4053,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u97 Z1784 97),Z2486,Z3433⟩⟩,⟨⟨⟨Z443,Z3715,Z443,Z443⟩,⟨(R u27 Z1339 27),(R Z4148 u53 53),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2013,Z2766⟩,⟨⟨(R u6 Z653 6),Z3876,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1488,Z2261,Z2891⟩,⟨⟨(R u27 Z903 27),Z4001,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1633,Z2394,Z3299⟩,⟨⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2579,Z3496⟩⟩⟩,⟨⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨Z1172,Z4103,Z1172,Z1172⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨(R (R (R Z525 u67 67) u79 79) u91 91),Z3762,(R (R (R Z525 u67 67) u79 79) u91 91),(R (R (R Z525 u67 67) u79 79) u91 91)⟩,Z1388,Z2060,Z2806⟩,⟨⟨Z745,Z3917,Z745,Z745⟩,(R Z1531 u126 126),(R (R Z2323 u105 105) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z977 u52 52),Z4023,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1716 u33 33),(R Z2433 u79 79),Z3333⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1204,Z4120,Z1204,Z1204⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,Z1420,(R (R Z2167 u105 105) u122 122),Z2837⟩,⟨⟨(R Z790 u79 79),Z3955,(R Z790 u79 79),(R Z790 u79 79)⟩,(R u27 Z1552 27),Z2345,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R (R Z1028 u5 5) u53 53),Z4040,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1754,Z2469,Z3384⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3658,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4136,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z1988 71),Z2733⟩,⟨⟨(R Z602 u5 5),Z3859,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1466,(R (R Z2222 u105 105) u123 123),Z2859⟩,⟨⟨Z882,Z3989,Z882,Z882⟩,(R Z1612 u64 64),(R Z2381 u126 126),Z3246⟩,⟨⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,(R u121 (R u97 Z2522 97) 121),Z3439⟩⟩,⟨⟨⟨Z466,Z3721,Z466,Z466⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4152,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,Z2022,Z2771⟩,⟨⟨(R u70 Z668 70),Z3880,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1496,Z2265,Z2897⟩,⟨⟨(R u27 Z913 27),(R Z4005 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1637,Z2404,Z3309⟩,⟨⟨(R u7 Z1129 7),Z4087,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R Z2589 u122 122),Z3508⟩⟩⟩,⟨⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨Z1181,Z4107,Z1181,Z1181⟩,(R u97 Z1895 97),Z2674⟩,⟨⟨Z532,Z3776,Z532,Z532⟩,Z1392,Z2135,Z2814⟩,⟨⟨Z752,Z3925,Z752,Z752⟩,(R u27 Z1535 27),(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z986,(R Z4027 u53 53),Z986,Z986⟩,(R u97 Z1722 97),Z2444,Z3341⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3620,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1213,Z4124,Z1213,Z1213⟩,(R u70 Z1949 70),Z2690⟩,⟨⟨Z569,Z3823,Z569,Z569⟩,(R Z1424 u91 91),Z2188,Z2841⟩,⟨⟨Z846,Z3963,Z846,Z846⟩,Z1569,Z2353,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z1045,Z4044,Z1045,Z1045⟩,(R Z1772 u33 33),Z2473,Z3390⟩⟩,⟨⟨⟨Z425,Z3689,Z425,Z425⟩,⟨Z1303,Z4140,Z1303,Z1303⟩,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u79 79),Z3863,(R (R (R Z632 u69 69) u73 73) u79 79),(R (R (R Z632 u69 69) u73 73) u79 79)⟩,(R Z1477 u125 125),Z2253,Z2875⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3993,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1619,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z1095 70),(R Z4061 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2541,Z3470⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u73 73),Z3743,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R u27 Z1376 27),Z4157,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2034,Z2780⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1502,Z2269,Z2902⟩,⟨⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z4010,(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z945 u67 67) u81 81) u91 91)⟩,(R u97 (R u65 Z1673 65) 97),Z2410,(R Z3314 u126 126)⟩,⟨⟨(R u71 Z1144 71),Z4091,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2594,Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)

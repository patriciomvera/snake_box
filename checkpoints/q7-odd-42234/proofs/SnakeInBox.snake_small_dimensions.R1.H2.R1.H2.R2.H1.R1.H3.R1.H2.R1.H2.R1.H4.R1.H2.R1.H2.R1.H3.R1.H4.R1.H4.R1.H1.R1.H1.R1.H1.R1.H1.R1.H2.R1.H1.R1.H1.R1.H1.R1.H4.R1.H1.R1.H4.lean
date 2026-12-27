import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 92369177608216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 125358687682646) (lf 15906218155) (lf 15906218155)) (lf 5302214727) (lf 1071986469458690250)) (node (node (lf 963857191810515078) (lf 3309935) (lf 963857191810515078) (lf 963857191810515078)) (lf 846776247694688404) (lf 122609976631495) (lf 1080995317913796814)) (node (node (lf 10805829789) (lf 16643981317) (lf 10805829789) (lf 10805829789)) (lf 7084401006900703232156) (lf 122610245099727) (lf 1153058410315186392))) (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 11274879016) (lf 128104447402149) (lf 128104447402149)) (lf 1663051) (lf 131407277777095)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 52233044189211) (lf 132507192107185)) (node (node (lf 6644097059) (lf 1572871) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 17248788689) (lf 140754468700348))) (node (node (node (lf 1368199) (lf 3506473) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (lf 8855301943827363070096) (lf 6107619411) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 57349) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120665752) (lf 999920078253867162) (lf 8892402629997261095088)) (node (node (lf 55528357437477) (lf 16643981319) (lf 55528357437477) (lf 55528357437477)) (lf 14161633475) (lf 7181492323) (lf 3162371))) (node (node (node (lf 630829) (lf 3359031) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 14631305306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027432139) (lf 59930565173323)) (node (node (lf 702645114753925252) (lf 3359079) (lf 702645114753925252) (lf 702645114753925252)) (lf 29140480991253) (lf 186923151409172) (lf 62129856929895)) (node (node (lf 14832345243) (lf 1572869) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 139103053766861) (lf 16712130775)) (node (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1026932878448541828) (lf 1876069) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 10201137176) (lf 26940786663433) (lf 26940786663433)) (lf 1035941177349128326) (lf 1044961022799544484)) (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 136353804124246) (lf 12684992677) (lf 12684992677)) (lf 7449731143) (lf 1062978719843958954)) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 417831) (lf 8191327264458147414166) (lf 1076488969238724782)) (node (node (lf 106113677893785) (lf 139271) (lf 106113677893785) (lf 106113677893785)) (lf 106115557171377) (lf 14967087313) (lf 1153058409375531192))) (node (node (node (lf 565253) (lf 3359011) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (lf 12396576851988690042896) (lf 68727060930605)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 12765570287955624935450) (lf 141303419363537)) (node (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (lf 6644342851) (lf 17248755873) (lf 901214))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 163834346438699) (lf 1573050) (lf 163834346438699) (lf 163834346438699)) (lf 1053962173263995074) (lf 132506789388457)) (node (node (lf 1677893651) (lf 3293535) (lf 1677893651) (lf 1677893651)) (lf 3557187603) (lf 6107586579) (lf 132507057823917)) (node (node (lf 1946378261) (lf 139269) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 1810525) (lf 811091)) (node (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4899512387) (lf 7181459491) (lf 3227907))) (node (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 16107700336) (lf 3020251173) (lf 3020251173)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 1237015) (lf 3506535) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 1761367) (lf 7584211023)) (node (node (lf 12684861589) (lf 14362001413) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 1135028616763637916) (lf 3080313)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 59930162274341) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 126454038577176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 88520954912905) (lf 3359091) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 9076798001593970114710) (lf 1657386792662171696)) (node (node (lf 7084274890716363292816) (lf 10200743943) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728417) (lf 17248805081) (lf 208915598770236))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 120410416455883) (lf 9076870068535266394278)) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 16174948559) (lf 110016824881924623630434348)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 121510733439179) (lf 132507057856689)) (node (node (lf 15235113123) (lf 15301640199) (lf 15235113123) (lf 15235113123)) (lf 6644392003) (lf 1153043565163184288) (lf 17249050865))) (node (node (node (lf 756683911430455428) (lf 3244337) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431523) (lf 15302344804) (lf 102815948431523) (lf 102815948431523)) (lf 6241755211) (lf 9150666052579048063144)) (node (node (lf 1946361877) (lf 3309923) (lf 1946361877) (lf 1946361877)) (lf 12148170915) (lf 14698569923) (lf 139104127590573)) (node (node (lf 4093911069) (lf 10200743941) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 68725718605901) (lf 2023651)) (node (node (lf 99517413499043) (lf 12080021521) (lf 99517413499043) (lf 99517413499043)) (lf 6778560579) (lf 15369789635) (lf 3416479))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (node (lf 4094042157) (lf 14630469704) (lf 4094042157) (lf 4094042157)) (lf 15906480325) (lf 131407546245323)) (node (node (lf 5838659603) (lf 3441003) (lf 5838659603) (lf 5838659603)) (lf 103916265447603) (lf 1540282755446358086) (lf 13503521126143666995278)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 6376087631) (lf 25233924152)) (node (node (lf 10847144904496058220550) (lf 15704342545) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 56630151028807) (lf 13134568224772871192612) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 138548666662936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12101424440460528091144) (lf 1612349146650951718)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 16040714443) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 16711884953) (lf 1657386792527724592)) (node (node (lf 3422855203) (lf 12080021511) (lf 3422855203) (lf 3422855203)) (lf 1153027620096901280) (lf 17248805025) (lf 141304224653501))) (node (node (node (lf 319495) (lf 3375401) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 129207314784459) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 712787) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 122610245066907) (lf 141303419314353)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 15235326147) (lf 6913040483) (lf 141303956250817))) (node (node (node (lf 237573) (lf 3424565) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 16644522104) (lf 129204361715875) (lf 129204361715875)) (lf 7315529805) (lf 1117024664621449384)) (node (node (lf 86321931657363) (lf 3424613) (lf 86321931657363) (lf 86321931657363)) (lf 837768498751226002) (lf 6241804309) (lf 9298240007368015970476)) (node (node (lf 6241624093) (lf 12080021509) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 12839492372788972978204) (lf 1859763)) (node (node (lf 125905692598437) (lf 1572881) (lf 125905692598437) (lf 125905692598437)) (lf 6778626117) (lf 15504007331) (lf 3547567))) (node (node (node (lf 647185) (lf 3391811) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 16107044936) (lf 7315365933) (lf 7315365933)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 12617996332616565440534) (lf 132507192058063)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 14967070927) (lf 141303956185305)) (node (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 128108474425509) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 127008023044291) (lf 1062977070778040516)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 126458199326806) (lf 11879686309) (lf 11879686309)) (lf 6375989323) (lf 1071986469458690218)) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 118211661586583) (lf 1080995317913796782)) (node (node (lf 106113677910169) (lf 16644087928) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 122610245099679) (lf 1153058410315186360))) (node (node (node (lf 73733) (lf 3211553) (lf 73733) (lf 73733)) (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 1369121227708629008) (lf 128658296356966) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1712209) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 52232909905995) (lf 141303419363561)) (node (node (lf 87650737709102135901454371) (lf 1572999) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 14832771233) (lf 139104060407996))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 981897982156300482) (lf 132506789404841)) (node (node (lf 7748434236364146507923) (lf 3195229) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 5839151171) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648939) (lf 999920078253801626) (lf 9445818464107209818288)) (node (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (lf 15235375299) (lf 6913024067) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3408183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 15302393956) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758980293) (lf 61030076801099)) (node (node (lf 810731505810817156) (lf 3408231) (lf 810731505810817156) (lf 810731505810817156)) (lf 33538930286629) (lf 186922480205844) (lf 7584211051)) (node (node (lf 10805813397) (lf 1572997) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 139103053766813) (lf 16577781975)) (node (node (lf 8412526037914533249156) (lf 14362484822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125357547602052) (lf 59930162520133) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174537) (lf 117657945423896) (lf 31338833174537) (lf 31338833174537)) (lf 1035945575395639430) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 417815) (lf 9076798002144061571222) (lf 1974385)) (node (node (lf 10805813401) (lf 1187847) (lf 10805813401) (lf 10805813401)) (lf 106115557171361) (lf 17248805085) (lf 2072701))) (node (node (node (lf 1122437) (lf 3522851) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 128654135607336) (lf 128104447402121) (lf 128104447402121)) (lf 12175328513094859710530) (lf 135805726941383)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 12396716465226540220432) (lf 68726792429645)) (node (node (lf 155033018785810) (lf 3539321) (lf 155033018785810) (lf 155033018785810)) (lf 136902151184565) (lf 12765561280206010400794) (lf 132507191877809)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 1153043565163249872) (lf 141304224751857))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 1523784) (lf 96218878664867) (lf 96218878664867)) (lf 1053962173398212802) (lf 136904835899561)) (node (node (lf 1946329107) (lf 3318163) (lf 1946329107) (lf 1946329107)) (lf 417827) (lf 14698602707) (lf 139104396091597)) (node (node (lf 4093878299) (lf 1187845) (lf 4093878299) (lf 4093878299)) (lf 103366643826858) (lf 6241869901) (lf 811059)) (node (node (lf 95119098552483) (lf 10201735192) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715075) (lf 106993846205060452603936802) (lf 3260675))) (node (node (node (lf 1286277) (lf 3522871) (lf 1286277) (lf 1286277)) (node (lf 4094009387) (lf 16644571256) (lf 4094009387) (lf 4094009387)) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 1677910035) (lf 3539303) (lf 1677910035) (lf 1677910035)) (lf 11363446580124630417428) (lf 52232641470535) (lf 7449960551)) (node (node (lf 14832345237) (lf 14362386518) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 1826911) (lf 25233924152)) (node (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 1603340847750594628) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 128653061865496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120437257) (lf 1612349146651181126)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 16040730831) (lf 62129722712141)) (node (node (lf 101715631349909) (lf 3391859) (lf 101715631349909) (lf 101715631349909)) (lf 3825639465) (lf 16711885015) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 106115288670369) (lf 14967054497) (lf 208915598639164))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 12483723316) (lf 128105521160357) (lf 128105521160357)) (lf 129206509478091) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 138554572243056) (lf 106114751766697) (lf 106114751766697)) (lf 16174948557) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 121510733439131) (lf 141303419347121)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97322144410151951708749891) (lf 1153043564894748832) (lf 141304224686273))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 15436562534) (lf 129204227498147) (lf 129204227498147)) (lf 7315497035) (lf 1080992019110461608)) (node (node (lf 3556974613) (lf 3342691) (lf 3556974613) (lf 3556974613)) (lf 12148170899) (lf 14698569875) (lf 9298240007368016167116)) (node (node (lf 6241394717) (lf 10201636888) (lf 6241394717) (lf 6241394717)) (lf 102816283967642) (lf 68725718605853) (lf 2023635)) (node (node (lf 125905692565667) (lf 12080783412) (lf 125905692565667) (lf 125905692565667)) (lf 5167980613) (lf 15369789603) (lf 3449251))) (node (node (node (lf 1679517) (lf 3309885) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 15301640264) (lf 7315267629) (lf 7315267629)) (lf 15906611405) (lf 131407546245291)) (node (node (lf 10256777027746147745798) (lf 3457387) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973740197) (lf 1540282755446358038) (lf 132507192090855)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 6376054863) (lf 141303956300009)) (node (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 56630687899719) (lf 1603340847750348836) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1477220814650114056) (lf 13208364209366475784230)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (lf 14966972615) (lf 59930565189677)) (node (node (lf 119309428072601) (lf 3539315) (lf 119309428072601) (lf 119309428072601)) (lf 8120639529) (lf 136354006220952) (lf 132507192107241)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 1153027620096835744) (lf 14832836817) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 745555) (lf 139104127639781)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (lf 864792845361676440) (lf 122610245001371) (lf 132506789224625)) (node (node (lf 55528088969251) (lf 15704580202) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 7181475939) (lf 17249018049))) (node (node (node (lf 630789) (lf 3473717) (lf 630789) (lf 630789)) (node (lf 129205167055019) (lf 16912957564) (lf 129205167055019) (lf 129205167055019)) (lf 6241755205) (lf 1925227)) (node (node (lf 99516071190675) (lf 3457381) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 5570600981) (lf 9298226494919463764140)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 1423171020843745308) (lf 14832853197) (lf 1728691)) (node (node (lf 125906229469349) (lf 1573009) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 15772442819) (lf 3383707))) (node (node (node (lf 148439304372230) (lf 3227973) (lf 148439304372230) (lf 148439304372230)) (node (lf 11879686315) (lf 16643981384) (lf 11879686315) (lf 11879686315)) (lf 5436465223) (lf 131407411962059)) (node (node (lf 711652314142883974) (lf 3342701) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571364) (lf 119311441748167) (lf 132507192058031)) (node (node (lf 999887088878043286) (lf 15704563818) (lf 999887088878043286) (lf 999887088878043286)) (lf 139101174472861) (lf 14967070879) (lf 141303956185273)) (node (node (lf 783718705347707014) (lf 16644186232) (lf 783718705347707014) (lf 783718705347707014)) (lf 98531217785703672605851654) (lf 130307766132933) (lf 3391763))))) (node (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 12483493912) (lf 31338833174565) (lf 31338833174565)) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 128657222615126) (lf 12685025453) (lf 12685025453)) (lf 7449731147) (lf 8781713157805590528170)) (node (node (lf 10330428900450345598996) (lf 3408241) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 466983) (lf 122609976533143) (lf 1080995317913600174)) (node (node (lf 10805829785) (lf 16912449541) (lf 10805829785) (lf 10805829785)) (lf 9298010295745849426076) (lf 1004422578034032798) (lf 1153058410315055288))) (node (node (node (lf 172037) (lf 3244321) (lf 172037) (lf 172037)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (lf 58829979639883) (lf 135805324288199)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660481040) (lf 131956831289446) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 12765570287955625001034) (lf 132507192074449)) (node (node (lf 11208532131) (lf 589831) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 17248788641) (lf 1153060608667254972))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (lf 434227) (lf 5839151123) (lf 139104396091621)) (node (node (lf 981886983818403986) (lf 1089543) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648923) (lf 990912328639266970) (lf 9445818464106941382832)) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 8338874188302428700867) (lf 6913024035) (lf 3195139))) (node (node (node (lf 1286289) (lf 3424567) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 15436611686) (lf 1417261) (lf 1417261)) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 810733704834072708) (lf 3424615) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661720085) (lf 1531274456344330260) (lf 7584211047)) (node (node (lf 12684894365) (lf 589829) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 16980353229) (lf 136356019618006)) (node (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1026932878448541828) (lf 59930162520101) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (lf 1035945575865442438) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 14027448523) (lf 1941613)) (node (node (lf 101715094462613) (lf 3506545) (lf 101715094462613) (lf 101715094462613)) (lf 319511) (lf 9076770979996205891734) (lf 62129856946257)) (node (node (lf 12953329821) (lf 1105937) (lf 12953329821) (lf 12953329821)) (lf 141300197728441) (lf 14967087265) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 12175328519692063703115) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 14027448525) (lf 68726792429613)) (node (node (lf 155037179543579) (lf 3187075) (lf 155037179543579) (lf 155037179543579)) (lf 101716973658265) (lf 12765570287405265141786) (lf 141303419347177)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 6644359235) (lf 999920078052524192) (lf 17249050873))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 14362820694) (lf 102816082665643) (lf 102816082665643)) (lf 1679437) (lf 136905372803241)) (node (node (lf 3556941843) (lf 3342687) (lf 3556941843) (lf 3556941843)) (lf 417811) (lf 14430134467) (lf 139104396091565)) (node (node (lf 6241361947) (lf 1089553) (lf 6241361947) (lf 6241361947)) (lf 103366643826842) (lf 8389369947) (lf 679987)) (node (node (lf 99517145063587) (lf 11274616849) (lf 99517145063587) (lf 99517145063587)) (lf 5167947843) (lf 15504023779) (lf 3326211))) (node (node (node (lf 1417349) (lf 3178813) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 16913006716) (lf 7315234859) (lf 7315234859)) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 47830433718291) (lf 3359083) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 52232641470487) (lf 7449960527)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 52232909938767) (lf 25233924152)) (node (node (lf 6912548903) (lf 15435874321) (lf 6912548903) (lf 6912548903)) (lf 56629748359235) (lf 1603340847750594596) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 10920688686960707141640) (lf 131951596797976) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142154308) (lf 1612349146651181094)) (node (node (lf 270353) (lf 3195211) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 13893198023) (lf 62129722712109)) (node (node (lf 119307817394325) (lf 3424627) (lf 119307817394325) (lf 119307817394325)) (lf 3825639449) (lf 14564384921) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 869298094524989600) (lf 17248805073) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 12886376500) (lf 128104447385737) (lf 128104447385737)) (lf 120410282221763) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 1080978823360118928) (lf 139104396091627)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 121510733373595) (lf 132507057660081)) (node (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 1153042465383121056) (lf 17249050817))) (node (node (node (lf 368657) (lf 3375413) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 15704997994) (lf 129205167038635) (lf 129205167038635)) (lf 5436448837) (lf 1117020816129425576)) (node (node (lf 3557007381) (lf 3375461) (lf 3557007381) (lf 3557007381)) (lf 12550824099) (lf 981902380672499858) (lf 9298240007368016167084)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 8389369933) (lf 2023603)) (node (node (lf 125906229436579) (lf 1523729) (lf 125906229436579) (lf 125906229436579)) (lf 55530505183301) (lf 15772475619) (lf 3482023))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 15435874376) (lf 4094009381) (lf 4094009381)) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 118207768879251) (lf 3178861) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995749) (lf 1540278906820018198) (lf 132507192090831)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 1576312102422495310) (lf 136905775456473)) (node (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 56630687883331) (lf 130307766132963) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 12483625000) (lf 97318121824421) (lf 97318121824421)) (lf 1477224663142154248) (lf 128108608643271)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (node (lf 1071953480082866342) (lf 131956697071716) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 16040714439) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639513) (lf 1794139) (lf 141303419363565)) (node (node (lf 2886000675) (lf 1523719) (lf 2886000675) (lf 2886000675)) (lf 1153027619828400288) (lf 17248788697) (lf 140754468831452))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 680003) (lf 130307900350669)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764072) (lf 120410684874907) (lf 9445818464107210014928)) (node (node (lf 55528894275619) (lf 16107044871) (lf 55528894275619) (lf 55528894275619)) (lf 14161600707) (lf 6778806339) (lf 17248952513))) (node (node (node (lf 368669) (lf 3506485) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 1572936) (lf 129205167022243) (lf 129205167022243)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 6241689621) (lf 9298240007367613317292)) (node (node (lf 10537361557) (lf 1523717) (lf 10537361557) (lf 10537361557)) (lf 1423205656064000028) (lf 16980353243) (lf 135255098540210)) (node (node (lf 125906229502117) (lf 589841) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311491) (lf 15772442787) (lf 3178761))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 16912449608) (lf 11611234469) (lf 11611234469)) (lf 6376005711) (lf 131407411962027)) (node (node (lf 963853893275631750) (lf 3162479) (lf 963853893275631750) (lf 963853893275631750)) (lf 846777897163571348) (lf 135804653084887) (lf 131407411994831)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 14967038159) (lf 141303956054201)) (node (node (lf 1035920284480454790) (lf 16912449553) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 98531217821735768159698950) (lf 130307766132901) (lf 3490067))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 12886147096) (lf 22542605918217) (lf 22542605918217)) (lf 963883583311200390) (lf 8707908163813707907236)) (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 131955757547606) (lf 15906250925) (lf 15906250925)) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 466967) (lf 9076798002144061571270) (lf 1080995317645164718)) (node (node (lf 12953329823) (lf 16912523388) (lf 12953329823) (lf 12953329823)) (lf 9298023808193998979228) (lf 14967087321) (lf 1121531562716496056))) (node (node (node (lf 303109) (lf 3277089) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 58829979607107) (lf 135805324288167)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 12765570287955625000986) (lf 132507192074417)) (node (node (lf 11476967587) (lf 1105992) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 14564335777) (lf 909407))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 163830185680930) (lf 138550545711156) (lf 163830185680930) (lf 163830185680930)) (lf 1053962173398221003) (lf 136905372803301)) (node (node (lf 29138736029715) (lf 3277151) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 6107586627) (lf 132507057823949)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 999919527894007962) (lf 9445818463007429755056)) (node (node (lf 88253503491431971867082756) (lf 16912539772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 7181459523) (lf 3219847))) (node (node (node (lf 1417361) (lf 3473719) (lf 1417361) (lf 1417361)) (node (lf 3288703019) (lf 15705047146) (lf 3288703019) (lf 3288703019)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 810733705035423876) (lf 3457383) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363464596172608782372) (lf 186923151294484) (lf 62129856897103)) (node (node (lf 14832378013) (lf 1089608) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 16980353181) (lf 2039929)) (node (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125358017388676) (lf 55531981545509) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 125354526933016) (lf 31338833158153) (lf 31338833158153)) (lf 44535120453701) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 101715631349911) (lf 3539313) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674166186006) (lf 9076798002144061472918) (lf 1657386792662171728)) (node (node (lf 12953329817) (lf 1187975) (lf 12953329817) (lf 12953329817)) (lf 106115557105825) (lf 14967054545) (lf 208915598770268))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 136350717116456) (lf 97318121808009) (lf 97318121808009)) (lf 113813212455107) (lf 9076870068535266394310)) (node (node (lf 3422773267) (lf 3359063) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 132505178595533) (lf 110016382146554406048989228)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 122610379350219) (lf 132507057856721)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 5570650179) (lf 1153043565163249824) (lf 141304224751809))) (node (node (node (lf 684626317392527492) (lf 3211569) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361732267) (lf 14631256154) (lf 129204361732267) (lf 129204361732267)) (lf 5167996997) (lf 1117024664621465828)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 14430134419) (lf 139104127590605)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 6241869853) (lf 203416228479026)) (node (node (lf 125905424130211) (lf 11275477032) (lf 125905424130211) (lf 125905424130211)) (lf 55530505150531) (lf 15772459235) (lf 3350935))) (node (node (node (lf 1679493) (lf 3195197) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 14362001480) (lf 3288703013) (lf 3288703013)) (lf 14832738501) (lf 131407546245347)) (node (node (lf 5838675991) (lf 3391851) (lf 5838675991) (lf 5838675991)) (lf 11363464596172608667668) (lf 52232641372183) (lf 7449927759)) (node (node (lf 8117414157133615939732) (lf 14630821978) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 6376087639) (lf 25233924152)) (node (node (lf 6912532515) (lf 15436226662) (lf 6912532515) (lf 6912532515)) (lf 47834058006599) (lf 1603336999258325028) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 136349643374616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12101424440460528091144) (lf 1612345298024710182)) (node (node (lf 401425) (lf 3244363) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 119307280490633) (lf 3473779) (lf 119307280490633) (lf 119307280490633)) (lf 8120639541) (lf 136903762043033) (lf 1657386792661942320)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 1153027620096901296) (lf 14966988961) (lf 141304224653533))) (node (node (node (lf 188423) (lf 3309863) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 12080185396) (lf 128104984289417) (lf 128104984289417)) (lf 129206375243971) (lf 9076870068535266164902)) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 1728595) (lf 132507057873101)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 122610245066955) (lf 141303419314385)) (node (node (lf 24741763391523) (lf 15436144742) (lf 24741763391523) (lf 24741763391523)) (lf 13624713411) (lf 1859683) (lf 17249018097))) (node (node (node (lf 630801) (lf 3391797) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 16107651184) (lf 102816082649251) (lf 102816082649251)) (lf 6241787981) (lf 1117024664621465768)) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 6241804357) (lf 8855504637150434525356)) (node (node (lf 6241361941) (lf 11275378728) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 8389369885) (lf 1859795)) (node (node (lf 99517413531813) (lf 1523857) (lf 99517413531813) (lf 99517413531813)) (lf 6778593349) (lf 15504007363) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3547567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 15704342600) (lf 7315234853) (lf 7315234853)) (lf 1695823) (lf 130307900334251)) (node (node (lf 118208171548823) (lf 3244397) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 1540282755446259734) (lf 132507192090799)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 14967070935) (lf 136905775456441)) (node (node (lf 127005338443943) (lf 16107315312) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 128108474425541) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335525) (lf 12886278184) (lf 101716168335525) (lf 101716168335525)) (lf 1477224663142137864) (lf 135805726957799)) (node (node (lf 1450129) (lf 3244369) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 16040845519) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 52233044189259) (lf 132507192107217)) (node (node (lf 3422871587) (lf 1523847) (lf 3422871587) (lf 3422871587)) (lf 9445602263833815416992) (lf 14832836769) (lf 140754468831420))) (node (node (node (lf 1237127) (lf 3457321) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320592) (lf 679955) (lf 130307900350637)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 999920078253867210) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 16107233392) (lf 29140078370853) (lf 29140078370853)) (lf 15235342531) (lf 6778806307) (lf 1157563659344281792))) (node (node (node (lf 630813) (lf 3522869) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 14362869846) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 186923151409220) (lf 1957999)) (node (node (lf 12684861595) (lf 1523845) (lf 12684861595) (lf 12684861595)) (lf 11658900734476825231388) (lf 14832853149) (lf 16712130791)) (node (node (lf 6641602578041397330052) (lf 1187912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 112163408068740) (lf 8634112179769926238370) (lf 3211529))) (node (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 7449747535) (lf 129207851638955)) (node (node (lf 963857191877664902) (lf 3285391) (lf 963857191877664902) (lf 963857191877664902)) (lf 828761849185206420) (lf 119311441649815) (lf 131407411994799)) (node (node (lf 158331889221648) (lf 16107217008) (lf 158331889221648) (lf 158331889221648)) (lf 139100905971869) (lf 14967038111) (lf 136904835801273)) (node (node (lf 1035923583082487942) (lf 16912621692) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 118211393151171) (lf 128108474179749) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c4b84c2996ca2482613c28900ed306e198878498130cc43c147d793021f5c6048c1a98432d942734c1b8622306c613875f12ea1d844b4805912a21464074894b128600a401280210972138c45489610faa063c46d812517f630840284c2780b2254428c83110f09306e188805918362542611c7db115e13c23ebc98118121f5a60cc7db11c2185a3ebcc1912b2308c3eb8968984b14643c247d7804e009416282eb10ba1f5c4558bb2984701644a885170ec21e1402c8951066e2582604cc09130130863258970916724944594c19983201644a88331004e008c4b08c09183630845ef875f12ea2ecc45288a90fa21f5441d88db17f625c4325895503da085a610c0590a32254260fcaef09e1307649f88ae983714643c44c1992d21d8402c89510662145c6048784982f2cac46a4c158c82191c609c97517f625c2608c75103b619243024be5895a11d2437c92f10dd2f762e08bdb87e6184a5cbc5cf0eb9016602c8b9713020c8c5bac027004a0b145ba4b8583b619242e786b30c09250623e8be484230c9c5db405992b20164108483f864e2e12108c023004a2e5c4c0831d12c22f6c085817d0eda249c3ea883f004e008c186895d06c20e6c1cc829f064e084240acabd0eb9105e167836105f501660118025172e260418e876d12521f5c40a810b124e1f54446896100b22524014894102fe1ef4410897d0f861fbc5ee87a900f6121c23e841697bb25244a08bdc981f0c9c15c83948ff323343e7c07b0f9e1fe25cbc0ef172d3036470893f110d2ffe3ac868297af04fc2a34bd589962f525cbc969172e302428983110ec21e125cbc9690a2603a45cb8969181225943b08bd70052009401188a3114a1f6c3e888bb101e2224085841b083e05f41f484a30a1e14342da856b0aee12dc2a48bfe98170ed42044c098f762582603c2c505d52f5e014802517ad301609f835298071b1c03b484386ee1e823ecc7d91085300637787a8907b249441e4bff8a4e25b25fecb6f164d2e5e0778b9697f700a40138b4a97f31b1c3a34bf78d962f325facac310b12fce56188a697e31b945f7c5b90c252fb61f98beb8b72185a5f4c5b90dca18525f3cbcf1075105e20b896497c71b943d44bdd8dd201ea5dec6410f012e5e4b48b97004a008c4b08307061a2ef45f18bdc97cb11fc3d44be392c2009c01280230ec2042c40987d5107e085c4aa833517a52f86436835c97bf0cac3c24bbd804a008c5de4bdd9302042c5edc8150fae24a43b64bd9926a215a5ebc4e3166e12dc4b68bd58aee142a5e9c5130f092f464448bcf926a235a5e6c6cd00ed2ef608588150fae24a43dd8bbc9797042c5e4c929178f233c40a4bc58dd6186a5e1c7d312452066496881897830b3c1a64bbf925e206a5dec77113012eee220854497731ba43d44bb785720e72108c21112a92ed61b6834c976700a40128bae9763249c5808614975f12e42714bad90b6085c5d5c7d5107d2ea63a78855127e24425d3c581087e151a5d2c6d100ed2e8e3228ba1866a1e0a5cfc56b0f512e763c98b9b92422e6649a8932972f01644a4800102fe20843e1881902552e563b085130f761e0259bc029004a2cda5c9c8610fb620e410b4b9186561e0a5c7c74d09c52e363e888e297172cd410b4b47968e20fa5c4c5830a212e1e5a28860970b0ae41cf4b8396620b9a5c0c4410a8d217e3ec885e96ff0cd415c824096fb144c5964b7b914a1f445bcc9210ed92dde1bc807696eb1dbc490893510ae0baa5b9c7d711552dc63d7878496df138c5b6c8db121622a25b5c8ab16d3233c42e4b6791122d9649a88a496c70cbc3c34b6195ea216a5afc5c116bb1bac3094b5b8d4225c25acc9210fa222942714b578c262d56595891e96a72c1c3b74b518e2e2d3e4918925120d2d361f88612969716e42f74b49911a2d1e4858926968b1f6c5994835923a20d25a1c4f109121ea25a0c027004a0baa59acb35107d2cfe31e8780911f1f5c4474b3d8d761e7a59dc32b0f721e0a441c91d11052ce62e0874e8adb13042b683f709e12cde25d84e2966b1f54493876e9667247c3b74b318ede2c165828856965f0ddc1cf4b2d8f6e1e02595c93f11c12ca62378076964f0f5c2f74b258b7217b2591c4bb0e9d2c362328b0c9643182430284710d9201da58fc6090c0a11c41ef4b1d84ba1a2a58dc5bb0d1e199a58cc1f50c8a18d258bc6f30d152c563af875c962716ec34b866491db24fc4764b1188ce0a0403b4b0f88ce1512586c4670f392c2e3ad83450a812c26126834e960f235c582c93512412c0e0788afe9603242c4734aff83de2b26564800a95fb03142704afb836a182a57cc13f0a812bde49385eb15eb1f5446d4af389e61384577caef115d2bc62ea875c95df1f6c4514aed8c16180c32581de95a7002c0e28ad295d7134c268801e95d3158403b4ae786e22b3a572c2d505ae007a571c6830d160a34233807695c31fc456fc0630fcb1f1c3f24add8dc2185256dc7c3019a2b663e0800a95af176c220868895ab002c569c0630f8224b43f14ad1927e2182567c6c30d8201da566c2cf06c20d32565c43b07892b2603d87c5125e1fc2563c7f100f52b163c78ac38fa624da560c911127e247a55fc3b9076e1a0255ec4cd099e007a55dc1f50c692ae655b8ab90636076c50f4ab986220bec55bc3171469) (q (ReplayFast.packedGroup 6 0x332e06280d305fa274a656c8a3193b03bc3ed88af09e51f5667a82e88fa70f5c26f477d99da32743e389f30b76028404e85191396277c06984b907ae2c9c4e988d511b2236c3ed87d30faa22bc4888937115232b426f854919ae15ac2d8877d0f5a0bf466589fe99af03bc2794c5998b21de43e389f30b761784034806713be12e41eb8b2711aa236c3ed87d511c222a466b84df0dae15243ce4c5993e61de43e385bb014202744ff86970bda235446c87db0fa6238449b8c5913ee1b8c3d4878f0ad633e62a485b098b331644ef4cf78972137a67acc1d10a933ce269814099db1f1c4f989df0b7633ca64ec7c713e616ec0628c9d139633b428b89e313be33ce25c83d717f933b64fd89f30f8e16ec4ef8cd3987e2c9a64ec0c50f8e32746768cd313f533c6197878299df12e42704cd393e616ec3e38cd298b301a403385e10db627cc2dd80a1013e31643a186410dbe2f6c4f74ced93e616ec675cc3f0bd91f8e031842911261f8a674c771160e17b2560c74f15821dba66bc64119ad339e3b489fa99cb2db42734ce38aba1e82669c51319a6278a670c9f719bf1b8c3d44cdd863a1db264ec9f30d2e1a3c4ff89f70f623272659c4450a8d327664e868d13e61a5c3cf89fe993b27cc64e869713fe32c465989fb06aa03143e38cdc993b32cc4fd8355018a1f1c64e8cdd93a60c8c66dcb3105dd32761aa89f30b7617b446c87d3126e32c464e4cd599260f5c5b74cb3999e27cc66a8cdb0d1a1a3c6594cdb818a1f1c4f985bb19a53366384874499af27bc5aec3f316b9335606287c713e616ec4ff869719a7277c25c83d716de17c23e3c7c713b533465f98794999f144c4f14cc1958632da3e3c7c713f6330419a832b139e070c4e94cc18f8e27ec3dd809f013a0e7261ac0ef13952b0e56188d88f8f30d43e34cbf86221db265ec3d50bd532e63468ca78f621e7264eccb913e51f1e64e87c7139e070c4e98913114a06d44f98ca7194a32f2653c9f3036a235c3e389cf0386274c65f8c9d0b76244c25c8cad194e27fc2748cc10a35329e2dd8ca699970d5465b4cc1823232c41804c9d93c6145446b89f30b76332c46b8cbf0f8e273c0e181c10376278c64e89d3114a272c4f985e113be0f5c6608549199e0ddc1a04ccf80d2019c3d087a306821ecc36b4ccd83da185a64ec8d713e616ec64e8ccb93fe329e34b8ca6993b327428a89ca998f12f425f8ad4993b1f1c4e788d7114a27cc0e189d3037607040da85bb0d32332c6638c9d13ed332e4c7894f018a32d417f83a119930b44169801e8d3316ec34c83d90bd5331e050809d0f62277c1eb84e709c6152425d85b10aee279a662c20d0215330e032894f05f60c0c16980e0998316ec2f584e709be1a646604cbf91ae27cc2dd8ca5197d330625e8cb490c3218449f880c997f17ac34686970d1e27fc659ccb313ed32f62dd84b9195a138c65dc0c505fd32e64ff8cb78d2e1e4265ac98b1296024406480d115a932ce050809f010201fc3d587470e8619043844cb186da275a656c2c30e9d32a61aa82fa98ff0cd44ed47c78f8e27bc63f89f313b6235c65589f7195216ec2f580a1013e1a3434b87470f6627fa655c5bb0d1e17aa654c5bb0c8617ac34789f698ff31fc4f9441189ea104408347c5925e1f12570cae100f531fe2f488d719511f1e4f985bb0f8e27dc34788d7194d1f1e0da89f30b7631fc655877d13f61da448f87db11c232b44e981bd038a1bac48988ef1316252c048861313be0fb41f8807b0fe21f1c3e28847112a002c164874f048e1324657c66d0cce114c2144cad93e632ac19389da995716ec04f809b0472090c0f4877913f61da448f87db11c2327a63fc60f0142027c040807f19561a3463f4baf81a62eba655c8d713e632a62dd8ca78bd632961eb89de994723843ed891f0ed1328637589f2993f1bac30a4c9d93be326e3478c9299330d2c4eb4c858fc6018a562cc850f25248e5628922992f12e464ac0d309c1324e1eb85ea99230f5c61f85ea991f0c8c3b64ad996de17aa3e1c7c315b132361aa839a99170fcc2784c89958a229a643c92916e61382642c9370fa6248c3b64c838f1e320661a893298ff1c243a14c7d87ae31ee2f58c79958a236263bc3d70bd62db426f4ba789962e9a480c07b0de21fdc465890098eb10242884c698eba0f0463485310f39224e496889287cb0edc23183e497f312cc5fc40bd817a03ea5bbc37b16ed31ce23684690c0531c6265856898df1bec0fc863098d731ac636c5650d9e1e72635cba50f3a1e7c2b38b7698d32c342214c31880a30c2633c47300ee159c36d4c6588de0f7a631c763003a100c31786350df607ea630c5131501317e2898a6e98bb1bec3a24c5b813a02844f185130b653166033806901421b6c3a34c53989e1b3c3688c5298af17343044c55989e1b343658c5395d201dc628c37b0f41313e3ce879f06f22ba2626c31f1897011c0854c4982e60e6a574c56315d1311e1ff83c4988b1264246874498870ddc17e4c418ad61f5e36f87a88fa31f444b48c3b0fad1f4602c89510a2a03a45ea896d166e22943e88921060e1db43eb4bcd82ce11cc5e64c3f960e1da261ec2950e7930ee61b8bb29873138c61bc8a5186b1f44490876898672f0c3b4488d92162232618c6f90c5d30be5bd8bb2985b16640924c2b92f2) (ReplayFast.packedGroup 6 0x181a6abc67f06a5355637286e313de17544f94d5383b608e2572c07d00ca235e05f814090af034c273460795ca02b42c3854913fe167428a89df1396235c4f7876313961d9c265809f013a01f44a7898f00d20c743b487f1124227cc49a85d51266215c3c7879312461a341aa89eb1a8e33241ef89d3058a034c17589db036a0e7c303863f067d351e3b1801b080603ec28848d7815a132c2c3807d00ca15243b487f1124227cc49a88d71a9a27ac2e78d5313a6351c3aa82cf05a633240a08b809a8f183c385807f01021c1c6a34d53863a1da4490893510ae027c04e82c501a60ba440ac355102935362dc86a11925352e350878e95cb35144ff80ad0b0e15246a58d4d13de1da426587630a0e100c490893512662b926a8c3d709cd2b9669189f3129e263c3c9835513ae2b941a58d4304ba03d400f4cc9929e263c664875c9a9b352c6a289ff015a132c2c385491a9a141c1f4809f013a1b943b48921124e24d4485893311ce1e4c30c835503da275c4e78d4313b6353e19983949a6324d46984d4d8c1e35144ff870b00fe02043a887550e0e351c3b44d4b9a8a27fc38580ad0996161c04e809b00fe020428587510eaa1d8c3838d471a931dac66ec311063a33726a3c0ad0a92248449a89331a461e3c3c989f30d1a0d544eb86810a6a0d326a2c55d0159350e03e898f01f602f405d834c815b161c050809d00ca01a405685690b6635063da89da99971d8c6654d1b9a360baa69fc3f31a7b13c43098d3b960222d25dec75f1779328665089ee9a731a846414d3783ea18c25cec355173934d61678b969a6718f43184d3192661e3a697c5f90eb9347667687709997100c2834cb1814202742d949099216242263ac56f19bd316e3d6878098531da461484de85eb1b14050809f0f56191c3a340ad93ce161c03280690a92167405689e318b614544fd856913be272c25d831d1a5e27ac17a8c7496d317340ed863f0c1122ae4558b6905d10bd618e84bb00fe020465887050e0e1aec2e787630eda342449089d3126a0bd445283c709bd32c618e86c50f3e342465889d298eb272c25d89fb0a920c743b78921126a229427084df078e34244e98c750ea21d543b18d1d0f36332a68ec0a1013e1d0c3018d039a16182a665c0c51396027c04e8ccb06020e6c68e4c758b0e253c4c780811a621d5c3ac85cd0ba2174c63a801f0176340a698c09f013a0bd43cd88158736276a17ac94f131e1e7c30582f503aa2052697c3d716f6137a67ac68f1a5102b605689fb00d201942b485191396279c260859d0a9215bc67a89d313b62cbe04f809d06562cba696cad1114502b64f3856f015934a62dd85ec96af0c3430c47f38fe601ea457c3f309e9206e5ab87688fe3320469140ad93ce13044c580910a9234a43b68921123e24d449f88a5117a22bc29387a909e213cc24480ad00f61fc4497881b19de05260a4812a9a5718ec3014d298b3a0c4404f809d073a276a693c649139d349637587a89a471a443c74d21803604fc6594d1f8d1e17b255cc311072a2ae268ec1db0681346e0e189ce9a33130466b4c698ec631a2491c76b0d42248a68bcb2b1261345649e885f05cd344e38386809a23248c3b54d0f8dc217043094d0b83b6195a683c1c3164934063eb874299cb145c60d4c7f8fae1a02634cbe313dd2d1659588a295e706d455ec0d305d51f6e0f686148b0f3404579856b0a92161c2c5857713ce12ec5a289fb0ec21e143c08abd13de342c4e98c690fb631fc4e747db93de27ac2dc81c313be2c9c46a87db12220b143a74b8d83da1d3c30a8b8d122531a63238be313ed2196492886491cb24944724abd8ec21e043c28081131e253c32086450c7a277c4fb89cf13d63394346868f13e6175468382c30eba31a455e868904ba275a683c4bb0f0a1e044ef8645139e18f44f58ce50d1a1e7c1aa83111a0e343468589d29a1b070c1738b61164d341e3468785062217943cf83551a16274c17388550fb6341a685cbdf13b5339667289da9a0b2dcc26f4ce587ae0cac19b89d31396070c0698ce50be52d1668289d313b60c5c1628b448cc7198c3d44b4595e615dc4f3858b1a02152404f809d168a1e6c1cd4d0981a6321e643876e968b12ec2b58b451a0f22ec48885250e9e1ea421085b70cc61b7c34089f29a0b162c680809f013a276c1bb839a9a072ed44eb4d0195e601a403285770ad12bce2c38af299ff019c4a781a903bd21a645b88cf10d133ee458893512252bbe25c83f307ae13c457784de99bb04944e54af393c633ec4fd8af30ad6152467f89cb19ba12e464e891e99ff027404d8125023e0c440628cfd8eda30a46774cfb8b16026c579809d19f604944e5878513c612e42b58549010201f43aa858519ae157445789ff0fb6228c4988cef19960d543c94cfb93c615ac2a48cfb19fa272a60fcc1f19dd33ee65f89d3097233d60698cad19dd32fe19589da95e703a44f184b90ad6152404e809b19f6274c57989fb09e633d445780c501a61f6c4e5891f197d2bce2a4856b19f6274c07489e3097233fc4e580d315e533fe04e809b00fa263c08080b3024e33f619b89da99f7027404d807d131e33ec67e89fb01fe0cc40934cfd81d2278c25c809d013601f44c784f3115e1f6c48f80ff197f32fc0934cfb81d2278c0628cf589722bca676cc1d123d))) (q (q (ReplayFast.packedGroup 6 0x2c762ee8b1c9c1f16ec5914d6b8b7235aa631c01718c52c0e01b8b0295ff00e457f4bcd813a2f32659c4d3196538361918d089a8f005c6a34d2189a6348262ac7b318a91f0601387c09b1316e46c44deb8b9e37aa705c6e117b92f162e08bc49743192c5d04bb5859e2ed2637c5d918dd2dd618b8b7481e700dc07942a5812e0a9258bc5d5162d05fe04a817e8547025c15141c7804e071a0e4c027039107c601c81f087f300ec1fc43fd80760ff21fdc03b07f50f6e01483da895302642544b198bb22c62025c02300950126011804889570264255404d8046013206bc02501ad36f63d78dbc9c130cac20b4da9864e36a2597c7af165d302e0218c0a98cb00c463240bd807e02f2203c043080d102e021840a881b010c2064409808610221f1c03107c5014601e8050896b028425a40e3805a038a070c02d01c1039601680e4857b027c15e42bb813e0aea160c09f0581064604e8190809f00f402740fb807e03ea07fc03f01fd03f601f80fc83ff01040ff41fb808207ea080c03f02010f7e01883de81cf00b407342bf813e0afa0f3c02f03cd07f602081fc8403010410043e180620f821f3c03107cd079601781e483c300bc0f041e3805e078a0efc02f03bd36ee0168dba9adf118c6b743e580620f92703c64b0f0d1f062dc85c30b8a002c0e487c1125a20b2702c075070d380e1b38ce29c03101431c4b398b6216ac0c7851a922724d44898b389bff1ad43cf4dfd83120e7a6fdc49f09221d126fcc73f09261d1a6fbc43f0baa1bf43404df581b205ba485c187073523ce48588f2926724cc3b64df38ad616b26f8c6730c0930c63b18c3090b3249442c4def8ec61d72477c93511dd2e8e3af8ba29bdb093414e4deb8d7a1a042318602926724cc4904de982ee0d326f3c4b30b612f363cf8bcd0f41379635b86b900ed378e567879e9bc309541a54ddf82ae1e4a3f7c7ef00f5377614082609bb711bc3054dd988c6182a6ebc27705cd37561ac8792819f033c1ac82e89ba7055c17447eb80c6232c3f54dd18ade13042784dcf8e9217aa6e6cc33120d372e3ad834c9b931a443c84dc78b4e1d1a6e2c73f08da1d12434c2c501de0c54187886909ed222e492888b0839370e3b085170f09365e6cb870e9b8306341cd47c58f8a002a3f2c2a300c61f944274bff97fe0d2a43dc91d10f536fe12d834a9b7b0d9c3cf4db98dbe1e9c6dc4dbb816a05740724db989ee0fa43194db7835a06ac1a54db58eb2173c2e98db384c20d2a499c93512661e426d8c599072936be0f785c50c2936b612e834a8a131d4c2844dab8ec21e1a6d4c1db082d369e265875c9b4b061c09e817a9b37366c3094da38c9a1e0a6d0c64b0f05367e1aa87909b3b1a843c84d9b8e9213d26ccc7111b2f1e446cacb9912092b8e1a9834b02be2b8a601c68d0e311b563648c028da71b4c03a86d490ff24b443f4d9380e601c436b4d918a7e0a340af8b0d00ed363e1f9876919da13da6c6c5650ace01da6c5c07300ea0e026c4c76b16aa185a6c3c2ff05f605a40704b1f963e3616018860898ef16e463b4d838c9a33c26c0c9130e9d35fe1eb8a7097a32f4420d4d7d89761f4a6bdc6470c1935e6265854096470f5c59185eb15ea245a6bbc1c31ae6341a1e0c5410a860f042224d758b7216ec55147ef925a1fba6b9cb6105cd35be1db84449ad7184c60b85ea99f71d3c67d84f098b327ac30385490972316247ec92d11f932964f58607097220544fd854918b332946144aeb89be2db42f748e79a7613c240acd451029229e34b878e914b07b430c481593fe181c40a89ef0b0e028404e85490972358c2d985191396277c1f988a713ee239c37286130b86171445289351162236a452c8a51266137c270878f07a61aa465a48e789722386473890b116a236e07784f4914f27bc25c83f3114e27ac050809f00fe020432387470e8a1acc38448a78142027c2dc83d709be228c45288a9127e24d448588e11112236c309841b1a9a1b7c02389f7139e19343a2481593be181c2c38c59015a15744ff84b91ad617543af84e900fe019c4c780810a9235bc37989f71aca27ac6b180a1013e02742d9851913961e0c57588a7124a24dc40a4aeb929e263c27084df01a60f1c57589d29acb1a846b24d71924a229a6b7c5d50ebe18bc203801d09a21104345854704be35b61a4875c9ad7181c2a4863d0c8227ac4fb89df1a8a27fc6b4c6a1097235961eb8d319912137a65fc70f1a62241262cc6070a9227cc62c863d0c8227ac4fb89df0b761a3c25c8c7698b331643af8d630f01316662c86070b9a359262cc60718b216746a28cbf1ad1236649288d89ad301a40338d450db21d7c03f80810e0a18bc30384e9131e020420383b50c0635963be89ea997f1d7c3c189ff0c0e15246ae8519139612e43c78937124a229c27080d3197e274a575c60905e60754575875c98b318f462c89ea9023249440846079aca181c66789fa9acf1ee45ef4d658b0e181c4fd80a1013a16cc6b1c7bb13b535863508bf11a2e1e3a6afc9251115181e4f18d4513fe15243038d5f0ed6027c04e8921126a24cc40ac8150f25357e30385870142027418e89cb0a2a16ca6aec0a1013e1a343a187470de618ec4f9869713d5356e2e086eb0fb5181e3038d5993ee1ef44ed486b90ee21aa659c01b017632ca303c0ad0aba) (ReplayFast.packedGroup 6 0x299a794c2a10d521c42793cc1d110d36ae28b8daa9e4b12e427843fb808e3c921d6c3ad07f53c9674b841d07920ff2789cf130a7d3c8e35986029e43182c78fc96f0d113c7631d85cd0d8a181275ec68d1d793c6e55685bb153d3c6625386930e1d3c5e2ee875c9e2b011c20d4f1382ee1512783c0471e0d3c4620a8a709e1f1aec3d14f0d87d21072785c1b905d53c2635d860a9e0f2504244841c9e0b274c0098017002a245a4c4c42b1132018c4c4800a9e07011c0844f01802a234a77fc01512393bf656187909df7029426284f29df31bac5534ef7804a008c02c81069deb06e456a4ef3897e03342704ef196021ff2777c57309e53bb62dc8d0c968715cc5a14eeb891213c2774c57318010f363f783cd158d3b9e3af86389dcb16ec5204ee394861b9451f4ee194821b8c5214edf81a2042a75dc5491d753b763d0879f0da22ba276dc3d708353b662dc8b26879b32141e687c49daf22545634ed58b7e16f43e24ed3897a12fc3e24ed18b9e1812767c1ab04bd3b367548acf189d3b2e3ff88d50bd93b261eb84e29d8f024c04b821a9d8b0f5c26f8749164d0ea61d488bc9d871db44908b65190e3b062738e7507b2321275fc4bf019a321a1e6c4bd079a137a75ec3c70c153aee1aa87a09d730f5c2f94eb78dca299275ac9730d761b144bd86e312fd3ace54e86e315353ac653386e314d13abe2dd8a849d5b034c6a84eab989a2462754c56318a13a9e4b58dc312a536462658d909b870cdc6e14ea5897a171c4144ea38bba094c3414ea1897213ca74fc4b910513a7600b801300813a6e02382189d33199c229866c9cc7182430181a51cc53a4e2e686b31d253a5e023841e9d2b1734749c63b0c0939be0e185b91cde341a670c6bb0d8a33844f94e919536337c54e4e8f99be2ac2746c1c30be53a2e55986e5155136463d0879d1b221502744c4971add3a1e1eb8a369d0b170c741c5c515913a062a58e389cff1bcc3174e7d85d639ee3a484db0bdd39e60dc81bf198d39de5b082ea9ceb12f425f87c29ce7298c31e8a64899313243e44e71890a2b82737c5ef158e117456f4e6d93da26d45704e6b8b8e39a626388bc9ccf07ac5644e658c12180c731c28b03bd39864498c849847308c48f4e5f950e2f8c5414e5d83f6396e00e81a5163d39665598be31551395e2e08d3e9cab191c3024e53866e1e22728c49d080d393e2e6863d0ebe18ba726ce330ed9392e2e686029c930c843b64e478c821e0a722c8030fcd279e4f38017002600544674e43866e1e1271bce37025539063ce87a106f62b3a71fcb0d078a11c4237879c9c7b00ec24083fb0016221271dc3d714dd38e61ec84de9c6f2efc5634e35943e0c8451a4e3386360c5c50d424f849e1a1a718ce1b077e1432717c25d15c538b65cd8cb69c5703bc27b4e29863a0c6c5004e27864a011c10d4e2585320a6c0d94e2383f218e2710c25d1bca1a0a70fcde50d013876345898704bd386e021803f0a19327e2e08c9e9c33022c24d80fb0a19385e37086649c2b05dc0a04e139aea384634b85ea9b0b246c47f8d818b7617aa4ddc9bb15561a5c54e4d47805e3612635c5dd18c70b443ae4b198e461cb434049c782f204024e1c5d70c5d26fe17e830305a20782028c09b00a126ee34886a1153526de0778a0c93670af414389af84f61a0a4d5c6590c61269e5fa8790934701cc0a0499f805e00b4181499b8086010431c49978d02261c36e49938c1625be0d3896e931f0bfc17e828903c1263622083c4930f1a04140868a92df09f40ef494f83822c924a3c5d718c5250e3da8c6a927f13346a3401f92fe007a497c96b125d24b64b1892c924b261c492491d9306247248dc97b123524664b38918922f256c48b491592a62452488c977122123fe4b988fe91a7255c46948d192be2342467c96f119d24d63af8b18811f253c04748cb929e232a464c94d119100f6015803c806725140194875804221d2028c02b00a1013e015804e8097024c025404981260122026c0930099012e01a804a809300d4024404d806a0132047c947011d005e00b808e802b005404740138026023a00fc9bf003d24be4d5801e925b268c00f4925938e007a48ec9c3003d246e4dd801e9233269c00f49179336007a48ac993003d24464db801e91ff26cc00f48d3932e007a468c99f003d233e4d7801e9197263c00f48c9931a007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e90eb250c00f4087810e007a01fc03f003d018e43a8062801721d4005407b919601ea461c8cb11911fa647f87e88f9b23fc3e647cb91fe1f2a3e4c91d0f9120c648e8830901324744044803923a200a3f0c91d0fc1230649788c2912b24bc44a4847925e211a417c92f105d211649688449053249441448bd926a36021d9c935076502c649a80b0917724d445e47ff927e1ffa3fbc93f0fed21de49f88ba834721dc0d147f590ee1fd240bc877102d1fb646787ec916f233c4604879919e22da3a7c91b0e9d20ae48c874e905324543a747ff92221d3a3fec9170e9d172e46985ca8ff723442e543b390f20eca0d1c82b03451fde41481a281631fec05847f58ffe02c23f6c7fd016101ee3fb807a8fd31fd403d40638fda018a3f3c7e700c51f363f4806280171f3400547cb8f96002a3e4c7c90015)) (q (ReplayFast.packedGroup 6 0x44007800d07ae139c45488ad15ea217c17581c312ae1934322801f1a9a2442806d0190622401c3aa8011001e00343c28313125a255c3dc864b0c8a403400f50199ed20044007800d0a2e0c5448a500f9ed21d543ad8011001e003419c84e70a92153446785770a82144c7dc850aa0131d2427150079ed20044007800d172a24b27b4c75505860044007800d12d63da425c9015122e403c48a80d3203625cc804897f0f6e40643c1896707ae138c456892d10be0cd480382eaa033034c008800f001a1904326891112ce234c0e1901905d5406e007800d0022405448b900f122a034c4b584b91ed21d64018802f0c1218f432589671222234c02383f301de236c7c6cf8d020d40661f9804701a612e442d885510ba223460e8b73178e107464584e1189a128c2b5854902fa405e2d887790b59269e4d382e8a01300340078011201224943509015122e403c48a80d31ed20b0c80b892d12ee1eec5d188d30386259c17583d710b62bd47465017801a0044007900909d62492807d00f0a320034016802b024e048c0c28100a02b0b3c4af501390f2236a7b4c00d001e0044804892512d61d54161806d00d60c44809895b059e267c1c187bb17be146448a8967063212e44ab8da11746360c4b989111ed2007a809c311005a00ac18a89530a32049c808c18f12c540364b984eb12213da62dc8f691a99402e1eb8e8c8fab12e406987d519ad40263d690090f423fa44b150098022003c0068919201615244b5800d0022003c2ae88cf201a25cc2b7900912a6403e19b8962a01b12e43ac80310022003c037800d005e3cc4304863d0c8e1aec4b38911003e25ec1f985c10dc215bc69e500b92d612e40068011001e157446785490f5a1d54161875900de00bc3c187850a3224544b3900b12e63cc431e879b0d7624444cf897b122e17047c28c96a01715bc804c4b907ae32b426f50078386234a802c3d703862baa801c4070c714006275801e9fff399c30b4ffd8d42007a7fdcb6b09bd3bb6008800f001a1904326891111a63bb44b34ff987b23fde1e88ad49feb1a34350860b12e53fce3ff89309fe33fa43d04fef859e29227f6c5c11a793fae37e8e1c9fd3003c006837706ce0b62694c1c51a513f9e35f86bd00ed3f960f685c3061e03c43e44fe380e601c436d4fe189ea3f7e69d8616981b303420e4fdd87e6011c46d8f2708390fde1fa83f715913f6e1be837f00ed2ca63cf879d06fa0dfc5944c278f3e1e74302816d184d3f561448fd49a5b0c3c69684e29fb324dc3c84fd78972034c45584e29fab057c1c34fd382c20d427e8c755069a0d4c13f83869f9f0d3413f83529f9b1c3c5a7876a9f9706741234fc983b618127e3cbcf12093f162dd8f6919e93f0e46c88590bda3f063a582e69f7b3da42f54ad3837a2b4a73fc5d51cfd3e3e1ab86ad0f2135862df82c7117913ae35085b90dca13ac3098d6b1ac2238c472802908b62f3c5cc8907164a1e447b0871102b209d43f5885310e60a8c683835a89d71b943d485b90d4200ec7c784871f7a241c46c88e5164a17ac5fd8be907463f0c44083f909d63f027e1c1950f8a12fc7e0c30910513efe01d8fc09f7b1b943d484871f1e00ec2dc86a11ec21c3c3f7889b1f7a17ac57a89390f1e115c2544fbd890e11542544f8f8dca1ea43728fbf0ad60fcc37286a11f861c3c7de84a317f625a457a892712721da43c789810a9225842898f8e9f8700ec2dc86a1120e241446c8b99164a17ac5fd878f0f2209d41ea81591f832b7c7da4fbf9ec2241c46c8d4c9f7b00ec37285b90d421c3c38884a7081e17ac57a89390f1e1e447da815904e22b7a7ddc2e916d6138220bc329082d3ee60ba80fa9f6f175c2ec891a9f6b121c5634fb389860fac27a4fb1818e0b241744add8b822b727d7c5fd0bfe11d270ec7591c393eb600a8017007d3eae0c781269f5315c46004fa78de618c27d2c49b18153e8e04c8093083e27727d0c5710f513e7e2b78a809f3b12cc2da4f9b856e0e6a7ccc4bb0a4d3e5e15b87429f2b063c1cc4d918aee3642582c0d3191e2c141744f93833607227c8c4b91a3a13ca7c7c7bb0b553e3640b88b89f171a843874f89926221dc2924f8789c63e165b9882a9f0716c47c0c48d09693dfe14683809efb3dec5634ec981a63b223fcc7f90ae93dee76a87fe967f1d7c59f4f79877612542034f778ace1e827bac5af0b6a124425a4cf5838633d27b9cb6b09c53dc63dd8f510d7620543ce4f6f8f52337c3728aa29edb226c2544f559c82159c7aa4f6b818a138a7b4caf50ff93d9e484870e9ecb00d401c89b10386085a7b1c0d318993d8604c80970e2d3d7e04e80a10c0e16c25d2c6cf17493d7676381c313d13d6e46c85ec9eb30f4c20a4f519ea2173c35d802f0062182a7abced5117932c6658809d0142161c2da4d918aba36427aace411bc60de46c64f53807600dc27a4f51967a0dec4a148c78fd22b1c463857509762b7c1e9854b09bd3d3e4a0848708393d36309874909e13d2e15087189e931aa43c84f4784ee1e427a2c219042e09bc1524f438d3e1e427a0c63d0c093cfe2e281eb0c29376e2e78ddb0b9e182c30287231e7b2afc1ef4f3b8976137a79cc5c70f913cb61f58f2c9e6f02940794f358b9a195a799c4a90e293cc61ef860a9e5f2fd41744f2d898613c2795ca651a4a) (ReplayFast.packedGroup 6 0xa727c1c18f1f053b0e3da87a0933f0044007800d17a624747618311062e24b44ad899f06aa3fa44928ff5202332043c84ec39d8603ac4a9800d0022003c078892f01d200b401585152022047a761cec30022003c0068bd3123a1dac1618011001e00344908bd916ca24ac25f88d1059e245c06687f509c60bac174814b04ea0d54779894d0022003c010800d0a92116c64287a1103224942a6812c9d87258c008800f001a1ed449290151a8e248448f8929173230747fa878f0f2215241aa8ec30a9a233c810856b0aee25ac0788ea0a0431d6c25f875505860044007800d0a8204a43f680e901e203ac49789530a2a142a7fac011001e0034025801f0eb200c40178ff4a02b0034007801117a6247418b90149d870334064895b12a60ca44cf404b80961ef44b14eab929a00440078021001a1b7c37987a912223efc5f744db84b61a0a025c96300960c44008800f001a2f4c48e82c30eb225344a28031004200bc75589250eda248448f8b6517322f64812860b12e6136c4ab83270666245c48a8f8f01a6033c1759023037a155476144db92e60044007800d17a62474188876d123e24845ec8b65179e0b0c26d87ff204e40842ab85550b7e16f418882c3129a2514010878d0d5a17942f18c8505ce138c3e1895b01920ca44a950279732406c3c744db8022003c0068bd3123a1db44908bd917322d945e782c320521e3c3c986ad0d56409c2f484db05d64052813c749129a251401084e70bde055481350298e9225344a280210aaa155c26b85eb0bde1ab4813c1bb198d36164b98b99179e0044007800d12f61a5c2dd878f1b0a135c45e50258022003c0068bd3123a0c443b68927160224841618759129a25140188021005e40944b986090d66192431d897b11a6244464f85c10dd6184c0f588bd0f523b4c7da50258022003c0068bd3123a2494188868d12661db44908b990f1e05642aa891f17b22d945e782c3204640844695023862225344a28011001e008400683270666245c48a8f8f01a6321417581bd1cea1ffc2f384e2a0430b0c7f89015a02a256a7f8ce8d03863dce26e82ea9d573fc42a48011001e00340258311058625344a280211a8e24845e78b6517323aac4b98f73124a1e3c3c982790d56406c81085e909ce05541728c8512b639d419381bb11a540860068011001e1d2480ecb271231406e5b288bd0bc6137a7b9c04b1ee615241888011001e00346a3892117323aac4b98bcf0d1a1ad44bd85bb20353aae3ac80310022003c006802f0c161a34362878f1249351e008800f001a2f4c3b6891c80970044007800d17a6247480a8917062e003c006801112c640744938b0112422f3c3ac802b005e351c02586490572190c4b9823912ce24440f483d70b72327c30a85eb12361b7c3468683052e0802025c00f001a004480a8917203a24845ec8b9905861d64018802f11a6012c1aa82e7038625cc305868d0d8a1e44492404b801e00340089015122e258c80e8921124e2eac6a388d3009624a45e3839f02fa408448a80d31d5540864b1800f001a004480a8917203a24844938bab1a8e234c80f804b97b22e645b28bcf0022003c00682c30eb225344a28031004200bc14f87310c1625cc0e182e705d6086c1aa80d3019a035473d879f124a3e3c45e8d610b7a3b543e187df190a012c2aa8ec49a8f003c0068011202a245c4b1901d12422f6416187591a8e25cc7b488d303860b9c175835501a63e544a9501f831e0e7a7b4c02b005e3da280ec011001e00345e987691239406e6498918a033070c6744f698572090a5e9cbd312b600340078011125a3da43aa900f8a2640363dd8bdea00f39d441681c69d7718bc70cc6350df607ea5e9c011001e003470c89250f5a2f4a753c5bd0b7e1f0a73cc23f04860a4c15f4bd39ed21d545e985130f012f4e4b18f6909d20044007800d17a625cc32588d31d76191c00f863d122238644928759005e01bc79886bb12f61b842e089671d4e401c1e980d3058625344a280211fd207b43d086150a92238c4748b6517b22f1c27082e905d631340a88e78a00f3da42748ea701a60044007800d17a625cc323801f0c7a244470c89250eb200bc0378f310d7625ec37085c10c96234c7f481ed0f4218542a48c2111c53aee008800f001a0c7c753892c97a73da43aa8ebb06222f4a7b9cfe90f3d3bb61eb8b2705d61d247b94ebb92ce3da41eb800d001e004470c892505863bb432289110b72401c48a80d31d7617ac346879d0f3e15241aa88ab9156139a75dc2c311ba237c5b9885f05d23aec27350078eaa145c7fdc3390f093bb64b383d7001a003c0088e19124a0b0c46981c31dda237446f8b7310be0b9c1aa87a10a92157479d88ce9ddb070c1eb82c31d1a2c9c34687490f3a1e7c2a483551ff60b9a70cc011001e003448c901d1ed238644b983d72036403480384e90eaa0b0c008800f001a1e14776892d1d4e0cd406988d32032070c3c68e770be53bb670c897307ae403480382c30022003c0068eed003e1a84807864511a6070c6b9cd731d19403e008800f001a007c70c897307ae401c48886531a9a0ce446e891516e6034c8074e19a036401c31e901d12c63da43aa875b0022370c70c850b0a0e02f404584089c331d543ad8011001a38642bf8409017a143280ec7bb12c5406e2898f68a033)))) (q (q (q (ReplayFast.packedGroup 6 0x3c006808f11a602ac4b9806d0a46249256dc6ed0fdd148e18b894d128a00c4008800f00420034017876b1242249c5cc89090a4625dc62b85cd0c76182c4b3801f0d1a3d243c7879106b2415c3748ac70aaa2b7a291c3170ed6249c5808921173225340188011001e0084006802f03da327c48d85cf0c161a34359878f0f22007c1ac83570dca3f343d4861908ae3efa036c2c5062e0044007800d11a602ac036897306ce1d9c3b589210a461a3456d879e8a4723bc4b9836710e6148c56dc7b315b5148e477852311792b6e018802f0c1a3cd43054523896e25cc008800f001a1aec75a879712f619943d484210a4615ac81b487392e6012c59e879f12f63ad43338245069501b64b98367009601b40358031001e003401785b70c161aec1a5834d04c21ed46718089028502ae008800f001a02ac492836710e6226c436800d001e004449281c3062e0b143b58921124e2f3c5ec890917560bac173815506ba0184138827904363a34694891b0022003c00687b51bfe007c38c8941082612a2439c1c3062e0b144a280210ed624845ec82eb05ce21cc80c85bf0b7a2b6a439c155001a003c0088925129a0084346827906ba21cc3f586a312fe3fc63d9879e9f571aac7468e7b88b61e3a055c1c301560c5c3b5892117320b145ec878f05d62f3c73d901a81570c5c0e182c50ed624845ec82e7179e1e347f8408fa09602ac4af8fab205225cc18b876d124223bc5ec854904060b143b3804b129a00440078021001a15542a68557119e413448a851b160a034c2bb84cb06aa0d5c3c682eb0a7e150464287e7084204f441881c90336065c335905312360d2c23b808ea09b257c025806d006200b4015800f001a00bc199818f0a2a04744b58101138e12e4044813d117a0d4c2a185b704c219e43055029862e1db4493888d12422e645b28bcf12ce080c162894d128a00847c785550aae0f5c56f90590fbe012420f8941158d3eae4b38317058a0044007800d1f5624543b68921179e2d945cc8bd9019e40a44bf82b9209a25cc7c79059929a2514010855501a63bb41eb8c85037a39d4271504d862e012c036802b001e00bc324904d0d6608f4346893306aa0d2c14b8260a0530b1418b876d12422f64067892712122e644a6894500423d242aa8b0515be1e3481490569e930d5c7a45057929a2514010870f094a129c5704fab86663eaa82ac76d19db33b427a40aba0960044007800d20aa0ae43de80ab1231415618b80310022003c006802f003e248c4b9876b12422e64691878f12361a34755c5cf0c1502ae018802b0022003c006802f015625cc324904d18ae08f434686b3122207a43c7897b1a2e327a055c317058a2534008800f004200343b58921124e247c5e78b9917b2223458087930f1e3e3c1ac868d0d561a5c6428adf12363aac3a1873f0946190c48885b9117a02ac17585e9082a25344a283f1158d02ae2dc8845058a251401080ab05ca17bc1e587c303de09243fb504d806200bc324860ca097257c008800f001a24948258915001a003c008892506ce4132829c94d128a1fba826c00d001e004449287b5209941461ae904f8f9a21c2826c011001e003467187a1119e1524816504b8666257c1b387b51f2940c62dc8cfa9ee3003c00680112062245c824891501a61ebc825891b1ee225cc2dc89771746234c4b381c305d62d84776504b8b7617044b98b3f12ed412619b8faaa08f1aac822c5550f1d3eae016802b1f55410e016802b06220c5418b89531306410628c8faaa07f0e94214408f84b6023a81ec86b061d40ee3e6887106b540e62048510a06f14fc46750358c2618642e18b02a0671ffc48f4bb183da0c6c5d8876aa063012c016802f205f0ddc180502b86c20d2a811c6e10b822e3280ac29505793fa61918b049b0b15bc7504d47897613825e9c45508ae33da4cfc15902aa33ba025c011001e003449688d1059e245c008800f001a40546a3892117b22f3c48f8d850096007c3ac894d128a00c40178bd30dd22b1c3f7899f12e63ad4305499f8022003c006899f0096007c161894d128a00848118ed50d4a1a8c3ff8c851da603540de82ea97a736147f48bd31feb1ed43cf4bd38022003c0068bd3123a40546a3902b0a92361449389090096007c34687970e220a7c7fa855d031e233c48a902d89763832815cd851fd23b0a811c99f058625140108ed50ffe17b40de8ed29feb36147f4839a9b0b0034008800f124a2344167891717a6247418b804b003e351c4908b991fea25344a280210f1e1e440ac855506ae2b7c6c290230ad61ea4814c6e9158d408e0068011001e23445e9891d00963fd41678917062e351c4908b99125a1e3c2a688cf129a1e441ab802102b2155456f85490eb614fc811818f087e40a26c2c011001e00345e9891d0096249446882cf122e0c5c6a3892105861d64036803100de00bc36c860b1b0940a6008800f001a007c4a6894500de12d42d6851512d62b1c812c5731771408e0068011001e2344167891717a6247418b8ff51a8e24845cc878f0a9a233c2a4875b0a8204f41a4853f129a1e441ab802102b2155456f8823125a24a45e3891f183a1d5403789151f72034c812892f0a221254222808f204605fc0855025929a008425c80ef19ae3efc27a50238022259c204804712ae1bfc0fb9021855a) (ReplayFast.packedGroup 6 0x2742b580a10b5a12e42ae89ff0a9215cc4c5809112961da4614892116ca2e64270878f0f26055422e827915c1431e4f590c7196143262f7874b05d5431e4ed87b50f7a27fc27589f6a18b1af41ee8681093a0f12861c2b90e7d424e31f9092a1830db4167834aa17f1a3c33250bd9ab6295285dc16b18ca42e600d80e0a16f097434450af85fe0bec0b490aea16b0b3c17d90b386d20dac03b50b185a2174c17f82fb0c0a18240b48471215f0a3403b50ad8c8a2d8a855c755069a0d4c0b6827f00ed3ffe5958c1d1e9a13c43778749098613147ff4f4d965630747a650a986ca04dc0b750a784ee0b840318c85117a23ec2f2819b0d5e171c3e150a58792137417782e904ee06641648ad4a147174c30544c988e605b403b44c7898e1322850c15b028538de37c857d094114b684f85671b1a2fdc1b7879e829b14b4292814d1c6d427e3d0879d06e22fda84ec4bb15810dfe567837f0f41426e321909983ee18c265ec6ab1979403e3b0900ea12f3f347948f19094a2b8284ac2d30baa1d54168899b059e387423383b7077618bc31c81fb16d2424e32186dca12300a401385f2a11f25cc16587c8a11b018c47d86aea11717947e050898ed62c1c65550879396005400b8013122940c61629030817302e4071508585fe02e46c34b29813e026c11e877f047100360068b289fb700347ed4fad801a3eb25d2c00d17493f9e0068fe69bc700346f14d91801a3642613c00d184d3b760068edc9d9b00347664c4f801a313a74ec00d1d3939060068e409c4300347104e2f801a38ba042c00d0109387e0068e1e81070034041403f801a00fa043c00d010d010600680409c37003470d4043801a010a4cdc00d133538c60068e30979b00345e646d5801a1b526c6c00d1b192b8e0068ae29bcb00346f24d87801a361a633c00d18cd2fde0068bf698a700346294943801a250a5bbc00d16ed31560068c5495d300345744b11801a2c42590c00d16412bb60068aec80ef003403b4acf801a2b3a573c00d15cd420e0b68161069d42066518e0a9ecf3d9c4935033a0661da283fc463088541f60af8140a0f709f412f506b801a41aa831c7b520c541e61eb8c28a0c70ddc42190630f3d41de2b787a8a0eb1b343cf507382c60e6a838cd25122141be18b82c51705354e1938d52a0db11f45635063a0c6419e16788d0a0c71e6c833906311a1419e833892ca0d71b7c372899b122141a617e8301065e0782833c8cb1ea941963b186389eab00347aa5063801a0214830cddd06952b4e1ec83d115a541760c885b0929f2c944a7905c9eab1ed47aa505f838241760dd8ad4a0b706f416382eaa0b303bc0824b5996b21dba82bc4b920a7034c80e504d8c9a1e22825c5d50dfe136a824c89d12cf011c4b38e96a08730746c2503782ea050a814c71f0b6140761eb8b6f0055406e260856f191540261f98f7187ae3c527b4c6e50e2d3cd64908bcf164d39160238e449e131534614402b838600ac3a58b269deb0f2c2de85ee9ddb12c439e4ec1928212aa75ac7dd009139161f6841a9a5b1ebc3c14cad897213d25dec53f1307127c340497f8dca18624bdc1870b5925de2e78f0892e70b3425f88bc92d7107c4b3c41b08f612aa4b1c3c915a9257e1eb90091925256e0778ea092af0db4180495387a2137a4a6c54d0f2521ce72280d690bb12ec2a684e08feb1edc5de4523819a1fd2208c35506990fbe3f3806f90620722036c4870c2501ae0df8ef4809715cc1f784f0805f19143c3402d8996233a006c00d12c5008606984b91fae0ba442a885d183a2f1c20840118c9a0cea007c7850f02192c19d400d8022003c006802f12be00b44c18e09122e0b14010892506ce1ebc6de87a10d1a15248218ce30a46233c48a84bb01a600c449787610a261e147b8833510521ffc46988f110aa0bac0e18872806312ec64b856f19590086007800d002200bc4af802d1306382448b878b058a00844b9804b122a0c5406987bb12ce01b42b580310c9618f44698911008e07b443080e901de24bc289876100d60044037850b0a1e31c4204848f0b5521860838861061d00c63dd80310022003c006802f18ae2c7c5ca89110b6e1d442e7896b174225ec25c88d30dd62e32036c7bb12ce00c4008800f001a00bc0368ba111a6253462b8b95122225ac434c1ed07e621a24a6c011001e0034323863d128b007c5f1891080db00c4008800f001a00bc3a887610ebe18244b589110c960fcc46981ed10d1012e016852313050086007800d002200bc4af802d1306382448b82c50096237c42f802111a60c4c0e182eb01a62512010c011001e003419a806d003e13ac4bb80211289012e0168983009625164a985238a324122025c00f001a0044017895f005a260c7048917058a0c54069804b12ee008446989190057070c77640218ebe034c18a82c5129a25140158011001e0084006802f066a191411f8f6903d2007c35089a706b20d5c29182eb037a255c3c789371ae23b042704957929a25140108555190a1eec73a87890a2625ac4b380ef07ae34b2291c011001e003442a885915a224dc187878f01d203bc2a6892f119e144c5ea404b89d625fc0258957066a01b63268f68809716e4008800f001a070c80e402d92be012c016802f00da256c1b0830081571b8c58d408f83f618e2036c95f0022)) (q (ReplayFast.packedGroup 6 0x1a344fb83010bf2076c3a089cf0dbe3cfc30983a31969068e33b866f13f601fc03e808113d632842ea85dd0bb6232c3b480a312422d945cc81a3062219d4782904719b2278c69889cb01a621744f38d0713ad34c63ab875101ea40e266cc66f13f61da44908b6517b22e647c78d3101aa12e44c58091129634fc5698cd89a7f03545e785b7131602444a585eb0bde1a848534d318972262c048894b20b633bc27185570aaa3fda667c11901cd19ee2a8878e8ceb32842ed85dd119627ac33789fb0ed224845b28ccf03462e6433b878b0eb21d5c050809f00fe01f40338065010234c40f0830106aa25344f3853f1a0e19d433d8383071a1e443a186a113ed34c633789fb0ed224845b28ccf173219dc3c5875900fe01f4033806501020c9c66c81b506020d541c18d07129a279a683c75715f1336633789fb0ed224845e785b719b1068e4f5866f13f61da44908b65179e176c2ee88cb0eb216dc0d18ccf05fe06d466ccb2713bd333e33b875700fe01f404080c5016a150442e89e6834727ac33789fb0baa27bc3b48927160224845e7892b0bb6177446580a30cb616dc03f807d00ce020478281e5199e1aac3568cd9139e0c840e185ef19ce068c1d18ccc8347252c04887e71316068c0f587c899cf2f645cc83591bbe0bba0d1c98b0122252c3f38c850f92211416382490345336604f809b00fe080411c4ccf8cde27ec2ea89ef0ed2249c580892117322f3c2ed85dd1196028c2db898b013e026c048894b0f1e33ac2f58d07038a06f422d89cf047207a430b83a30f86155c6424ca193d619bc4fd85b719b119de33789fb0b6e333c65089eb0cee175466cc9f30f8e1a5c67546778cde27ec6678ca113d615ac050809f13de13ac3b489f712422e643d486df0dd627cc33b85910e8519de3ac868d0cee1e441aa8c98994315ac65087a8999f35544fb89df0cde27ec27789e30ad61d5c3a885b70142027c04d807f0102333c4908bcf0f521b7c65089eb19262c9c3468697036a1d0c3a089f30baa17742ed84090caa232c28680f5040208e44ed89d7071a350a650c5cd0b9e3282667c66f19cd31ee3508c7a8cdf19bc4ef48158d2234c2337c66f13d617344f785cf13e633644fb86e100d202042e8844521a220543ab85b700fe01f428989e30972333c1f98d3d0b2214fc6a44cd98cde27ac2e785cd0142027c03f80810c8e1edc66c4d1f97322ca62a6878e8cdf277c59489f70cde19344e790d10ef20f5c68f89ef0b6e028404f8d3f0e861a342f588dd111e144c28c89e32012272a69fc66f21a21de468f89ef0b6e1b7c667c8150142027428985b113c615ac3bec4b91a7d19be59489f721a2028404f8ccf13c61df4865866f0f6e1d1a865c0a1013e1edc3a24b299a3e27bc8658b29219b2cbc4e94d1f999e278c86b90d0999f144c8684b2f965e276a594d0d10b6e333c68f85d51651347e4f987c71a3d2ca64f78ccf13be2ca48668d4d13fd433640a90cd0f392ca64f785dd00ce0b6c2f081e521a201fc3468d07139e08045944ccf93be434466785191395435e2ea877c999f43441eb88dd16e6034c27184b9199d43563848740a1a332c486889f70f72276a868c815014202742d68d558ad63552866c7ad219713ac4ff4d559aaa1ea27bdc56b19bd3cf609f85449e172f3c4584d498ade279a693c5131961346e4588cd699bb36dc0fd4bb9858e3c2a277cd2713de13bc66e863b13ee18fc4e790d501d2277c4c5809d013602444a580ef01e20c6c4e58771024a047c490891f018a2f6460e8d1b21963cb45dc8ac89a370c6c03f807d01020b2c4ed83291e163c1266ed0d501d2027404d807f00fa02044f5876912422f6466e874d060e03bc4e589db024a047c1948333018a346c7824cdd93d61da448f89df21aa30744c58091009630d6563898b129603c41858f7a89df435407489df1a4e27bc050809f19ba1db44908bcf09de16dc2ea85cd13e627ac65290cd0f52337c36f89f721ae324a277c9df21aa03a466e876d12422d9427789eb01d2027404d84b907ae30d2277c9df1a4e27bc86a80e919ba1db448f8c1d12422e644c5809100fe252c86c89ff09de43343d486df1a921a34499878f06aa056425c8555009613c456383e915be18cc1ab89d313ae276c6db8da903f5352686680a1013e1d044fb8cdf13e601a479e860289df43644ff90d501d233743b6892117322d944c580a1013e02444a585490f1e1e4c346827909de1ea436f874113ee1ba435390d089df43644ff90d501d233743b6891f12422e642a4878f0d1a30742778d4921b70f1c30150d980fe01f404090d90d761b144f989f719be15bc866855d13cd436686a80e919ba1db44908b650c060f1c074809d013612e461ac4e3018a047c61a4cdd813a026c66e50d78d1a1d0231bc7510c6d43564ef898b012201fc03e894b010212e43b48921123e2d945cc8c1d09e6361477790cd13ce15242ae8c2913fe0f4c869c7930f1e09e4868c99f15c1433e43c89290ed14336050809d1be5431e0928127016604026a4c4b90142027404d84f109ea15ac07485ad0a92137c5b289211a913d3618e89ca9a4f432c3b48927123e2c0486389df183a262c050809f0122252c1f98c8b1e9a1d2426284c30dbe1b9437586ef0c2e27dc4f986b31cce349c3a050cb80fa01fc040856f13ce) (ReplayFast.packedGroup 6 0xcac1ce4c35813e027403f807d01023c1407782c5062a323401047c783560d4a05fc0bf0f8d3046268875c96bb034c17740bf8ece019427480be96871aa43c88b0584e21c42245c48b1dd52be660e8b4295cb134c57c49f383aa0c023e3cd6313f502fe28d84ee80cb278c03289fb1ac6349a034cbf310b901964e5806513d60c7403440ad98821d0a034cc5905e227fc4ef877112422f3c5b28b9900d21a846ac406987ae324c4af87910f1e17cc2de85bf0aaa09d465a40659396019461a8c59017e276c3de89f713be01f403f808113c6304466182f113fe1db44908bd917322d940348f05015a24cc3c986a70aae3262056c92117320bc44ff8f4901a62d944f1807d00fe02044f384cb0c0e262c048894b06b2275c2a0853f027e02b43e3878d0d221a9c27089f3190a39d42208b5c8f8f24845cc82f113fe02444a5878f0f8e155403188cc815b02b43d48cdf0dbe27cc341844116091f1e4938909166615d2034c2f113fe1db4493890913c601f403f808113ce132c3b3860700d22b944f18c6916661f1a572c0ad0a821d741678ae499870bc44ff84bb0a9a02b43b68c871242249c48f80d316ca2e645d589d309be25343c783c707a60f2413c860b196a06d40ed89cf008e085c0d0819f0ffd304617889ff1316024403f807d129602042b585771821316630389e305e227fc4c580a1013a024403f807d129602042d8856b0aee277c608c9e70a9a12ec3b68c87124203445b28b991176137c4a6878f0a4a1ea41e982791ce1019630389e305e227fc050809d00fe01f4040835500ca16c42bb89e700cf32044a6406586aa02fc4e587670c0e278c17889ff015a01fc03e806700ca02047a68c590eda24844938b6517322f645d5894d0f26279c2ab85550aee132c4ef8c9913a601a44fb87bd07060b3c3ae85410ec6304409f89ef139e0d046c3804703da06d410b406993c6132c30380ad00d21c2c34889f30a7e11041ef8cc90c06182c3b18d0a9933262c048894b214a068a62cc35518b102fe05f83551e9a1a3462cc2f1126627fa05fc68d0c0e278c17889ff0142027403f807d010230d405f85b10aee279c5c7c54d1a2102fe05f8d589197347c49040bf93961a34033806905e21c2c36c8b8f186a181c4f189ff00fe01f4040877112422d9462c8f0501a621744f385770996150429f84410cf2326405f8ae505aa232a62ccc3518b21dc2652c0e1060131664908b9905e227fc056807f00fa02043c787a90a9a1b944f389ef0aee132c3b1893f199130d64e5831106460c944e989cf03b6330a5c7c769124e2424599892117320bc44ff878f0a9a1f1a599c47d09161c3a3e3c98b01221fe2178cd4105e10bd6220853e85e33514050809d196216c42b58b8f05e227ec17a8311063a272c28a89e313be1da4346809d0136248448f8bcf16ca307475080e9023a03144af8ce113d50bd617889fb171e1a346a28cb10f8e27ac17a89e30a2a272c4ef876f12422f3c5b2895f01a6274c42189da8f8f2e3c050809d1a8a16c42b58ce085eb0bc44fd89eb16660bc44fd876d014202746a285b10ad632c45c7868d12422f3c4ef83d70be60bd43e386b513ed2cbe026810a85eb12e460e84f3131602443d486e918690bc6658851313c612e428c89cb13be2e3c34680a1013a35142d8856b013e026c03e80810b0a338c1aa82f113d60f5c62c82f50bd617cc2dc8b2f036a27bc4e7864504852cbe1aa807f00fa02043a58b2f1e0a327618f8fd698b30c4417a85eb0e963f5c86642f58972327446a42f193be278c056807f01020bd435d89f70e0a27cc3718c591cae27bc727875f0c62101c3c184d1076a1d7430482f1043e33fa62cc63d1cae27ba5c7cd450f3919de050809d0b5a15dc33b4b5d8326232a582c25d119519be3478cea83470c8c58280d3171d02b60d189eb0cde27ec05689ff194a16dc3b48921179e277c649868d1a821e72439c3bf081119de27789e28b0f1da458385ee834717342e780ad13fe161c0d189f70cee02b44ff8d411aaa3d7a33bc5cd015a27fc2e78587034627dc33789fb13de27cc3b48927160219da0d1c0a1013e01fc04081a28b0f19bc4fd85cd13de173c4f985b70bea1da44938b010b0e27dc4ef887316ba181a439c0ad194e27fa2c3c66f13f617344f78769124e2c042e789f30b0e181c33bce0b13bd161e2db85cd13de19bc4fd8769124e2c042e789f30dc218540f485f90bea02b44ff809f01361e743d18587139e08e41c689da8b0f16dc2e689ef0cde27ec2e789f30dc22ec20d1c6c521a902b633b85d30ba2232c0d18587015a01a404085cf1a42275a33bc66f13f631640d14675827e0d420d1c677013a02840d185ac87471a5c2f641a38cee1d5c03f807d010201a40d185cf0ba2111429f89e70746278c33a887299432d543b64873898217442e988cb0146173c4f9866f13f617344f7809112961534650876d190e24845b28b99122633dc4a6878f08ba267c16f869f10e5328604f809b00fe080418d8317139e276c6a989d28ceb0e8c33781030a350e8e03e807f01021d5c33b80690346173c2e884450a7e279c2e685d3119634c44e583a30cde0c744fd43a3897615342e789f30cde27ec2e689ef0eb216dc050809f0eda321c4908927018a034c5b28b991602274c26f894d0f1e348c22e835504f2))) (q (q (ReplayFast.packedGroup 6 0xc4417f8e3289931bd437b801280cb019426450ab80ca42aa857c065215d42d603290b48a5b0194296509f80ca427a858c06521613d560328f54801b01940064fdb80ca3f6a5d2c06517493f9e0328fe69bc701946f14f5180ca3d426c8c0651b21309e0328c269dbb019476e4c4f80ca313a720c0651c8138860328e209c5f01947174e1f80ca387a00ac0650029004e0328012802f019400b46d580ca1b526c6c0651b192b8e0328ae29bcb01946f24c6780ca319a5fbc06517ed314e0328c52928701944a14b7780ca2dda62ac06518a92ba60328ae8962301945884b2180ca2c82027c065009d01de0328076959f01945674ae780ca2b9a894c2792075449e25c8ac0a24b12f425f8afea24701946b18013002e005402186328d0b26e44de89b10d661a121d1c5bb0745448614481e4a23f01940278238a23b057c0a1511b8ba2174c48e511980ca3f6c3cf911785160c0277fc065002e3bfa88ac06503b63f243048471215d444e2d785b308d612d2859c06521654446146828b0605443e06f8329137d40a60328acf0d051c7638e90289e03019400b8f00a21b0584847510b816603ea884ca6d1c12296a5f0c31303da16e40e185ef11aa237c59587d910be027430b821305ce0bac244827102aa1fbc5f05107853607ea882c6890d020a6412f510380ca0054009801711a10dfe032837f0f393b3603287af1d9900be3af802ea09b0cd43dc904c89ef0fcc7058d3b09ed440624a83bb088543fe00e843d04c143f6032843900ee157c0988540a1f71d7c3228630a1f30b5c16a8916a11f05d48474e37880a12c471b50f78b72324a87ac691148143ce31d8630a1e30f5c20a50ef84aa1a0a876c7bd218543ae2e08664a1d3063c2d950e78b762b02872c2b7073d03e607c8082a1c7061c78250e1896a16aa86fc4eb1485437613d82baa1b301942cb818d1bca1d0a057c0af0255435e0fa823ea1ab144c2834d6b87ae35aa869c6eb148143461f986eb1ad5433643b87a90a4a121448050cb81de3f82708c5bb1c2143161eb90bf87e635aa85bc4b918ed429e23284449fe73fcc3c750a58a8e14fc0b08140a137295c3508a50a11f02ec0a04d4d948628fc6a68a369f5b01940098faca0f716e42f5506d81ee142a82fcef11a1d413e0b48386a08f019400a801700262492718c29b1ac701946b1442f8bb610ba3eac2c50fa9384e32d8e129a531a6c69447038ea238c231bc06502ba01da319c6370c651c06380808d0e0540663a5908e98fb16e463e5009804e417a569c02715a50fde01d83f69bb71acc6ed4e678072399a217c42f21893ffe19090188fab0c543ea4e6d92ea39b27fbc5bb217d38f61d58e3c9c631d5c7184c9b8b76326a7dcc6fb21353ede04c906c9f6b00ec7da4e238bb2388a7afc5dd216d3b3e14b8ece812312540484f4d834e41ea775c0bb1f713a762ea8fb69ce3019400a8013002e24426efc065002a004c00b892c9b9f01940098017002a266a6b1c0151d3935760828d59902e22b26aac3670f4135261e3860c9a8b00640ea8d869a870d548374d4185aa1d7269fcb6519ed34c60da906e975b011c5d68abc9a4f1d242704d078c8e2cea67fcadf20d93386069831505d1336618a8abc99930cb417f4cc3864e0bea658c27504e2084a61bc1ad03f52e76203801d03f52e4e81e88ea93ff18f43af878693f73ae4106841e93ef06b410049ef834e07824f5c36d0f450d7e827835e93c706d427389df818a0c0a4edc25d0d05273e5b28bcf139d275e00c80e493a700640d28d86939f373c26f498b858a0c3a337c5bb0cdd252e13a8ae08c0f2e743b444ef97260c3a178cdc301f5028625c87fe813f078417d409d8b72185204dc6a5190902461dd840881031ad43ce407f87e6366a03ec7070d05019604880650142027403f807d010212e425d89e30c0e279c28a85770b590246032809b0a3227ec3b4892116ca019404d851913f614544f182f113fe276c4ef8769123e2be44908b99198613bc2a48557013e27dc4f78769123e2be44938bab121224845cc8bcf131602444a58ac715be3d2435489d30f22275c1aa827104ea0b3c38c8eb913d636a417e89cf018a138c209831b043527be4c5809100fe01f44a5808106523c1433bcf4915c1027e17889ff13b6019404d851913f6277c3b4891f183a14544f180a1013e02743de8b390ad6322c4f7839b073a35741aa8311126513be17889ff00ca026c28a89e30a3227ec661898b0122252c27789f70ed240944908b9921a513be032851913f6276c17889ff0f7a1da404f809d12422e6464687928137330c4ed806505e227fc050809d013601fc03e808119621eec3de89fb13ee13bc30385ad0cee15ac4f3854d186e138406281271316024403f807d1296020418883290ed63c144908b9911761e4c7a485250f520d647384cc385e227fc2aa8cc30f1e24dc4988d7110ee0bc44ff855500ca028404e807f00fa020466489e30c0e14542d6856b0aee279c25d8525089e137a664c2f113fe12e463489de99870bc44ff855513b60194353845d13ee1ef465885190a2a27ec4f18cb5897230a264cc5570f2531a62aa83d309bd3166301860b0466195a61ac5250f1e10843468680939718f43c140bf87e63ffc443406580ca02fc65884e90a36019405f89cb013e02744ef89db186a) (ReplayFast.packedGroup 6 0x2ad2904d209150d4abe3488a68a4f32a7c55685bb24f14ab63b18506a5570c5c51e52a984aa1a22953c4a1002d4a9632483e09c371d8c3ae82d705aa386a757ceaf15014a8e16a81e2a3673eb48d9843f0d0d4a865568a7b154e2ac45448ab51a46345c7055271859e49c294fcae906de3b7294ec52f0d02127c383529b85f60c0c16980e098d71d7463582d301054a663d78c52a52f157c03b5295a4a21e3a949c4b91515205625c8814a523290c6918a40a51f4a0c52c528d996a2a2a945c16b02da0c02944ca4d01de2812909d21314854a1e5578a7d15162aa47058ab2a50b456c8dd5283a40a30a2940c1b301092dee5bd8cf6a4ff030c041527da2b60bf293dc7b91f2d49e654f8ab518f62ac293bc46f07cd49d63d78dc2a4e72a2c65a8ab4a4e342cc180526da4b649b41ef522f953e48bc55a526f863a283a936c075220949ae572924b0a7d49a600984971e7b134c79e5267925e246c48c8e571221494e53b8a2b15462a149298a12a4ab483425c9254a4cb2abc5548d5b1461498e51982c514aa48145298a1d2046295a930c5110a0e145c7754e578972395a85eca53217a287292fc7051b9d497652a86e314ad496e23183b707bd49668478542a4af456c18052558d222a12929c3f31e293bde77b8950a4a329543488a56a49f48145268cd71409493652f8a5d14ca382c534468580761a145af89b4a49735bc1db8086a1a7434c51f50d1953e2ab455a8a7b15122a9c34b90d0a49316ec52a5247876a101a922caaf0dd62aa227bca7315362a6454084f7141d490e19682fc811f19143af808ea483004c00f523f9236337c00f523d83da2b7291dcab714d548e63b9875ca46f13442698086a42f02d490b52358972408a919c4d109a60212918c9bb0f2148be55384eb156148b62a189a387c60f9c00d89a2a45711a41f3522988d21d0a1c1c07300ea0e0a913c74308d20f82434caa5145a29e450a8869150d13de07784f6a44726ec9118aa0a44b095c0d95223955e1a3c5595221a2a61daa90fca591fd2281290ece4d14b1486e3de8742a433294452984eb14ad485e0ae8140a42b2a845598cab155d484e51f8a391482382c51b5211824604940b180e4a41f170430a520d89722a1a905cab515662abc5188aa90dc217045d8520994862ebc50a520796ee1e8a902c4b91499480e0a0807307bd48063b48aaca3ff35d48fc51fd95362a0454c8a7323f70fcc5af51f98bde384c52081c314553be677c8aaca3ef2a6c3758a98a3eb38d43b851f38ed22a9a8f8caad1a4a2a9a8f3c64b23cd2f8655089c513fa2aa45188a47058a2f828f7c5d916293fb65438aa5155647b43758feca3db2a941f98a78a3d72a6c6928a989aeb35d454d85c1153147a654d8a991ab6289a8f3c1ff036547965578d251551478e7af8701094147862bc853ea3bf2abc3378aa0a3bb1d943ae51db8b76161a8ecc6270eb9475e5598cdf155d47565408a8719562a128e9c629036547465228a43148228f455b9088a39f11a41ef506ba0d61b943718e9d122147363b1850c9d0b3a143ff5001a00223fa8e5c0770872387a8e4c17506a5471e0ba80bb020147162dd8fbca3872aa42a68a8ea3830fcc25c8415111e20aa1c2c07300ea0e128dfc1271c0e0142874c7bd21d13286650809ca37b0b5c1a942f589a20bd28ddc1db064e0c0a7bbc8ef11c5250e3da8f77128546e63ab85cd236f1434285849b10e53e763de8f9ca36b11a423785b4a0bf170482f50758572190c120437d86fa41d24abc2cf12ad2cc659882e8a3671bd437b8faca36333dc26f84bb14fd143e03b915b0a1d31c60e690d6828b132c267816118e2051423984651ebd46be3249114a35b1d7416882d3008546ae3ac82fea32717340fa9192a353173431786390c7e07ea8d3c54d102946962e6863f2347073c58f51a183ae0c0a8cfc5cd0c7e18c28cec7a106f62e928cdc4410d01466606989a6a32f100c02151959c6218d28c9c63f0c6946462018638a31f12d42da518d8dfe1bf47d6518b8e8a1cf414382baa31320c43f35187880610140098042a30b005c0098015125d460e8918dcf0c3a1d5c288404d8fba01328c0c16b01c145fe039816322f545f60b2816d22f712d42d651798bb2175c01f51779b0e038403881e097930c9402387711792041a5c5c325008e2e2a8bac283057945ce2478406a2e3075417f516f85fe0bf44c78faf22b545b60288124a2d7014409185a9023943f62bd90fca2d312e467d516785260af28b2c4730f5e45941cd816700ee0a041a7834b02e20b5c2ae8142a2cb11cc143807702c2420c1a6829105aa0af435a8260a2c70cd41cb83990566059c03b51618d0e1a040d8825e9eb32f4c7ac4e578dd6395a676c4b919da1da2287c0df05f91426284850ea2bf1534295515d8e721cb4147515b86ea0dcc03b51598a8214fc09b843900ed455e3ab868b130e3b3a8aac4d109a62442604c6531811454e18e8a06a2a30ddc3aa82fb0f3e210c14584730dad453e6928a84a29b073417d514b8f421e743658fdaa2931eec3c251478dd23e828a2c55315c1450e12c8014a2830c5c51c513f8f6a210a89ec5c1158144ee39b85aea2730d941b18076a26f0b1448951358f4644ce1b8913186de01da296c7b10a5939463188e510c6944be1f9856f14e144b6128834aa257)) (q (ReplayFast.packedGroup 6 0x489471282930e85499e29c8352a21304f497b4b19a4c618dc79e82cf0bc217dc2ff8b190c8e18f4798807300ea11a499283551c123cf44f582cf267e44249338544a213480c2058701256a0d5470482cf267a15ec29c8353221207a4912923304c14cf670483551e7a0b3c2a19267868e4d0c884ca6714d244246e48e73126e239456e4b198bfe498c31b8f3d13d60b3c58c83df00e611a46529096a3bb132c2ff85f7248e477284bc5ff1d2a1efc2fb92631e7a425c2d593150ad615e49238c7f23ba1d74313892d244b489400a51dd8ea6388c97d925e9633498c1678637267a3cf42ff83df00e611a403a85f7078e480c58c93410ad615e42bd9267002a095c1a9853923b94d0679e8ca50a7e150c25b9341018a30e453553459602356a9a0c2cf06020d1c5358a6726824d0e0f481b312594d063b489271602327c5324b19a3962c6436f8b9f0b5532961678361082e329299ed26313d617dc31b865707be36a4234933ca67f3d7c0439338a67b1efc2d5933b8ad615e498393398d024ba4383533798722ac299acdc9126e239456e8a648c6f0b3c23183e5216617fc1a58bc124e204fc31b825504a2492a999c085010e020c800533189d62942997c3350f09498e1f1813ba4c604ec63293298f5a1e72993cd171a454bae3ed8a1a9a274ba45de8d12a4c704ec31e86470bfe17dc7988c6525d6498a91acaa9156628c455792351515496692c850aa4c701d4039925b18ca192c31e86470bfe17dc991932924c6496c991864b00a2191c2ff85f706564c9c17f92cb0ea6132c26980e1265e1de408a839d057a0a4414981b324654cbe1958c1b0722431c1148124a65b1464806532b9ede3fb2994c0732646192c31e864707064c9c931d3290eba1d8493153298c8e18f432584cb24c54c9e99193250602134c965486990d2290a992c30105f60cc407053238eb6151478988d6a64315ac983531f993e2ab209dcc6502754c666408792a42f102428444fd996a297a1c6c4fd0eb904ee09d879d0f6a2922115ce670c2d04ee90b838d07c608ac31d83df08d204ec98c8a48a63b1cec1ce4b558dd62d545ed531b94f6395c54453198f7a2ce42b5857926220ac498bc7d724354c4600a801324cd4b5e2b592d18f52487652a86eb14a508ae09d838d04560f8a5a4c76916923a5a115c22b242f496c901c4cb0aee14fa8b7c6910e21425e3df85770a8616ac28a92d6845708ac52c90970ad644ae90e8a54a12f0f1c2ff83df08d201cc92d8a490a86485c90188d7225600643b58921124e2f64484916f258e296c9478a5514ae4bf434885570dc63d844ce8a4b212e28728b7d2d122de0ca428d530f818a0c02115c63f04554c1e95c87a8a60b02ec01f50f5a1ea290a486c88f121904ee1f1813b0c9218ec1c692cea5ef15ec2a152cf94b21da492ec927160242f25c4c4cb1711098e3a98f1282770e3409d83e2845729643b48927160229545258a53260a295a114c179259d04ee0458d6f011217fc2fb83c724ba0f7c03a846904c64c5c2bd8187260e150c09d817501063c4c25b875b099606cc28d822904564c4408e52cf82ea150a92ec08b1ade0f1c1ef846924ba4c5a936c91f183a493a92ec57b260e4c542a181751e2612dc265851b14b21da44908927123e2f64484888d183a3e8c93692c714b638cc52692fd25e63d4c92e8e3314aa292c50e8a570d22425a936c32922d6031461c521d99be295a1c6c3e3071a17dc92d83df24da1a043448b1908d21bd498a9142871b0f8c2fb838d261e18fc6fb83c724b60f7c93692f70d024b3c22684690dbe405498b8f13099612dc98381870a360e54194921d14b629649798c39124e247c52680251212223460e8f531f462be450e8a571e522b8298bc7bf262b15ec2a181710b612ef621f8bbca6270aa41475309a2864a024c1c43f13053ade75b8a68871b0f8c2fb9309261e18fc6fb83c724b60f7c97b807308d215ec7898187260e150c25b84cb0b62146c847838d22d64c460628c3914b14c3e1f185f725d54c362b592e6a5d7496c1ef926d0d021a24974807300324bac0458706a617057c46b530987060f7a8f0c43f23c14a063418e3125021c1a983c57b12f54c167058a4ca6072a0c66b8a10a603408c50052ff8e2e09cc38752fd9682256297dc75b1c4a48ca839c16920e54be60698c38a5ef496c93692e90029487e90f8a32a5eb46240e352f39872055c6144e239b9e388c4cd52f181e20fda059c0b3007d4bbe3ea8a16a5db0c9c17f52eb8282450c24f8542a5d31a0414c8688a5cf1ea452986e514ad4b9655b876aa003004c8238e71002a4002971c1f303654b86521831705d14b7e00990471ce2005447f801f0d4241ea96eca8b148e2ebc50c52db839606ca96cc13b010548069008936a5af1efc2d8817103214b562758a68a5a712e47de52d185fe0c041c1838d071616d2967c5dd04a61a22966cb0716954b2e29f92c50a894b2690b8300a58f0b1451952c582ee485a961c6fb0562486a960c7d7053938465288e1114a90f861f283e108de14fa95fc1c3148d4af61588742a577004c0a0520191b22f0c70992009fbb2a9453c8a2d150e48347ee8a14a5734ae437286e315454ae655286eb15554ade19582fca56b15e425052a3859e4a8a959c64707c14ac62bc8016902b2ab45588a89102a) (ReplayFast.packedGroup 6 0x5a46ef817924fd48fe5cb91dd85ae474e00f906b0f5145ae311925b0a7d432e1ab8ae0a12f2ab454d8a411456070c83750358936127c31c46278c4e0f8a7ebc2d51c6b176491281f90029327612881b28c4f498c31185f70c7617fc92d8f3d1e2614fc3f1856b0af2189a3f1c75505aa19da313c75d0c4e489491f462387c6188c6ae84d30eae498c323925b267e188c99487570c4617fc798846900ea01cc2658d5d0816496c325864724c604541e387e31c692d169438b4525b91f8e38084cb0eb612dc3ab9109256a0054912825703d236dc1a98355070e14e43dd85b1031e1f8c51b8a3f148228e450183f30b82432a3f1cc9d150a28ac50983130fc532761628c9d105620a45b989372412372496e4c9d858a17045148a83193a284271ac4d3099612dc48b891922aa24bc00f891b07e60b1482f4d5d8c7a0f8a311c62307c530be110829c8fc70b147eb4685a57e28c233bc085010e020c92f462389a6132c3a984b70eae0f1c1ef844d1aba18ec31f916b0c462474019887511922494497899b003e234c36f876925e6249c48f89091e52321457c87ee8c4735748b5863f0c76498c342925b099644241ef844d00ea146c8e785ff09a61d6c08a83c70a3a064c7af91dd011a11dc2bc82bd0c460d2c1228e35031e0e541888c2f130227044fc8a2f156a20545228ab1155a155c37187e3127219da3f1c691121223cc79486670fc619a279cc5c7113210a2617c477096e1da44908927173222347d18c2f155e29044dc897915564bcc33b4c2f89961da4493888d1f4611dc25b851d1e7230bc4e2928d25e615644608ac69e73132c25b86df256a0fa479c86e3150d3ce648f8c1d1ea6249c4468fa30dc62b6c53c889b1d821052617c769124e22347d18909124223bc5cc8c2f12d2474c5434c2f8ed2249c4468fa3123e3074484892111de2e647a98c2f23a6290c99b80cd058a1ffc79c87f29c6b29ac3b48e35124e22347d18a670ed2249c484892111de2e6423b84cb0a3a425c5458969150e1b8c81a50978ed2247c60e8927121224844778b9908ee12dc28e8c2f212e1b7c95a83e90f4e13c297bc6e31565425e5369035a3a629a26aed25b0996134c25b8757022a0f1c6ae891d122e246443a88c922aa24bc18b83f30ede2484493891f058a22345808c1d1226105464588af123611f434086df2069357693181150bfe1a148e7925b09963574205910907be01d4039875b0eae3d7c84b934f25ee4d263de8b38a5ef44243ad84b70eae0e1c6db9225256a1b7c53587691242249c5808a6514ce483c1848912a3c72f7452e5097a4b6478c9314d5d8996102c88484d30eae14b49a4468589a612dc08a83c725ee18fc02883df00e603946ae891d122e00fc3428c389abb045497b916b07be11a4226807324b618fc31d85ff09a6132c3ad9263078e14747af9109212e477423b85790b5a188c0be818f069609149a98a2f1512291450b8313175e034c0778d5ca6a738a43b48921124e24a45b28b9911de24244468bc725ba3e8c77b935314822a145d78a12a6a7482437191d39b92348c34881590e22199c33482710fc7171c3f146238c461d6c3ab854309420d1c8e946238eb61d5c311849f03660d1c2a1516b822a134c1ef807301ca18fc25b9263078e1e743d1836726a6247448b803f18720cf4069916b12294d4e93187a307be11a492d863b0bfe134c3ad87571ebe44248ee85790a860d1c0d986290c464ad297bc5ff09a6132c08a83c707be01cc072935325ee247401e8917007e24bc18b876f12422d945d78915023e063c49652f7a4c6496c88483df08d201d403984cb08161d6c3ab811526aa4d5c1c387bd167215e497b5357a2121d6c3ab834d1b6e14e491285ab0e464ad29aad25b24c644241ef846923c7132c2058657267a15e48f1535387be11a4265840b24b617fc269875724c614b488493498cae4cfc38092b5268f4cf448e934392324d248aa533d8eb61d5c9a14b1980ee0d8c896468581a6245408f818f067a484231bc25d06a502fe4f889b914ee2a8c4bc8a2b017e494a27bc4f715390e361a387d70d0d0b06499811b94c61a5c533411598ca498c31b82cf13d63cf458c91cf07c60f7c2fb85ff00e601d4652838d0d0a18f431d863f0a360b0488487bf125a0b3c08a85b10af24cf208ac115023645c29a0c56b18fd0e36265838d0a7d1a1658c83e30bfe498c31b8f3d059e1a143bf85191b0d1a16931863724063cf458c83e307be01cc2ff8ca5089a01d42fb85e1239e0f1c9a08649268e1a145aac91d123224444978b5512351a1616792030a364d4c4f593510e1644249a78684a6a70c0408c82faa6a32ad45548a8b155e29f45aac7690b822d529a7c5790b224bda342c35524064424167853f0a8612dc1a381b30d0a4d3604681fe8d0b06cc0f48e3114d61da46148921124e247c5cc888d160230743c88fa30d0a299c61c8c9f0d3e00940ab8a7515062b7c0258ac6a6971d4c29f5347a4063cf41678f5f0d1224744978c7f097215ac61c8543018a0d1c1805341a406146c2058f3d194a0b3c32b832d1992045c9a09347123a24644889349803e24bc840891aa68f442438092b5268700540f99224a6833d7c9748041057e08e258ccb1907c54cf616785d9002a07e412b829d06a6187c29c875c9983330470952f7802a))))) (q (q (q (ReplayFast.packedGroup 6 0x419417d8ca5062229ac3b582c112422f3c5b28a6314ce16ec6c085ef0d361a5c01389fd1516267c1af433d8ad6355c226833d130227044fc8a45156a2ab454f8a7b145e0b142dd83131a1a0d5c1ac8e35990a2b6c3d4433d80a215ac726891f183a1ef42bb85910b320cf48638d6f94be256c5034d57803a078c03b8d6f051d0f8609b856b078e0f841aa83471cae4d342bb8d571c6a33048f250718ad63caa72bc7390e4600743248579002e07f414e4e35953229cc72b8a809adf093495843e187c20f1c2b587bd0aee43446ab87a91adb1bac5324d5794ee433c617caa3150a2d4e25c8c8a8c470934617828e87c317fc1ee857900ee005c126915c871b04541db83b9036213442a281371e260e341f0864316a60b3c311835506c229ac160c2c118ff0c6c50f42c1858229b2311c3b90696188c1f2c29107c9188e00e862304c12d4e1f08643022a0edc26885451e260ee40d8838d026e2d4c2bc80170df631fc03a8469257a0e1a63fc3e1022a13441db8f130a8a04dc1dc81b1071a190c5a98579002e1bec1a3834500ee0a145ded1d905392d4e00e81e307720ed45a9807708d22ef437d874305220a4c1a587550c712ef600e801704c207ec1a5875520692d4e1dc862305560f941474623802e188c13d834b0eaa30dc81a46238922127c3a143e1822a0edc26885451e260e342b58579002e04541db83b9036213442a281370caa0abc1f083e506963cac98b846922710f961268299245201da1f0c655055e0d141a483e1051e01dc2348d0087c30884960438d826e13442ff863b07ba01dc2bc8017049a0aac1478345269e19420d8c4d11e262ef49748016822b0e343119263022a06c41f2853f0a8249ac9a08b0b1ade0d1c8f78289011a0f842fb91e687cb0e3499483e48ca317dc3ae43e5a4c6188c1c681b1022a3a242a2834507ca47bc2b58651260d19f651f8d2514811946328838c87cb3a242b583e50cf906c608a838d0c46498c3d181b124d64d0416a912c83633a24789856b0ca219f416a8db70696095c0d880150936127c77393068cfb3a2479e856b123619f46ae93328cfb3cf431e90708ca3191c1f146279a4a28aa1f2c641251904561c6862324c6189c08a8ae50a7e15048ac916b161604f41a3828908c64acc21f926307ca177471a930887cb118c959843f010a194434185f716a504561c6932924c64b7c08a862724c64b7c311867d07ca3cf49048b538baa4cca1f2c3e50cfb498c31185f72501189e3d186268ca31c1c31e83e48c4f189c9318dad071a188c32883e51e7a1514999875f0baa35b434446518c4e0e3431185f70c7a496c6894627a4c636b408ac38d0c8e498c1f28f3d11fe1934469864112220f1c08a891703862d2c46f87d9010e021431183e10ad63c4c3d486df1bbe07b418987b904260a7c913438da3a2189c31192630ca24b7c1c6867d16a6355c79e8545010a021c1a387070d0d19f63138c7f071a498c8e8865125be19f46ab87a31e7a4cca33ed1d10c462ef4313838d24c6194496f91dc871b498c8e886510ad6188c33e9269254a118c1c68544a5bf3d7c29d86369aaf1d6429d8d568cfb19442b591d124c636b493492a500e601d423184691e7a4b343ac834b0cfa24b415c921aa59b1f5c8e54dad85aa36b2934c62718fe19525a9d20908c62516904853b0c6e2ef42b592bf06a6095412d807702d225145a99268a57f0b5c1a1807d810a01f28eec56b267214ec1a6875523b931fe2fb865123a215ac92d8c7ea503496c904c545068e1a2231bc2d50c6d2d4e0bc80c28ca34744313862324c604541e38ae50a7e15048ac916b08c610fc09e825524121944952928106960b5487c891d010a0c5c5a9528184aa04f45728b0b05124a042ee933296a72d4c96f4651a41204548e892630c46456412a8541027a14fc21f8627078e194495f834b17fe4a8c393828ea57f2b94585836305124afc2ee8e2f1c4a005295fc91d122e23fc48888d323ea070c9665209a4c64744311915904aa17dc34185ff0a7e10fc3139209051e1c9c14a8706a413474493186230a7e10fc2a0813d22b209542fb86831c6217fc5728b0b06c6327449651d1a3a2498c2969208a44b28a43758a2aa413188c93192091d123c4c95f82d5244a0d2c12b8579002948968e89225254a11a403a811524c6188c9048e890a8a04dc2b5838705724c5a912d2250c4e1952904d2250c460f828e8c627244a193a0d1d1c723a248ec08f81a325de2a220d1c76b12422d9490481a314264224507534d955a2ad46608a9ea44b189c2fb85ff257e489432492630c460b543ae934d1d124d4e9018764a69b0b5429f93411ade4d3464e5225a4c6188c2fb92bf05aa1d743138115244a1e8c1b79341269f15dc3b252258bee0b543ae85ff0cae4cdc9a08e891e264d3c2bc9224a69f07cc3b285811ac54d0629f854108c604dc03b533785aa094464e834b03d20d541b19335a66a2adc3b5892716024ae4532920f14cd4cd65568ab1266a2ad295fc6270c46498c935856b1d124a3679e92879222349448d527f827a0d4a8b5c62324c645641b787a28c4f189c8b585d50c460f949a083e0a47f0b5c3ae516b8c4e1754311926322d60b54717861f172d45ae311862724c6412c2ea863b1bee45ac2b58c7f08c614ec91f8755069a0d4c13f807706ca) (q (ReplayFast.packedGroup 6 0x740fe801b0a92039474c84a1002e093414e828506960b0c6f692349d3301442a4859b0b46047c5a28ded8e6e340649b865191ca47e227ec76121a90a9e050855d015a028423782a700ee04dc0b6834d0eb60b5416b85472496110463242a7814211bc01185f7015a15241e3925b07be195c95484d10e024a9409e8d01054e13f440a42a7814202b4237807124b60f7c01186570bee4aa438084d1254a04f4680801b076a19442a4851d09d20a9a680c3b500e211bc89c8d010566005c25085a10c47168c1cd42a78cae29b495c87010e6e24e4484838d14d237b400b824d054e0a7431181e906aa4cd26f6cf6108ee1284251870f0aea1a4446689b90f9d1cde3c792af14cd008e32385ff015a0284237925b07be006c26883b50a8e058409e80770ca2008c1b78edd0e6e1c8c959915c8ca317fc93882cf216a038408c8651021a14243b24023814211bc92d80ad07be13442a381610bee01dc954813d076a0074324870b0bfe15241e3851d25be13a40fe92c91bda1b7c3938a6d1d321e4c1aa828f0046299274cc93717863a62011d1f504ca0e84122824d004611dc00b51f59602249c74cd1f514d5008e0118a2f1ab62ab2011ce4d1242249c5b28b9911de22343c98a670b823a64309866d0852225c449888307f2226c7d1896b09ce008c0aa8c849bdb13442a3813d254e4bbc6f68016a5bf17dc92d80a108de02b41ef84d10a8e058403b92a90c9217fc2a483c724e64b7c98486df14be4c5c65a8aa6a62f4c5c69f88e2a62f4c4c5ee8cb514f54c4e65a8aaca613028423780ad09a2151c0b08077027a0ed42a492a725de005c126829d051e07a41aa8793126e23945e191f5263e2a9a977c4b125694a9e39d82ab254d4b7e23780770c924b263de82b722724b061cd8397031e0cfa95fd271059e09f46ab52bd8b722f6a08ad2a904aa14d421f81151f9e4afc1a752b3849a4a9a958c043007e1422952c547022a3f3c16b924aa5470adc89c828ea51b18f41f352818c8e0f9a93cc27f0d1149a689c834e989f1ebc627523987361dec1ca40ad815a068e93b80a0815b068c31e85f7015a0284297933a8e730a6414b9064836304441ca41a3814215740d8856b014215241e38577015a068c93c8cb50b172a1466f8a8683470f1c05085490aee02b40d888152506028405681b10346157c2bd8738815b0284237855f00ee068c91382ab0b16162405641b18346310455f41a398ca028208ac2d504a20d4a050c115003613441db83b9034606c4050853ea0fb1c140474db18f6e4c520d8c7a30f3a15147899239068a41f2050cdb1014215ac08a83b7077206c4895526386560bea926c7d720c948a62c08583002d489e2bc857b002d4826167875ca3f3493453351e7859e0d841958e909b63045426883b71e2615e400b83b90362068c2bb8545026e02846d88e56a36b46d46c08a40a3b30a541498ee69b6315ac6d88645260d46d66c08e8d14553a461a58291072d36c6680801d003636c41678361194a0d2c13e81e09b630ee468092230f7615ac6d8875f0eba0b0c1a28e910efe164c1cc4e9187ce1eec1e391b50f0a063c1888e9120ae16ec7de8cdf2419415e53b8a2b150a290482b8a129b63194c680c5ff07ba0d7e89c835f00ed268e158839a87cb0d14951828e8143068c3db879d022a068c05083b709a215ec32389a30a89028608a857b0af2005c0d187b7076e13442a2813707ca0ee497486410c8e35d42bb864d0ad600741e38db10b2e0f9c03a8d01032202841678331131e031452f84b909c6228c60e87ff06163a82050c38701420d2a680c7b705623402050cd7505862f8453191f914be028446a51d78eaa0d2a6d8c3b709a21514320857b0f6e191c2b583b9245616d43ba875d068a36c479551d584e233fa868c51121a2141a8e8d07d2591068e0d18115076e134429f516b94ee28ac5c58a12a27744ec2d651318d2e2952868c51501f5432e556931b154d38560629256977b12e454441a3822a068c26883b7077206c42a2801b1c2a2ef403983e69b631ef42bc839b0562005a5dec56b225618ec96b42c18efa2a220d1c2c1022a0ee41db81b109a2151409b8bbd1b621e8c1b38347068a0d541e389eb0036039478985790aee005c2b5864f0cb207dc4f5879d0eba16442cc861f053a08dc0d14db18a5a0b02617cc2f14ed2ef61ee91310f450cf6077898a858304541db83b9036213442a28f130ad60b0419e8bbd0719355e859834a977b04dc39c8579002e0ee42688bbd068a0d1c32c875d03ee0ab430f829c977b0f1c09b87390af2005c2b58db100ee113432c82ad0aee2ef486583271aad432e8eb92230ed22484493891f179e2d945cc888d183a47543c887a9176612e44cf8af91dc23e8c7a990ca9b6336c4126835f1d1f4a8c1a54e578ad60e326d8c2b30af2005c1af82331aaf36c41cb47398bfe0f7439c8076977b3a3c55647398ad60e3495883e186c60d7a1c6ca6719be29a21afc24d26250cf6160864f022a0edc1dc81b105821c042688545026e3c4c1ee86570af201dc00b82a70c460d149a98650858304541db83b9036213447898545071a0f8416087390e460edc2688545068e0d1478983b90af22ef400b42c187c2190c31d87390e4604dc1dc83b5003a006c1e3833d05b60b3c1a583e700ea11340f08261052e) (ReplayFast.packedGroup 6 0x32721afc5ab072216b2115c96f06be077a056c22b015a173c32480a11dfe182c0ee856b0b9e4b3409b836b1781143e194850e9dff173c4c98c410d0508ae05685cf09b6132432480a104563b0409e8eff059e182c0ee81d51f36132c87e85469dff173c26484db1d82182c09e896f15ae3bfc31b81de9dff0a240e9835105ae2472760c0131dfd08ae05685cf0c920284115860b03ba075416790391d823e6e7cd84d109a6020a7cdc765172d3b062e784db09921c2c73880170026461446488d3123200cc1f987691242249c5b2888d1dd234bc7cd86df1eb21a048e587cf185e14f41b588a11d82107402390870316037c0b75039899634ba3fbc4b9115d08ae05685cf09b6132432480a10456173c3b487f70c153e6e49388a5960222923fbc927160225bc56b86830d121b7c7cd87f7027a3f763ad83528fef25bc3fb8f9b9ce20054009918511a624641f988a489b71bdc26d4d2fa2b230be2ad929684571da44908bd9045628fc3248a290642173c050860b036a25bc1628683157a1c945328a1117131454874422b8ed224845ec85cf0c920284305822b1c6606d44b78a370d061a2483782c50e4a10e41aa8abd14ba28245c48e9921d1200600b8fad2071132621f86f50d0108ae26585cf0c1625bc341868909321bdc21c80910fee13241158f008fef04f41af90fc845725bc0da91b3002a14240f681df0a2a2e2c9648a06815b02b42b586490fee30bc8f882cf05b615ac2bc857b045627b44da8aa914ea2a8c54191f31ce212e4490891f15f22d945cc8c1d18d21ea47508adb100234bc0818f9b0aae39b434f879106aa29943de83291d213e6e677879302aa029406b4d2f950612e49814c2f8fee02b42b58b5484571da4493891f160230743d48c010dd627c44bc8a77150a28ac79683f30456322a5aad0cb0ed2248448f8b65173230745aa87a9185e2aa453a8a3f15061bb425c8c691a5e155c7368f4386ae3d0a697ccef0f2603545ebc3571cd92d5660e87a90dd630ba3fbc577015908ae3a484c504550a963f7884d054907ae0dc82c703d61fda461c43b002d02b60568ae50c922d544619349096612c41e0813700ee4b240ee8ca491872d540568ae50c92028426592030a8204dc09e8b8911860b3c5eb8d2f1949230e9018091099615044618eeb0a21230e3a887550c1606d44618aa7145e29ec5228a171adb0c4c16281ed17592e2628a818f2275230e3de8e4d124e2c049328e4d124e2c0449088ef173225bc0da84cb0a8204f4901842109d214741a58355051244e43c881df08c210c40d285b1002a063c1c7829d0dbe1ea4461906f147d230e4618a2b03da45aa461c5c1193e2d7c336869f090e3f2c2ba88c310952d560568ae50c9202845c48b5501660b3c0508cfd0eba182c26881d5125933f62e885d312592d5657287510ea61d54305853f0a8204dc40a81dd03aa01dc21a8b54971302b457286490142132c9018541012204dc09e8b89059e2f5c28881a30eb92f5e3a8860b036a07740ea8077086210d4042891d2562244448c88d30a2a07b45c59086971302b42658541027a04dc901809115ca192405090d10ea21d54305881592de0d2c2ffc289070d0a9e09f8acc815b156c2af80770c9202b496482cf03ba329409f8fce815b0284324855b0abe01dc2a480ad016642cc16781dd216a0c043058311018a17442e98bc1027e29ac67e892e8167297c53391f51ada478c53240ad814219242ad855f00ee02b426582a721660b3c0ee875d060217442e980b30a2202445eb8042854f0284324855b0abe01dc05682a707d2299c8fa8b5f14c917de2658547027e0944126804307fe0502153c4cb0ab6157c03b86490142141c2888515054e1d643058eeb12de0d7e144834e854f3bac7e741a38ba2174c01f40ad8ea21d5430581dd12de0a241a540a1814211bc011928d015905062688017027a151a056c0a10aba068c011863b0c7e17fc2fb80ad014211bc2a483c724b60f7c00d84d1076a151c0b082a7211e0504947876317110a9e03b84d10a8e006c954813d04fe49cc40a8f9b194a39344908b99054e348c1af4f9b8ed224845cc873684ff4ab428a893e8047028423783e701421574011413b811605cc8894023814211bc0568023027613441db83b504fe4a0427e801b0bee15242a38161028201dc045817126723e6c3dd91130efe0e64142839c9f37296c68092948ee71dd43b9911284ff02842ae827e9d33157c2cf859d1f3601da6edca2315062a140f6920e84ff008c09d83b709a202b42a3801b014205840a0808b076a17fc2fb8549078e09fc32b93391bb64a0c9504ddb88de05840a0817100ee423c28485110a2a16743aa90bb14920acc1cd925706aa4b1c90f427f804604ec1db84d1015a151c00d80a102c205040b8846f00ee0ed42ff8e991bb62afc56b872704fe0e6c5244e998a8e05840a08089011615241e38709251e11bc0b08077211e14242ce859b1f2e29225a2c75b0a663f3a1afcab1241a30a2153d3131509008e01185ff0bee02b4050846f078e0a9c3258f3124b6006c26883b50a8e058409e807725523b742ae816100360394380807700a2152427e91c71d3244e41af80170942128c2cd85a3023e48e47ee829f168a435495c8716a1ab241c4828d5f1732348c9294edda1660b3c9924e998e02))) (q (q (ReplayFast.packedGroup 6 0x1b943b48927123e24245808c1d0e1e1ea425285a90ff1260e3b48a5514b6295c3488a53149627544ae92b91242249c5cc89091602348c6e48f190e222d7c983855704e23efa11ac0b3258e264c5258a5314ae28cc37283170ed6249c48f8b01183a16a411a8a4c8b530fcc5ab807e846b13a40598a531326295c3728a33062e1dac524892712121ea44ea899d1a06147411a868d16661fe211ac993062e1dac4908bd90cae173c05980231306316430581b5039e08d4118906f05d62af44688355018a281407a8397072a16a40914d038166264c28e8d029d570c5c51b4d03a57226744ea8a5b1496294c52b8a551466420434883171f9a1ea425287f8932702cc52c80231326340c35985cf0c16077405981d50c92441421c8077088206d45258a53143a23444a284d305a604d406e81ed0ed61d7406189270eca2eac07a8217008e28124c9c0b313262962685c7cf1142342a4c9c0b31a061acc32480231325350e2e28fe495f70c841928a029327294c9638e331c9a24845ec92fd123e2b444938b010b9e26744ea8a1d146607b41878afb0dbe264c3414afb8f52185479f86191f6a170c3e280a515f60baa685c41b083a11542554d0381661924967494586362872011c5fb004517d61aa9010816702b42fa8fe70d7e1af40598137128a44e46178d030cf249a2681cdcb0a892d568ac85430eb619e41a84945985e1efc09b89450cf210fc25a87370ad604dc8ac875b06a22bfe0b285b0928b150c400c56b0e6f3adc3d445f58bea02cc05685fd0cae36a439b86d908ce11cc2368a6b0e02395c79e85430a7e04f426884cb0816128499e93428e6f0b3c1b486748e470d8c33ac281069517d605993210166195c38080ad0bfa17d436c846708e611b479e85430a7e04f426884cb081612849a345f5816619d4056868d00ea0d8c14085f5148a0b145538aad15622ad44fc89810e46152455385c115621b8453d9269069604f43ad853f08420244332873711e22a244728e0a8e4717043708d230f523fcc49b8939097a12fc4728909193e2ccc57f45f5816602b434685f5130a27f45548aaf148e2acc95c8317058a3f343b487a9227a11f4493912516022b722fac0ad050219d405985fd0bea1a3432b83630a5e0994101872310021da44938b0124264cdc16292b91242249c5cc8bd912122c043c8878f242640e40ac8555062e3d8438892fd0fc92006265853f0a82024409e873786961d5428885070a2a02f2391c549190519d605680b30d1a395c5368a6b156e19d43b584cb124e2c048fc46758cea1cdc2a4853f08422adc3b5892111de4ae453390eb14c919d649b8bc325ca29aa059c0ad0bfa1acc32486c90d8e1b54396872f026e02cc33a8acd0ad615dc5aa4675826e30bc2a084cb167102ce838872f0e5a02cc16792712516058c2d840b3826e30bc2a084cb0165074e2228f3c83470f14042411594fa0fcc54540ad814202b40d185cf0c16074c33a8723130604545748f0f06e201dc21c8f3d267d04562e78289022a3c3a391c5cf0c921c8c4b786828ceb4a7c3ce42c186de2ba20d1c675015a0b040d18ab1155a446c2ae8f7b15c9068e1608675015a157495c8d030ba61744943856b03450b0633a92b9015a02843058d0b154e2ab42e08801039e076453d8ae90f3a1e8c1b88077128a2474572856b0aee0b02685c0ad0142182c0e981b50cea4ae440081cf03b22ba43ce87a306aa0dc403b894523c6340e5cf8ae4928b13448ae84350b2a3eba400c6570ceb14b4056452f85ae19d20e9c9eb03ba2ba2056c0a1015a20042e781d3128a14ba4c1c4d11a1514be2978982988f42cc1a641d38b9e0b547af8c470872074c03b81370c6d260e4c184d109a624724c1cd0b236624724a2c8010b9e02b40508d031002173c0568d430a5f260c99c84410a7614dc29784390c6e25148ee4d439002173c05680a11d56435426884d3267e14f431b84d109a64cfc29e875b036a245c6a1834ca1ab028405688011d56173c68591b3267e435421c825d03a645648418076a3670b5c7cd50d58142342c04380850e0e1a0c77fc2551a5d342e22083c50d02127499c4c479ebe09740d9843f0d060a6c3834801815a20046859321059e43541678c469a172004050860b015a342a400c0ad10024c843ac8eff21ab3e6c88d4eff8eb2311e7cd81a38ba617443ab87510346021c488891b0086020c0428919003e14448d94801815a4c8477f80ad0142311c3ad82d505ae182c0ec82310442200448e8c2f22b920063ad8801219730bc2a0480185ae0b543aa875b0e0204dc09e834900ee0a7486a8800988f3bfc0508c472196182c0e78c2f15ca24748b5c4d122bb150429f8137086a01da623ceff015a1c0405090cb193a06d40e78231044245741a9834b053a04fc09b813d06aa01dc8f184d122d6311a8f1d06f122d457613092330eba3e6c8ae91cb8a82151c23290aaa2bb0984919915c90032464043801f1222246c40091b3a10246128b5c4350a7e152498c515d826e01dc130808521ab10d4868cc2f0a7d343e5578d0f1565432e77f80a103b2182a623caa9155e2acc53e9047124a420421d8c471515423e2a484210a7d40e64fa897d14f22a94555801f0b82327c5af83a112e60fc457f4f9b827e2b947e78c2e9dff02b432b4c9d8142182a1c8c3631b6e) (ReplayFast.packedGroup 6 0x47946ba872d11ee29d45518697192123de6ba851d0f52300436f86eb13e226e44bc8a770ed224845e783b319262904901868d14ce0ae48cd846124351cb62a491e50e5a29d455188a707ae4802396c5491aea1ea4375876912424acc53390f7185d1ac604c809313c20fcc20e447f87e638aa216d139250d0a9e32d8607015a147423f8981138227e45538a9f14f62ad460082a7148a0ecc45887a90dbe296453d8b5315122e9c2bb872d1f350ece1eb85b9179e2e6459390eb1f1e32640de8c850fce224c73a842d117a0b243e483ed07650a9e52c8a7b054e22c43d486df252e1adc7cd8b53174e2a22153ca7b0b720f5c5e785eb0d1a1ea436f8f9b054e29aa23fc65b0c0e02b494f870b139e11fc3588a510cb611fc52d8a4b0b720f5c6698769004e2484493891f179e2d945cc8e7b111a2c046498fa3243e1ab49648a3288ff27b44ba8a7515322aa451f87691242249c5e78b65173222347c78c990f5223d464288fd0de2122423f90f091eb32f43a48c688d631ac45398aa10ed2248448f8b99183a1ea436f8e2f16a62a045d388ff0bb611044c38e1f0d021a2c09b825b24522d52358c65b04061c2c2dc90e3130a27144fe8a7d187e291c1eb8cd3038a06f447b845f0d6223d447c8e75255d438e2dc891d0ed22484493891f111a2c0460087a923f2487c36f8bcf17f639ec5cc8b650b720f5c6698c931f4609dc34692c9146a0ae489c87bd24362ffc1cd84b104b6438a964cc99037a321473a87ff24970b8427151f9946e27744d28965173239ec7c78c9915c1273e4e7929f123a466c52450f7856a43da8cdc2b9064e1ef48ad8396a1ef0c9c1b987bd072d273e94b891d8d6e02849254607815a14743038a7b123a273a6bccd2915863e3a4e7caa7155a1bac54f8ab50d2e27e44e083d71ad642fc964491d8c0e2964303856b123a1cb6396872f0d7235e46f2491d939e2adc050924b185e01dc57281370c6e24724e7cab7253e0ad44e7836314d5331e27384df01aa331a86ac6b92335273e12a852f139e2472303c607015a147486a89e913622a648fb8a7315361da44938b0116be2f749644c3f987e43da86ac607015a35d43b48921124e43545e78b01130a27144fe8aa9155e29f487b8c9f16be334c1eb86990d364b3286ac921179e47e434b90911926277486a8a74a3f324845e7851d13e22a8c53b8cd323f2324a966c1951f7e3ed476992f2a593121c3fc52b3979e2d945cc88a70f2629dc5208b2707ae0b9427352a7810e11126bccc2f0b5616c40c5815b1af2146a303c607015a29443038a5b0ed2181c95352afa5e61faa4efc1b513bd4a9e4908bcf0a3a292c4ea8a5307ae16e42c3907b23f309dc8fc49cf8396094c14748f7930a27145548a7d148e16e41eb8cd30ed230a40de8921124e12fc25e87c91cea2d944e7888d11ee1f7427386b101a64aba952c049083d407e199901e8c0f15ac05686070d1a1ae46f281370ed224845e78b9916aa43dc5504b558d1a1e3c3c8854906aa2d5287bcaa921ee29f2751c137185e2bfc5aa4607815a181c94f856b01423a8c3b4515d88723d7a751c92117322a8455b924b1d4630bc03b8ae5026e18dc47f4ea3956e0954751915d0a922b942a091e111fe04f4964515d8f26298c1aa92a30a5e072c47f4ea38eb61d5c344853d06a52ade2ed84410992136c0a04917826e151a303c0a10ad64a7c92589170c0e30bc03b82f515ca04dc31b89108c0f29d455483d72496095415a8ad70c0e2b9448881cb25462992303c25515ae1da44908b650a92137c3a48606922f0284925856b253e16e49528ab7185e01dc17a8ae522b204dc25b84cb0ed22484493891f179e2d945cc8b0117f6487c31b8917119224944978f8f1cf62be48ae4ab78b72492c2b58255056a2b5c95392b315ca24b42ee81cb05aa3a8c0d986df03d22adc65052c98bba136c00a52b384aa2b5c2a492b2a54f44e495352b38c0e29b2298c7570a624aa2957c04908b2107a303c607254f0a3c29781b50396334c48c52a581424a5c925c4b32495466e1b482b504aa075c1474f9b9c5e24742ed919a974f04fc16b8f9b174e0d4c2c1825b002538be2ee82d51c5d4a867af8dad087244e294fc0ad0ca94a5e16790b3250d3c060098f00a51f3f6c3d1528d8dee0ac486c839aa50f0d341a5813724e526362ed898ca507117c2f5527384aa01da929c68d0bd9492e35b8439246b156c23a4e7b97322f3c3558e7b20f5487e01d80390c2d47e62dc8921179e43ac4938b0117f62e645b287a7013a184c01c848722ba1fe28fac55d0f6202028f9c45d0f1d478e40c87c3025a148a64cc359193127be13e89eea3bb0fa40748508a2bb2b1c56f911b8aae267c3c950eb87b21aac2f54e619cc240fa86ac921124e2f3c5cc8b010746384c4538cb716be09d422d81591f7d423e1b387a4a10305c481cc15b03213f9616288bc9cdf1bbc7374faf83860e8a681c7db144d314e4778b99114e423c58940b386222d5c71440ad815a02cc52487b518a508d6045857b078102b605980ad174a0dc42b18137046a1aec983856b194f372c2a0423581661b142ae8ca6816708d40598a5898b317f435e90ae96af037c18149938b86184a4c1cb33090e241c4728b5e846b08d405989930046147432b81db1306173c305868d133a27545258a5314ae)) (q (ReplayFast.packedGroup 6 0x3bc40788631162041c4c584f51dde1fbc0f683f300994e669cc93a0a74b14649cf53a38a320cc43c450398b6240e42a153a18b9e1acc78fc6030c0a496c78f539f86721e229cec7530ea215042a38c2f24b61b24301539b8b9e1acc301860524b607740ea9104a733173c35986030c0a496c0ec81cf22094e5e92d8602921f1f64487539583aa2c7a9c9d25b271b4ba47a68688a433296c9c692189ca71eec28c8e52a71b0ecc9c68a4906560cd419b8b9514a248145198a1d140a4e245255391950628fc5148a1109724e2453a538f8e8e1d1435c8708a71b1edc1d987890a2614640278a5314a228145269205149616e41f98a4914a64e1c50e938b81de07b47f05389863e414a890c2b90482090c0d2912103ca0e7c1458dc6a70f0ae41208243034a080414d87450b4e0e7298fc315140d0e0e9b282fd05fe0e0c98f5385851201da9b2c0b502ba038257ec2c30e9a2bf417e4ead94ba3ab450353158b720f5c96650b7947e28f451c90b7146d479651e868f14812bfe145879e876702b41d98aff0f5a157467191e50f3a1aec5d2915182be05941e08543091a16c257fc0ad076645443d6855d19c61e7457f828d19de362c1c086d71d53057c0b285430b6210fc25a4cef99c615747548b77161a11b498a8ceea59b3e1426f4aeb87ae2baa8a8c3b3015a43de3d6855d19c61e747ed846708da4c5496650e3865e4e0c62787af1086438c87b915115d2306c08b911098134e0c62787af06563aa41bb884322a22ba4604828b22224d9417d53838f560df4574914aa6cb02dc07043b38766294a998d35d1442288c9bf8a2a87670ecc88680ac876702b4998864b00a20ecc9b2938114914d9652b8a4b0dca4d929c0c7bb0a32063c19b91130116431a9bfc5c11de14df6486841c9de33bc45ed51ed9f3613ac53c91ed1ad54dee1eb8fbca17f26144fe8ab3154229f454590bf26f31b9455953778dca2a729bac519024216943c253738f760e5a6a6cd4d14794dc623986dca6df0aa414e4c638ba6318a920c01524814db68ad90d9073130366068612a6d716ac9b4c48d26cf118425a5365949a481450e8a0507e607b446d8d3b9a7618626a2c2d11a8946fe198851901be062c8df536381fe030a998c0ad221a4cc29a7c283050a0c02998d33115162a841d98ab313fa261428e86e514fa42fe25c83d7257a42fc47186a50d464d3a998c3b31c214a9600992a49c234cc452b43b394a6296c056864714a238441d98a48a6c321e441543b38b7202b4886891d0cb6193428e895d13aa293450e9205133a292c1f98ee926c228cc1d988e319994d86195915b13bd4c763db8337031e146498e85b2a6bf1ffc46a8b2693bf0f5c5fe82c30ffe23544518b2713be138a5fec3d705fa0bec06281b517f94d7625c8a22a6b72b0c6c0535991c6356a9a7cb65269e33da9abc3d723fd4d5600d80fa9c2302b43268647221a38445418a6f15162a14540935307ae4d547094e1194a635d490e8a4b14b62f6c4718bcf1c220f5c528534fa69e138a9aac8d51656376a886c7610a26132c5ea8507012244329a9c6eb15094d4614182890735479636791e4a69f055c327534d8966456a9a3c31314894d0e7788ccca21b14fc8868546a6830764147533b91ca186274fce9f15114cde51a8abd140d4cd624c8444a6434814270531f85124c6e0af8076a507116c9415317947a16e451f5313893a12641e2808699673f9c338855f0262150a05dc0bb1966151c23285408bf31d642fc82fa9c2f170470b530993aa40ea972c43f130d4b7e84d878e9ffb004c00a8ffd11fd4b5e19381cd060549f6193927ca59f0acc1ca52cd80e611cc67752bb8b6205c40ad92baa59311942a352b3886214fa264cde509914abe4f686b113b94a9600a801711fd4a7e0c685b0a5370954921c6830eb20d4a914c75505f948063aa80df24852636268898ca3f303d401f51f5959e158c57387a09b231ed46c851f184aa14ba8f5c297035608028f2c5610f3943de193837715d2075c15982a705f60b441008297072e1e5c14750e3864e0ddc574856303ae4a6a462c4a30b59193e03188c50ab109b612e81b2815b09b4056864ea1b3058c0b282fc9f372a1c2758a8a9cfb1ecc3d2839f03122fda71ac2d506a12bfe3978aff17ed379e16285b903860c4c6ad8b5511c5363e1b19139185e379a65cc431197211d2679c2b10dee4362677c53f19e6150a65cc71b094132460628cee987f09341a54c2191da2352127cde50dee093a5d3d13907352d565e78bd91cfa22f247ec01901c1181e64780d318422482153c32703ae08e2136c2a704da3154535426d8c0e0a9c136852d25ad09b630382a7015a157447e8769153629cc8fb8a9913d235d428e8921124e23bc5808c9f16be47f4692848707da3ed42658847112a14fc65784211f9609b433248fd91fa181c05682a70aba35d43b48921179e32e464948fd94960a9c2ae88fc939f0f5c7d148fd8f62427a47cc7df25491cb61708c388c0f47d4153c607054e47c40568607054e1cb49a891eb1aea23f44f689b512ea29d4551876912422f3c5cc8cbd11f2229c65b81591c6923f647e8c01229e0fcc6c787691242249c48f8bcf111a2c0460e8bfb0d622fac7968b0291fb349453b472d854e181c94f80ad0e5923e63568ceb11ef09d43c8472da3d6) (ReplayFast.packedGroup 6 0x40449685d1087610d48b5875d096a329c167864b202e36ec02881910a32048c3bd85aa8a63173c8e5855f185e3f9c29892a904aa350421f85350882490c8d980850e0d472e2e78ae505ea01f48e581370a7a3f9c99f51cb80fa1d6c8ae82f507be150c2e78637252e3f3c1a9867915d901f617a8ae50b9e47842a091591a822e5c1a486bf00f9169609e85a50ea6472a653c6090516180a2d2c2c1027a14742d290bf1bb226ec68092310f1e0d542a48ca6a17f42fc55445a5a53616946ec813d236603f40bd859f2212150411a925b086a1d6c233808306a6069c8514dd999fa04f48d98637010533f6044808b2759169694d813d236633f407e817b030216943ad84d106a63f3c0418c2f00ee069c88484671bb116962a0875d0b4a0b3c00753ff81fa05ea9d3c13d2212150411a925b0eae4e9a94dc519030a4a6c28c808b030a444c09e91b302f633f49ff875b1f9e30bc11485ad08c208d29ffc51927fa01442a085470eba35042af925b059e0394732877b024d4ff619c8e06a537022c0448707027a457425a85ad0abe30bc7f3929a85831eb42ae8ce3058235541b8913308da2c342d885ab221214640c853fb85361a2a667c2d7027e030c1a68169199d345e68b8b5ea7f325e44dc89f115c14fde4b889b113d22b829fac4730db14fce021803f0a214fc652382c5148e336450c4da3866a1ee46d1479b8f5e1e6c6aa4ed995523b6455053ef8c9a36aa8a8c2cf264a04dc1a64d418ba635021e1c7470e7a0a5415d43bf87860efc8a853ed8e9a4e225f0caa114fa0f5c5f053eb8d2e29028a8c4cb22a2151a9f4c2af04813ab67568a629e2f0b5478b4c17982e327a9f3c0d302154f7626585070a1602449ee4dab867236aa9b6c64b065e4db2853c547214e15029f2ca65146a287c6f38a66a3cb479452153e383b218329f0c04701a621829efc16901cd4f767758546a7b70a240f353d98996141c048853ea7af0a341c34b0f851a2c3a9eac47107cd47d68fa82c09a27173c68993cd0a894ed69da92a8a7a71d4c3c14f2f9e5e1e4a9e8cf8519294f3e4f7834aa53b16e45fe515da2ba4a729e6c1371fcd4a762e786bd08724a7491b9338a2bb1af48ae53cb859a1f2260fc4b9183d4f264f781e1051214ba587c6dd26e22c3a6a4c68d1a914f1603993c4a78f181430484711dba4f1603886d8a78701c40ee8b20a7830b3c85993bf85fa4ef69b28bc0a53b173c35e843925d24ce4689929d085e151c09f933ea777192c1979114a7730b3c85990b505fa077406f8076a76f182c0508604a76b14d41a749939f9e09821fac3f513254ece078898aa763191c79153af807600dc01c8fe085831e74160879ea1bf28fc51e90df148d4eb6220814098231ea436f8e2e922f176c60844c9887e245c264539b8882097404150e3809a15e419587bb0c8e1e249cd85930b1e438c9d5c2b10739438e38490e2a7533e6c5404cf385621bdc679839f22b624746e25399a2b60e7a9c9c519218d4e0e3258fc8a5ab4b54531536d83b642c4985c243047e0a4c1004f238b9e3c8a871c6470f720cac59d873d0eaa1b1c9b686d498134a6476690e3181148f691e8a1ea5471ef415886b30dee1cfa8bfd17f0ad60b6c9858a530b721704951530ba616294a98ec64d273d4c2e8bf856b149a0b6c52583f3258e45a2984c33b0f114bee0778a08a57f394c0c783370a32193402890c6a2430cd4890904ca4b30abc92c52a394a22954951864727314a8e5f18a56a4c3004c00b801512310b6600d801d05b14966326873e99f7130c1fa8cfaa2ff013452c515f91e61ff28a5c0d509c109fe266827e8fc70b5c3f14dbd8ec645fa3cdc79b1b79443e1ba910e98db12ec8af45238592148a1bec7b106fa36348a549438f6a250c6368b76929f42444a751218f7a4482751c0711d4548662659258a3ff17848ff4bad863e2eb28dcc95d2611460e98e8e529b1f1ef46c742a5812e0a92803c027200d09fe201827e8fc71d643f1439185aa0e4274cc55b1d31400600b9000a2ff3eb48c1516582d645fa3cdc79b22c9446603a9118a21f01c48874ffd802e3ff2679c59919e532ce2bd8cb2816702cc71951a580ea4a8a8b8c075257d45463b09260a21b00748d24523897e148a127c071049d0a9e15982a683d717140f550ff8ea246e25dcc321177138862ee8e20a1f31d5c97d50f785a245c2850c08d21fd40fe227903e9ea31ed47a8507f868a4c2a768c2cf21f105c60b890a09d530edc83f4065851a01921c0c6bb1da102063738ac6809b013404083811d9a1eb42ae90f719c61e746c58ea9159d432e9c9860499df35d445e4c558eae134458f4381809a1eb4026855d21ee338c3ce828d19de362c8a88380810301343d58c550aba020262ac04d18aa4e0c3d5855d19c61e746c58bf702ca057c2d884b107810136886804c876742c40ed8243047e0ab4100404da4320ecc524804d06561eec7298b910ea21d4c3aa90cb22b6156c29f925b274f119c30150cb85f60bf40ee9365219542c60ea90b0a3c711bc301404d9492486452d8a4d009a0ecc72992c70a3a25744ea8a53133a28cc52b8a051496008607783150dca12e41f980211de2236c1ab83590b86171445888b923c62d946348c84809b0ecc9cc8a4d0766394c96389d514a626749028a3314aa281448980d3062a)))) (q (q (q (ReplayFast.packedGroup 6 0x163c188874505320d4c16189b394da26cc51c9199141526ce50387d51469003e15787b70c8e4e943a392590b1e0a64007875506a5162e35985cf09b50f0601086470f6e162c1e084b1236626cc55b858d0ab6157c61786d5262637e419d827b050a475c3c149b38962191c3db93a50b1a157c61786d5056a37e22c6c5b1210206442a081651b950f06010858b0b1a0f0455b89b31bbe34042ad855f185e34849894d018f6e2b94604915103aa07746804d4d95ca095c1268d01a2d60212604d0b306d612cc82e49b3956e191c29687b7067626cc3c14ab78c8e14b43db851927461e044d9c7510eaa4e7440ac137102a2c821e0c58d0c8e1edc9d2804f1bbe0abc5fc86510abe04dc1e04651855e191c36a807724b20764718823c8b1b1edc9d886b324b62adc63283df096616ac28c90388b17191c3db808b011204f49ce87811bb24e9c384855f0b361b5439e44f787720f7a154c0172621008e5458aa913fa271453e8aaf248a28c450c84b907e617040238b5f181a34f4474847d111e342a010c767004245fc5248a330046302403eca5114a6295c2758a5a80471d9c8bf8a4914660cac3dd804d0af615e42b58f3d009e35149b680230b1612e499540238b9e008c03e85cf07320e5c0c6829505223f9c341407d8e0e26cc1cb40238b9e456c1b984390d7a4412010c51d004615e42bd807d0f7600842c6855b0aba157c61782a92002004c82391851ce2194479e90a3262612e48aa42a985522e9a010c0230af215ec03e87bb081a15ac28e8d55004240048f390bf250e12e47bb8d0119ae22c45e78b6517b235345d782c501a61f5418a83c7117a0bac1aa85e709ee096c4c68dad0a5e23fa7bbc7bb1ca60cdc0c78519218e194c11b839c8043008c2b58021260d3cf67298337031e1464863864b00a1344e19b818f2725008603e87bb22ba44e401082cf1c120cac6d491e703ba45d417e807702c60e7a010c07d004245743aa842c804301f43dd8d5522ba44e42e780230ad614745d089a710d2344c29b84410eba350416182d71da2245448c8911125e21d401988c900422492689d15d2272173c2bc8f3d1a264ce407185391fce06340b749a78f760cdc7ca48018b9e09547f386888eef14647fd86530f010d7e3d691f480fb2004011c51d0582008c3dd807d06be488c6ba90bf25724a1c25c87770a92156c89c878f1fe624dc16188e522c60d2c32989ef23fa394c70491ed27211dde28e82c106be42fc03e80230eee1d4c2a08f7726ca269c1b0832b24513dde3dd818f0a3216ba3bbc51d05820d7c85f807d00461eec3bb8f770ca62e444d34f7780460d7c3bb851d058242fc03e8335134e0b3c1b093be934f4a1c25c8d752446269c54c8a3f14ea0b149bd49a7a50e340425c92b91aea488c8f69013275e29cc4b889e9153a0b1401047778f76394c28c8ffb0ca50d7e01187bb06be3ddc2ad8c2f214601449c089a70eed428e19a864b05660764729804f04851dde89c87550ea21eec8b18723069609ec4b793730eee18127bbc7530ea2150429f813724b637b43ba936a9bdb329c301846700ed2c6619b818f0a3204824d3c32b27810d7e58c8c2f0abe156c2a480230f762e8402882c100fa14748d9931306be4e044d392b91bda24dc47284b91bb537b692a878e934f0d7c4d392b922aa2a9453a8bd78d4e129c65f4b1995ca008c3dd8ba100fa1c041608b191a8214fc6f684210b6e174448d8925003e244446986e10d22356c7bb866496332b94028938101fa369428e84b70eb6428c8e5813726ca2f5c4d3844d16312f5e19590f6934f0d7c8aa8a83154a28a451f8a1115460c4c16280d30d2240944d3835917ad455695c91552027484c51b8a03147223a41f99012a2ab0b149989155150e2aac9bf8a78a2ab0b148118a8512f226e44f88a770042284a1afca47058a0d7a851c4d1096e455448d8919125e234c48a85c107e64e2a6f6cae51a821d742a0853f24d607f4167813d026e0d246f68077254e4dbc4614ded80ea119c576435f95522abc92285c11bd901f601182c100fa0d7c2ad9139185e47c46d68b4521450d7e160807d06be008a943d3a915050d7e57282f526660b5428e90bf085a4a846d6846d0d1a0d541b0835f0a3234047ec88d910b23534670c2c519c134065088a1509d6283a03ec0230f76173c8ae865105ea0f7c680843f096a16c42d5807d031a1dd4653807680fb19448ae807d0eb610b2680c2f515ca173c99f93cd0a8519468ae85cf0abe30bc7f38255255214d493440238582147496a82c100461d443a98755250e340429f842114da4ae45328a6914ce170434886650ca223c2680c5491a014c4e0ee8edca50f45748d99287252e4c4c4968637026e3f9c2ff8f30a627110417a8c2f00ca4aa2011c2c10a3a008c96ac531217d4a6e3508c7ca1474ccc2ed844105ea156c1f38997131a4c4c2064531a5aa2992011c0230a9214c41608d009bdb2a2c53e8d1789723bc2680cded14d916965328a6914ce048e68b8d228047048c268840b0eb62b9429887010b4a0b0449691cb026e14f4011834b04a2095c03b8015095a4ad2011c4d10eae0d5401183870bfe4f5c03a8f308047075462a802321461a345368d010f21472e2a18fcf06a6496c12b81a7002a428c21886d8824714c46a0926b0a8204dc29f8ae50b4a) (ReplayFast.packedGroup 6 0x1d6c0d184c91bb22ff20e9c0b901c214b43db8e53034646cc0e980fd1b4a2ff425887450e7a0adc61786db03fb45ac2188c3e83a7068c6ec8bfd096230f439e41a38af215ec5fe40e18f6e193489093a5009d02e63db86471ca6013c01193a1017212cc89c81a30e7e038415b896f03be0b541a541a3896644e436486d50e6a30bc0c6813720e605ba070c6471af613dc30240b98e8a1cf415b86c70daa30bc89c818d026e05bc2da8399046a038c88580b9199d008e3db8335270e4132007c0210f6e038404481a3059e003c37b8299069642cc259855b20e21632007c021001e0f040d180e10a5a023420680bf216612cc0fe856b1b0e02fc85984b3059e1edc9d18022817f0b3c5e0834b026e04fc4f793248047023420687b70e1619d43a2873d0ad60a44604834b06aa008c52e8a6307ae297c66080be834703841e080210a5a003c0d186df0dee2f8452e8a6314be299408d90c483472c442b580e1011a10341e080510042003c3db81a30b2e12cc2c4858f1b0e023498487810eaa36c44e3801b03a5271e4e3811f1b7603940b4834c9b631d543a8825b15c5068e588856b01c2023420680210a5a003c3db81a31b0f3cac40ac25b123a30249409243027e20520d1c7450e7a0a441558c091fc61b6c9eb846708e20d2c29787590eb60b540d14c098d6e37941f38137237a2052588c0e1011a10341e08021001e46cc0fe922b102a4f94531491191b223949ab91fc83fb02243db858d185e09341558743053a01946db81fc902b38bc4c680848ceb02243db8745055630bc2c640e18782003c01087b70cea038440a82cf12221c9433e91b30b1a156c2af90b3279e3b72488c021001e0f0440a867501c2244425984b10e5e377c85982cf027a30241a8855f185e27bc12a8d212649244616787b7162246cc488858d0e86156c2af8c2f05163b72588c7b7027a0b3c4888bc11f9e0d4c3a1836b185e2c448844c09827a2b9488482350a824e6c3ab8682902b0084296800f078219d407087b7102a1b7c392867d0b1a15245f08ddf0dea297453183d726ae235446e8b2b16e633dc6ed4815804214b400783c117c220546c382bb050e0a1413d8bff0236302240ac3c1027a205415d828504f60d3a6c3cd87094612c4952918524c239c478285b907ae0b148e04d878cea1edc3a1868d187a30222c6c58d0a3216aa604ca6514ce1bac6044d019bba2c4400e8015187f102c9774c3d9d46379240ac3c1001e00842968675236603843db813d1bb2297440a833b01fa05ec0c08fd10f0a169c2cf8db10e86119c11a48159bb204f428c8185227630bc7e782c31aea299453386eb1a2e297a33ac5790b1715ec6ef40e180421edc2c593a3059e0f04007852d2366244433a867d1bbe12c46fc86f50b1a3f8c61780e122e119d61678dc50e7e42cc94b86db1fc60a2c992458b878200843db881506761e0c3aa89110b1619f46ef84b11bf219d42c64ab795162a8453e8a4714622adc50c4c0994ca297c52e90c514c52ff68438f01254a46149308f05156f12e49c44815878200843db85190f021d5440a8911857609ec142834a902b1d542c5867d1bbe12c46fc85ab0ceb30bc03286748cfb022c6ec87088b17462c6e284b10cfa04f46ef43c180421edc32693a5009e0f042bc857b1bbe0abc2c5832f0f1209042c7829b0e89162e01087b70c9a4e941e085790af6377c027800f055e15ec2bc864d0a5a1edc40a87810b1e1d143a38e310b1608f416a828b03c92056157864d0eaa162c92c8dc5102a1d547e8835304b63f8a1e0c0210f6e19349d2804f07820abc488832f0482090c0f981d7236602144d9cc2f22d5244601083c1055e022404687b70c9a4e94027800f0a5a24443c08783062226cc09b9081156e37949eb8bfd1c621c7411e828b185d2ff63a2859b1a9a0d2c14e82c303d235d452f84b9117a218c18780ef140d2ade1578089011a1edc32693a5009e496437b8e310b1608f416181b51aea297c25c87ff10aa4cda4d9c9b313ee30bc0328b0893ef35347ee854093670abc32687b724b21d1c14c858b0b362c2c1a74911855e19343aa858b24b2371433e8815826e01dc9eb8c3e8cfb1d4c85585408b17022404682991c620d4c1a5823d026e17fa1e0c0210f6e19349d2800f07820b3c6c1832f0ea61e242c591b31b0e075c0e68c2f22d623fc4978919122230242dc84b917f9162e045813d0a8230bc2cd82b5271d0f0601087b70c9a4e94027852d0782377c258858d0abe30bc15a8df905020a2c9eb823d13ee0d2a1e0c021027a022c3db864d274a14b48d98dd901fa1c240bd81811fa21e042cf85a71b6208d4233873c801f00843db8647078215e42bd800f0cfa377c2c58815026e4d9436a917100ee12cc61e8bf8902b0b3c5e0835321660a445fc458b8c8e1edc19d858b0f0519f600783c10af615e42b580210c8e1edc28c93a30f024e842c582a88ca30074732458b8eaa1d4429688150eaa1d4c3a88fd106a6157c12b854524b63992007c3c10af615e401086470f6e4e94027936d1bbe0abc5fc86510abe04dc0078355069a1d5416b878101c6164c0b7400f804214b41e0856b0f6e191c9d2804f26da15ec2bc8ddf0b160abc5fc8651026e003c3468ab70eaa0d4c14b8241062226cc162867c956f15ac3db93a50a5a377c15787810f06)) (q (ReplayFast.packedGroup 6 0x8c16a801913ee3f5c585c0890e0a230a4fbc3551612132c1a4801d009a2c2c20382c1004618f43699223003206941448ee7185e1b7c4fb84a314da1e4449c89090e1e29a2585cb09009a1d7c2658349003a008c68b4b099b8e0d2256bc3a317c10d26011804d0ebe35ac1608023009a2b5c31e86d30c8a1d7c6608d2103c619dc1a489b307c20d8c92f813d1611266e8cb84fc86930b04026875f0046348433b8ad70c8a18f466081e30da6488c5858ca714da2c2409e834924be33f42a48c2f051e0a7c534878f1272242449b88d90e223acc8da83d7133533f68b5853f051e0eec8ec4b098ebe348433b85470a820eec6178b0920f92c2e160804d1982008c31e92230c8a0d5465383451616151c2a4842114da1e4c49b893911b223cc67e8dd994c62c4c5334ca7962a013256bc023058201343af8d4d15ae330469091970086333c1da83bb0ab6157c61781410a8e03946f38ca70da637643dd83e12272458c0f14dd985821b4c911804d0ebe18c414a8c2f049a15246a68cc11bb20d2c14782c3036a078c8e38e05009e09041888a6d1d1e1e3a74ccc9b146d3a3e49b8859266d381619c93749bb301343af80891bb1379e126808919821d7c14981f71cca1b4c0f1828f1bb341fc3ae4cfd9d6646d41eb8b1994f2266e3718a76804701344cd802295d3101c317499b9bb2271a011c04d15d2191431e8023077f134426980832466132c3ad8051125a10b4689807517fa07847044023809a2ba431e864505821d7c1df8d2f198201c40118de701ca266c67e86ff0c42463427e8b1917f9379e57291f1002601948254cfd93361bfc6ef499b933611044cb4ae9858201343af8d4d077e34bc67e91b315d233cc35f8441002e1bfc4cb4cfd809a1d7c6a68cfd247e020a690c13f1a422b926e5c0731c0936c621f8db09b8f0b548f7804c9b631bf458e4d87892a023a690d2c91a4135ae26884d30ced353626884d319e5345e2038ad69a03134c91f4cf38082010c31a4ccf8a7e150409e871b0776010a565c401159533061678b1499731e6c3d78ba2987f16946db913908ea124c247862e987b1ebc6aa4c1785aa47ba604c017002a4fca602c5d70bb24fca5f0ceb914ed2c461628a3c95d346cc6ec904b002e0054021893495af18d4317829b0e0927de026875f0fc619dc1f1875d11861c144fb8d4d21f204dc29e834b08ea4e124e3ce2f0dfe005249ad1951c45244631881f9035649fc89148c38ebe3b9c71181ab24fd20562b0913315d2158c567825527691c6e31a8e310c5d1636322875f080e24d42c6467d8c7a17343af93c703aa19da2fbc499092a18ba2d2c631093a18d22c6c407008218d2297c3bf08590f963db864d27490efe03a855b22b1013600787610aee144c02687bb1b864f72026c00f0aee01341df87610aee132c289850b09fa1edc3c0878527b20244323864d185e151c2fb93dd021e16cc258872f0e7621cc1f2875c877f003c2bb804d0582132c27e83e90a5e0efc9118531248a16321dfc00f0aee013426584fd0122151c09f87610a264f6461785f7058214bc1f48f1726660efc56b868b0d1a1b7c298858d94fa2aa46b58aa08a5f132c3b08577058213f41f4851327b202442a4855f185e20042d28a6c89ef4d941a844c98b82199a206c34d0a5e0b5404243c1a7be0d320e9d3c527ad008e2bd8dd880430b5c602400f8ece00843db800f22fe01345248a330ad615e42bd832b21c629345298a4b220629442dc8cf3243a1df2007c021001e008c167836106560bf43db832b06c22b341cc818f26c902e607780d3062a011c16281ed10c1008e010852d001e008c04492bf0172038455b81d30dbe1bdc6ba84c911864e449ab88d516562f6c6ed41d38042003c01180b901c2023404492bf0a5a2adc20682b10f6e074c40a83c10d1a16341cb83110b1219f427b891103d2091414e467da3ee1bac9c8458d8d1a0d542c644f7899235d427b88c32722305c9ab458d8b1a3f6227bcaa3150a431454d43c18562486c2599139174e06342cb85a300ee35344e341d385621edc6e2874522722e9c2d385970b461e046a691d681730ac43db864701722fe414c9139174e0d2c0c687550daa371c3c04023804214b400787b703a61b7c01180e100a22f841e081a30cfa2ff425884990dea13dc38d8727014248d489c9239072e063418880770b12271c12289119aea163426488f11222199a4e3ce8f234924466ba869711872a0454c8a3d097219d61628ef089ef008429681d3001e008c3db80e100a20f040d1867d17fa1bd46ba849909622f8436f81fd1bf21a3427b8397062216242c688f10cce09141a5875b0eaa14fc74c87808b1b24442644589a0ae2a6a264c4c9146d13de3db8d8f071601949a5878280471edc3238e53009e008c9d08709096215e424c81fd17f237e4205d139046b370436a41fd8f6e0adc61785b10a7e0e4c9e941d3804214b400787b70172038402881d3046a0f040d191b301fa36945fe84b108161a343988fe31a0207f489c834b072e0b0c16a83110efe021c2d588c30a924bbc85b83e91aea132427b8a81153247dc68b44f7a722415c3758d6a899329d453b8a731bce28820fec0750ab607f2205c4b10f6e49ec0508c2f22d616c4205818d197201da1e0d1830af6344a11ac0e1123a44e421689a70eb2) (ReplayFast.packedGroup 6 0x1d7c2bb87b70f0214640108da3167610340d14021809a1d7c01180e70c820b043db85790782004c010829118b90f0602680bf0bb2175c49640e781ce013405f85cd0bb21d643ab80230ad615dc3dd8ba300a2344c07f83e3027e4f240618e0907810f8e2e685d90bae3a7400f892f123223fc48a84b919ae3c2c64d40e7809a02fc2ea80e6817f02fc2bd8022877f022404182d70fc502fe026875f00460efc32080bf0f720f8a299cc6f00290f8e1af840d002a0f8a206c6fb056231746e28597174d0efe011857b017e008c1df840d0a72132c26984d10eb601343af85790f7614cc3e38ba30c7a48cc01e8d1317fa38241b089ef06a1103605f83bf004601346608ecd0ebe15dc2bc85330c8a18f420680510b17344c5fe45338af21c6c4e385790a660f8a1dfc0bf009a32e4011804d0ebe0efc3ad84d109a614e433b85790f8d0efe0268c17077d0f860fd9034877f01341df86450c7a33040f186d3017e008c3af85770af2497c1f0858b0cee101c57280208b1730bc05f804d0ebe008c2bc925f0f7615dc66083bf0c7a1b4c050864500a215ac2c583bb0a8a04dc03b84750b1e1e1468983110cfa337c2c4458b95ca0f1429d843524d10efe011804d0ebe0d7c92f81fd077e1d6c93343bf809a305c026875f00460d7c92f81fd00420a5438d80bf00860eec3dd83bf0736164c3c043bf809a1d7c05f91390ab615141a2875c817f008c2b5804d0ebe02fc320835f077e0b543eb8910877f013405f80230af61d7c320835f077e33cc00981fd00410efe3af864106be005c37d82950f6e0b043a2435f8936127c31740bf804601343af80bf1a020d7c00e82d523de369c29c87c7011218dc382840711850d7e026875f077e34042c584d106be19da2c5c04d0ebe0efc680858b027a020c07388151775162e1af804d0ebe34043ae86770f5a1574671913320fe10d42a243bf817e008c026875f0b161d6c26884cb0a720efc3e3808906a618dc0d5870520051f1e00a825706a50efe2c584d309a202fc026875f1a9a19dc322863d077d162e0268c17009a1f1c31e80bf0046039c2c5840da0961bfc12d868b0a761104587840c95cb0a5c14c8ee693271e3c469c6a114c51f8e4c983528f8f013405f80230ebe15ec38d83e30a66039a2cfc51927f914ce37f825b0d160084220804287c715ec913801319e50a5614a82930c610b062c785950f0107f614b82990c61039e72b8022817f008c026875f011a40d424d849f0c5e191405f8c370eb902fe3ad92370a721f1a011c04d0ebe008c3ab85d70bb217542e680e70c821edc3c085130a3207f46d18b3b017e3484042808317f907f62ea85d90bae1d5c05f83e281cf0b0402680230baa17342ec85d70eb21d5c3af81fd0f762e8c0738d211d3a30140428083003e249443a8033119223fc469918520d6314c48292611e5235a48128f190aae2b82073c04d0116266c043813f15ca4f242af8e0900a24e04073936283fb013401185d50bb2175c3ab81fd07c7348449641fd809a008c2ec85d7017f46cc0434023809a1d7c01180bf0c821edc37c84b10bee1d1439e8287185e16c42d585430a3207f484040bf809a008c2cf82c10fc6007465380bf07c618f46ae86d30a6519f65858a428a6719f45f29139199d0f8e00e804d0ebe16940d28c5507c61b4c2d281a50bee0e446178c3e817f329c3f1801d009a008c2cf82c10a66191431e8d5d0da619f45a28be5216602fa5f2c43117c92d1602680230fc6329c33e82c10b3e14cc31e86d3003a357432284cb05aa11dc5a28ccf27b606cc1a38543092a12647734ccf85aa0d2c1a68251026e14f45f28076968b0b5428e81ab1b6e0d4c09b8cce8cfb2d146174533994e132c3f182d5003a006402680230b3e0b043af851d0b4a17dc0fa81a503560d4c6db81370a6633f433e81d30c0933f623b86d307c6333c5f290b2999f0d549118a6d070e09945348ccf1d621e4449c88f3121224dc46c8dd91ec2155c2aa8a63212239848da4ccf94d2297c5318d6914b9329e6e387e296174834584ca9d142a28b49c48a7893ef0f5c5378c971411266e20284fc8fc70134011859f011a0b043af92370fc6266c31e86d301422b2c33b813f0a8e12646c3499ba46e0234026875f0b4a17dc29f85470ab630bc09f9139010e10041e283e7214633723f1c04d004648dc2cf82c10ebe266c31e86d301422b2c3f1875c93670f5c0e18a2093370b040268023246e02343af85a50bee14fc2a3855b185e04fc043899b08020f140fd83c70a9229b41f381d90c0a1a343c789371ae233dc52f459f9b6210fc37e92e5246e4342011c04d0ebe008c32089f70b3e007416a8c6f002a04f485384cb080e1f1c31a459f809a1d7c011864113ee35346908cf31366333c58481410776167a584c7b70c821d7c1558b0918b9167e026875f004619046a689f71a42333c4cd87b70c5e1c6c31a86fb027a1d7461b878107ca167c9ff4b098b361e024fbc6410ebe1bcc73f83491a5e26cc26584068693095435c8682804701340118349003a2c2426589f70f762e8c67e863d080e2c2c00a8fd723ce4f6c6534b0b85aa007400c8b0a99fb1d7c68b49f79612132c1a482d5003a008c026840713ee329c7eb8089027a1c141a881ab1dcd329e16a8be1834e0d2a4fbcb0909960d2400e804d080e))) (q (q (ReplayFast.packedGroup 6 0x2484741892b0eaa004c00a8017119221d40198caf0b922b1c3e280f111a21f8c0948522995f3a0c45e84c1195e2b1a741c4c30b8e22f2657c89511de22f465784c5033a1f12581c0f116063a0c30b51c182da15a28c1c46908de16c201fc0f701ea14cc01f51238ec614140bc871a99cb1d8467251078ebe17347279039a20e18d2813c74d06460ba27ecc7550ea20c9c88a47738ec2394c0c791831a26022c3b948fb8eaa311a0c8c5ab0b66059c0c8480580ca05b42ed860b08de0edc93c80768d5f2e645b284bb129a1e3c26f827902aa117464287cd00c6201443e88fb0d5e409c06b82df1fb2471445e5027800e02a481383da8d5f2d9425d84df08ba22ec1eb83c90d5e3f6406b80a9014e22f43308c6c9fb32d9426f845d1de647043e14f27800e029c6368f99090610aa70cc56f17c534fe0bc812495871e3c5618e8c99e73f0c7ec4cd59a7e22c2574c7c7125e17dc574492f8bb224bc5f68087224517c63ab84d109a633cc0fa8e5085f3175c1da8eba85e70df43af86410f6e33c4179801d0bae3aec1dd82f90de618c40fd81fd0d150be6320875f16760be426ac02114910be63af864118aa2cec17c8c550f6e19049d1875f16fa33c4179801d0bae3aec1f483a11676458c26a8a6314ba17c44588a5f11b63c942b78a0c8be30f5c5e78b6512e631a48d885570a9a26b44f28a2524d640242f844d594fa28645188a8b24b2011c46d8f2708350be681c8a6685e71d7c3208c550f6e33c459d8b7d19aa13543c182f305f227bc6abc34b149133562039173011a386226ac6410ebe1edc6788b7d27462cec73f84d51d761d6466a80211aae1be437d87e326ca4204180924300ca1c740bb85849aaf18cc0fd8293052e37146ab4cd586fa1d7c32087b719e2135475d87590b6e39fc5be8c5523de0d5418080c514a2292c52d8a55240a1a5c66a51ef98aa19043af8e7f14a2292c52d8a5523de1a5c1eb935a89ab19043af8b3b0bb218bc31a86f91c6213542bd8023149147be5288a5b196e295226ac6410ebe00641688b7d09aa47ba935ca8d152e1a5c54849b7936e29fa933c85d09c6496653e83d71541462e5468a91231629c2921c30124e20da4920c4b30785462e2dd8cd498ab17343208c5503aa007458f4e198df2462a62ac7b70b9a38643af864119e231541de8783076a315c1798b14a45715345364e198b9a19043af8cf305a64eec91587b718aa45cc2038c5d03f6169262ec29518b931562e68e1918a948fe3af8c550df233ea915c6410ebe2df290ec57f0a26142a909cd59021547d63268b62a3e307b41f886e70c31413e7e7904f069947b63c7879308a6052c894409b8d46026a8efc7a10d8636328ecc3ed07e22b228ebc317058a42728e5c7ad06df1e7c3ce836f1b19471675385c70d5d47066b082c70d5e46f62e488bca35b1d7c3228782a34317dc22251999d9e4fea8cac7590eb60f128bfc5b919d545de2758a92a2d72ac45538add1559458e25d84b914fd45768ad92cf00ed455610e8634a2a3456c8d08076a243006c080511786460b2406382ea95ab02a40aa8ad4a2170ddc3d7879ea21315947ed50f98a1603dc60450f795a6138a879c75f0b9a18f42d28cfc835b06b43aa875b0eb2169431886ff0ce23c4c00a50e38b9e3f9c30581dd03aa441423280769bdf17346f749af8d7226bc39f50c7850e0a341cd50bf83ba1812855c0172481429e5e98fcd08ba117c5bd50a58c7e3f22851c84b048d42665028ce1146532961b08ca504fa0d2a83fc69d0d3e1f9a48dc0170026005448d507d943e0c9450350458d4e4112839c68d126541762e691aca0af1d449db50398b76298a81ac64519e1404e9459324a0070eec203500190f213d27eec13d214d3f5e364874098ab173431d862e9813004c604425f887e1d443a992e50d16315400c825e9fa306ac0fd4f7f83da08627bbc5bb20653d9e18b8a429e7b16ec747c3171d1d38167028c849e1717644c7427d84fa098276ec1db065a0bea747c2c5224d32b601d8037195a26a2730c69505421c42702c7ef0f8603c47774de7807600dc67689a89a9b353452a4dd9818a255a6e3c5d903ea16926d8c3d71871369e53d83d7153d361e2e690f29ad729746aecc9b14c535365258c9b14a134864ea8ae09a2f2c84680c1d900ed071e41781c699fb17348014cfb8c7a173438d4ccf8baa191433b4c9d8972248448f88bd183a171479292f11d410e0635d8c9d0701330653c8c931539271e3d089c70f3932e64e88f5d1399329e032911697df2a845f78aa8867b2a2c50c8a4706460cf262ac08b087e429261fc317063a280a60bd06f148d301655785bb15412fb62eb85d901092f965208a431b92291a5ddca7d15162fb45504b938b8633ea5a2c2b503ae090a587c05102392c2e3b48b0720f5271e6c98f7e925f175c2ec80828bf717ec050492da3be2aca48cc68f1ece1da248ac5d71596005a488c1831a9d230e5568a9f0d2e2ad240ac1f7233d1f1e1dd89c28cfb0fcc0f6831901de2e4c66646778dfe42622c9c4070e3514e658f8e6503be01d41ef440d8dc62a146b48a7687c717dc1dd871a878345dc4c741a3a40a292c5288a5507ae4712073c6ff0d1502fe0218041010a33cc31985d50e09008602680bf0bae17642ea8021027a0efa010c04d01ce190405f85cd0046) (ReplayFast.packedGroup 6 0x3f9c32c45759bbe15d47aa891a90130bac173815504f241422bac013002e00546ef88d106ce15d44a192a48aeb00f478082a91d82004c00b801520c63c147248921179e16ec7ff8cf50d1a3fc485543f9808e342a0dbcddf07f2005400b8013036e3d5449243f9802e004c00a82a91d8200f478081b7124a418c78283210ede249c5808f56836f005c00a801311a20aa4760803d1e021da42ba8015002e004c4648875063606dc7c8830b193906de1548ec1007a3c043b4891f0aea30043d48017002a004c4648033158e07b418d8d2512362f8c85586df1606220c4048ad1124e2c045d5892116ca21d48c288cd0c2e25cc573874d1da612f418783f901e6011c5c58219036e0a92573c2a91d8200f478087691242005400b801303da249c580861710ea00cc45e8ae72031233643a80330b6e1d243a585c50b860d2418787c9014a217464388cf0a92132c2bb91588aeb2c0c00a801700260aa4760803d1e021da448f8ad1124e2c044908b65119221d401987a71e7e0c6c0f687db0e06252c3a585c30f9e0c3c3e488cd014a21742ba4b7f83da252a581c2a91d821da44938b01007a3c0400b80150026232401981ed12961fca573c3ed24c1252e60086ef090e1862473c7490f4e1f6a3f1c6bb0b9e3c82381c91f15a207b418d8927160218543a5830f0c323cfc978458f8c7e173431a456d91ce0dba278c017002a004c7828ed10fc6050c038836b1b6500f601e8dde87df117c642827716b90796260856f029a13c41d5842a817f09ec11e403d802a005c009926105523b0401e8e71017e42ac15c8203119221d43b48921179e2d945ec8ae7015a19244f388ff097616e464983d7117a2c9c8eb827709be4bcc165854b25e901fe56285491f3900f605f90ab0f7a0ae403f9185002a005c0098043007a3eb46b1864320ea1d8c3818935047a0c9c3ab85cd03ca3024145858f0e8d02fe03f918524c2005c00a80130e160fbc738876320d602fc31f88ff173e1d8c38582a91d82005c00a80131b7a4fcc38284b709963d544f383d71e12411a1f7c07f230a49841548ec10ed2249c580892117b22e64372860f0e16080c00b80150026232443a8be30ad64ac428a9087063a36bc468856d208e4ccc27590451b523c1416280cf157a3d241f7456d802e004c00a82a91d821da418e8927160224845ec8b65179e232443a90631e0a250c1628abd01a63fa447f81c51aa216e45f8815925063efa216c56d09820fcc58188ae80ff13a41548ec1002a005c00980431ac6498403f8b7f119e32bc4908bcf173237fc823842d0ad615cc4a5863f0b9a18cc31a86df0ea61d547ec8f0511a214bc276494b97b22e645b28bcf1296190c15c8ae692970aa47608ffd0f22005c00a801311fe007c69c8159097231a400b8015002623fc464887500663ff43c8894b1d7110b61548ec10026005400b88cf0086232443a80331ac61ea45fe86df12363a743198e230c8618fc3aa801f11fe3ff48128d390f2223445638159085a113456f8e0384ea3ae26ffc7b51c06440a657c2a90ed23b025fec015002e004c0218cdf1bfe190c8554b7f8ade13041548ec1002a005c0098043119221d40198d630ed2248448f8c1d15f21ea46c286df0c662b1c31f8caf11fd01fe93082a91d8239c403f89e71677433c80d407fa4c239c41f982a91d82005c00a8013007a358c0568769124e247c5808c1d167642ac15c82410666421c71580ef0f4e01fa59dcee907e6232443a80330dca01fc1fa8b0295cf005c00a8013007a358c120823d06220c9c19981b51e0a421c1628abc91cf2b9c8ef42a98552377a1e0c8e70c310aa659d918505520054009801700860f0480691491e0a0cd419b8f01210e498405c8e7119f62ff21e0c75f16fd0aa659d8015002e004c021851905521dd43bf8b7f19f619145fe906707810aa61548017002a004c5bf875f017d2dfe59d9185002a005c00982a9003e39c40268e1913cd2cee28980170ec2004c00a80431f5a14242b591d30553377c6b18017002a004c01e858b1e021ee41548f0506560bcc59d864724c223fc5bf918519ca440c76883c096ff39c40f68017002a004c1f98beb11d221e480d804d119d2cee6b18017002a004c01e858b05523c141798e711e022cec3a88761230a013493083f303da279c80d88b516022fac6ad8619254a246c36f86b32762496c340458b8c9a2dfa154c2db002a005c0098043220600844f39029230a15bc2c592a5247e191c15485cf0a71162e00a801700260b6c01e85e10b1540a69308015002e004c881802113ce12ec78082db007a3eb481488ff2712421c19b8517242140a63238b949eaf356c48d47038e061d8c31a4dff9ac634943d48e710dbe18ca657c0f106163d5a495c07104aa40a2208c7b31bfd0e0600b8013002a0c5c8c287670eca1b7c0218d630c661dac490891f11a2307416d88c900664a9431d863f003e498437486e3158e246c44a892b03be246c9528749002e004c00a88d111762d9418b88c900660e044f3856f1b0a3cb40788ddf029a3d542158c69208d0e063aa875120ae0e043468fe7208e24cc09b841092571d4435f90ee89db461427685730f5113b68c2891f15a2246c16289211d060c5c0098015002e232443a803312560c3c0788ac70f8a172445e84ed0f5124ae8c2891b058a)) (q (ReplayFast.packedGroup 6 0x1e5c4888fe727aa17541938c43044231ac31782270c71339e6bf8a8c993b2ad492c8c3898d71d5417d42218516073411086dd01061d4c23383c49887047406d879712223f9c9ea85d5064e19c437f801318861d4c3aa83c505f607340414c438baa0c9c62182fb0eb646546354c4383061754193839504624552339c6fd04531bfc009411d831e0c9c3cb891122a2119c18181b51fce44449b892290baa1a3462182ad0462087411786310c6a169408e81270ce60fa400980e9045213fc0ba834f2082458c5838bb719da2932110c62f044218e25dbcab1153e2edc6b28a7a98870c9c1ca4b07956a29f45508769160e3ae2604ca970ade2a2a488c07300e20dd406f91bb0db91e5e19383771886339c48886c1159e1b0c0c48c0901be143c18192d7059e0b4c04183990f2e05bc1ca82ad046208bc64e81750239339e1bb832705721ecc5fb883f02ce39f2488c7b519cd089e0fb82271222004a697c0770566407a673c377064e339c31f8d93108611cc03b82b3072d339e6218ce70516076c69786d699cf0ddc193830301be210c23980770566090c088839e98870ddc19387b519ce0b4c62182fb01ba0a2c03b8d2f88e6210a673c7b5064e339c8888d8d1085339e3da9181108532be26984d10105329618e8a14993b175400983e31fd5316e2e691148c531ebc5c840878dc62ac2042c643057208ea041c083010e021400942398c7e190c36983270c52188411c82ad2129314e338862e981301cc7ed920097fb1bcc2ea86b70e8211843404bf58d6e12cc39e4b6181a6070c18982c5157a2d840154bf18a321fd25dbc54d15292c0e37d86f900252b9e28d85ae93cf286c71981ed1b1124d63da8b770731249621f86fd1bee3f9c5198b1d246e10fc09b85790a8d24762ea8fa69237282c5118a6f27122a021dcc3b9003a01d4238910491ff15fc00948d1834a07ea467c4bb1fe52336536922b097623267c48b28817b21dc498401f8eaa192c703832f06224ff405e8a490eaa316c5368a35140e0b0c3ac82d705aa008400f8a61076a180c304868d036a2ca45fa8abc817b1d549fe88c9017a3adc441ca5f1106292205ec7550eb613f4286857f017923263aa875b0eb2191431786df14921ea42b592ad14be220e83b802114c121d601b8039131515d61998bb68a5f15bc3be44f786de2e942b383710f4113c63ce860308de309a276c51318b50e063d085671bc50a061958b70836f0f5c504404385fa27bc27b40338f5a00ca01ec761099a142a019c03306da1e7c3d08473002e0b3c00c803d00ee2f0405a9118807b01c40b5906880670db43cf87a108e6005c167834b050201dc809816b034e41a200fc087010a020c154401786da1e7c3d08ba502c22f02009c2a91d8215d4823876912422f3c01e8f0109e2007c48d80331f5e4a941c081b71ce2173400a80170026010c49a863b24bd0e060db8e7105523b043b184ec8067007c48d84f105523b042ba90470ed224845e781b71ce200f47808015002e004c0218d630dbe1b8c31990ab0c763ebc47f402d8aaa1a743c7401f89e20aa47608575208e1da44908b99036e39c400b80150026232443a80330baa0e043d4856b0a5e373c379801f1e92220c8c28c09005a2b1c64c904515bd220e2ba904709e20aa4760876912422e6400a8013002e06dc73885d50a5e373c379801f07021ea401e8f0106422d944648875006615cc5638f491932429c56f452f87021ea42b591031bbe06dc7388017002a004c3a987550ec6461483b852f119d0e060db8e710baa00f478082a91d8213c41908575208e1da448f8c1d12422f645cc8bcf002a005c0098043119221d40198d630dbe41948c282c50f4e0e047d58f8f0386339c1758c851df63a9c5aa4381807a13c436f81b71ce2175400a80170026010c71182a91d82358c8328f0106420b148c28381224d13c66ef91031e0a0d8400b8ed105523b042ba90470ed224840db8e71002a004c44186df0f5215ac27887510ea61d8c30f834b230a41dc4678eff12361c1413093c3119913c62ba904705523b043b488830dbe1ea42b580131e0a005400b8ddf22063b44493890912422e640db8e71007a3c044648875006613c43798acd003e3ca44688b97005a2b1c437891d06b62b7c3538790923b0aa4760876912422e645b28013028e050c265911b230900b600b8015002615cc2b8802d230923462ba904705523b043b489271212220c36f803d1e0206dc7388015002e004c88187a90ad613c4379801f1e520c6c4908b99119221d447f8ffd1a721e447e6815908ae40ea278c6df0026005400b82a91d821da44908b99179e06dc738803d1e02010c464887512361c142788ebb0c7623fc9308cb7114e0e8c2dd8cbd02b2070481d44f192360aa47608769124206dc7388017002a004c3ab85cd09e2233662988fe9107004c7828015002e377c88183611da20aa47608575208e1da44908b99179e06dc7388043119221d44418dcf235216dc74e85d511fe0d2c1308cb7114e09940ac92832075220e0db8e71002a005c0098f051bbe440c1b08ed105523b043b4891f183a1d443a98763159a0d2c8c2888309e204dc6524883836e39c400a80170026010c6b186331da23c1401e82a904aa220c4f381431b0a01cc077850f210d220e12a8d2f252e04dc29d891d0d02) (ReplayFast.packedGroup 6 0x1eb43298a49199e14240488409091e022c046849d03fe2c740e981b31faa0d2a0e9c96f04a2074c1a68171028635ec2d641d39b96074a667c0fb1dd647241a686371ac625bc0e9c1d31e6104ee62180bf0a26133c266864b0c9a06ac3d690530a1204ec07d4c43817e144c26687790ec22df4276878706760afe81481ab8a6229b205fc513099e1de43ad87570ec2411c0d58b7d09da1e1c19d81f521f602fc38281fd20ba310a05fc7790ec2144c0d58787067607d43ab875b009e02fc2768b7d099e411c66782bf047a069c82ecd571b9645f42ff41ab899e144c823860f0ef2190431e8645035618847ab88e104ba29227abc5130ec20cec3c287ad096e132c7ab905d146906ae32084cf208e1de43ad87570a1203ec775808920c641940d583531491418e38286371491411e0459046a0bb281c52e93891ce53f567ea8352a0af291c51893891541414e204848f01160642828ca0d14122c8c50740118f0200443c2504f8ef2450c4705047880a03ec2844d6d941a2a3c5388a3b1ada289274cca431d3228f281cca132602284281bc64b2053174c8d15019a63e28d2809c2d3232e3c127efc3f31fbe322a800c56f144933be67788e321793b267648a009ffb2a647fe8a749fff15945bb4ffd947e28a49c48a109fe312ec5464feba29e2a0a33ec74d0e9213045388a25141a19f45474fdb951a29c45128a3b16c228327ecc4bb14753eb648d8a389f5728cc5288a1d20a6292a7d3c08b01121c22772c5d707c51eae5158a2123f6288a235c0c3010508b62358bf70f5608b43d0837b213e2922633cee5147908b623586cd045a1ad46334db389764b326bdc16121061b161a681af04c1166e6d98a1089e30cbc17e446b8f561e742b287ab0f3e2ddc8998a4887872a0c2b78a8e850b3e7c546422d8f56191c362859b09e21d443c1879d0f3e05b4142838900ee11bc2358d7b045a0f0a278c6c50c8e1eac2784c2783be0f0c00e91ce8b371b1432387ab0e8e309c36286470f561d1c3a887810b361e72613cc73184d0a4e14d82930e7d3e26241824700f6212a7adcf5b120d347e68f89049eaf28b45108a27144a28c451583d7234d059e889807302ce438279fc18f0f7a0e7a36dc4730516379436a86da9e4328ac34b8a268e4711cc03287229e2736341bc90e49e13383c515419f8b8a22f40cf86169e0b40e43174e5585a239525abc32d16ad38d61bb87b50f49201671a88049cf31d7c81a804f0f760a1e2e6832f03b6429412182871cf13c0671787789cf3076c73c4eff8806417277dc01d0ba64e52768c6031d830f7403b4ebb8c9633c2695c5cd1a552cf615d874086ff0b441698082802f1e7c3d08ba50bfa4a2a006c0170d760dfc59e800d02da438a74ec0dd010510062e68e65220e14e420092469cfb07a43284e71866214644ff4e698ec21de49044e55859e0b4c88283b7010539462e786b31ca920162e786bb167a1e740b68077051220147984e478c8a36aa71ac6c10f3a2c3423787e285af0b5c0414e2ba00220aa70ec15f0c6d19462d286351ca2491c3284e018dea1bdc0094dff8ef237ba6fbc75f1c8d0f3e3e283cf15bd37ce16783509bc71d5c34184990d11377e37e8e0091c31d5c26684cb0d061a2c2338442816b1d84167834b13de097418087790eba176c04180b506991de626784cd01050e06322864d0c961de419788e106fe44241c048e189d201348b185191bbe2a745398a99141e2a6c1f988e11c15377e02680331bbe35d4274916313be0ddc5244ddf8066292a6e7ca7914fa29cc2758a749b7b23646b88829164e0b842724d7d94f235f454e4723869a1c8c0b080769b67013454780310a9230f48e14cd9858a33626bfcf8d1d41358e0398dcb206e0d32673cdbb209d33460348b289987173462b860508e242ba4b1c4bb10ba137c63480d10192258a64ec921173239ec3c887930d5a45125c0c4d11701316e12e8e3498a71ef494f41cb8b8639a205fc1cb017e4b6a4bdc57f12f5310e2ec81f91c4a18c25dbc5d708062c1e956857d239a448c9564af78dc6284a1f0c3e100250d7e1af871a95e318fc62d49878eb64212315d197080a004c1b0813917810bde2ea84672202314a11cc75f04431eec5c841b18362191472941b18082456c233836100ca0d543cb89111fce1a340d893230441089e848897084431a341108239044e1e449658937096e35c45e184e30ed2369a11ccab51542496464e87690e922bda110c68d018a089c55a8a7d15421da44908bcf0441089e3468791126e23645e18769153e29ec110ceb9036a4bb20d8c36106aa06c43b4892117321e4452d41b1956a2a5425d8bb6823b21742a68cd080830c9c08e80db0082020c168914c8083010408e80c50f2e24447f393d50baa1a3420183bd077606c414582f726e2089c578875f0d16088478992cb04b62452110c1b522c6088458342278baa18ac3ae41b18082100408e879712223f9c19381b10dbe1bfc310862d002608fc11d8183022e0acc36e937108da37cc3d441b1864e31ac020811d0baa089c31882fb077600742ea8797064e0b3c4c38e1d04720ab40d8422780820eec00e81f719860b3c70e4221976e1da461c892116ca21746734041823a036c3cb89111fce4f542ea8327044e1bf41108c6b0c7207d4020843d232a0bea113c11d01b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc61785cf035a020c17a8441244e01343af863d03fa039a0d6c5370d7e30bc0118fe70b9e04c4026875f0c7a06b43ae853d05521bf48ab85a48a6f1afc61785cf15fe1d4c265804d0c7a14dc2a1867115d114de2bd85790a6e0aa6154914301cd2bfe35f8c2f0a8a15048f090fd0ce215dc009804d003a07e48794023804615ec2bc8fe7026e1afc617801315fe18dc919854495ff110433c8ad985ae0d4a011cfe7026e2b6462d816d0a8610fc35d86b300461af489c87bf096a3a8a56ccfe7026e2e048d98082959712e457c42d785aa0b5a4e5c7490f1e135c2f547e3a32646a22f8c3770f2e1e7a245c31b124e247c3818b0115a2307466687490e96350c24587f285e314644e587ad05e22b2c3c442f18be2013454989cb097629e455282f10ec22a1c80d856f1fda22c45b288bb0e6e39042a48cf71afa14941e3864b001a10843f142f193961e1419b82f095970cdc5344ac380a241024e5ca690be201345498ab314f22a9408189cb03ce2a1a4e5c54d13ea26f44be83f30ade374460f86af11611dce3b08337031e344c69f8772938f07b441d88e30426252c15245f18be21eec53445f194d217c43af83370c3a483454e8a790a3240347298a430c8a28b402883132082031480e492f96da3a323e3c2c503863b2a200c4011cb6194230ec75f139503d607a91788be329a48078a4314d2391c28b83370ebe2dc452b8ab3145a0c4c0288337058a0084549854d0f76063c8208399018a0d5479744cf899e187407a91cc8b1b0dd41ca44d59dfa17ca1c1cb030c6502ee05d8339009a146401740bb809a1d7c05d8da309a9088e31882230e8902ee05d858d0346488c1c18021146a298c5028a5d07ae297c06984b915b20f8e2dd8a6681770f8c269804d0ebe144c2bb8bd5133602ea2cec7bb174516363dd8ba300990f8e010858d009a133c2ce90fb03ee489c3af8645138613441da891507c617c452487bb030e0e7415990d08be300842f8459d809a163401084cf0c8a1d7c2ce81f7052a013c12085f1866a29222cec04d0ebe19141f184d1099e0084913870501162b2c93b922c8b1b013426786450ebe020c6e381f50c621c14044804d0ebe163428980fb17a9163602686450ebe133c0418dc70b190e0e1c1832f009a17fc3af864519e20bcc2c8859d0a26013c2f88c71010614fc1f1c43507c50e0e197804d0bfe1d7c3228cf10042068c26982d30b2216743dd83830a811ce63ac862185a2404a0d1c55d034517fe3af90ac834713540109299189e1ebc34687a110862ddc5869203258e068a280c01d2051133e2eb85d9010512760398d93251d0f8e1f187c7125e468224cc40313850f8e24c8705266a02245f683e28727144c53f424f8f5a13da125c0bf03ce02fc127824b27de29a2178c22d14d1092e125824f14d21d845be8647143e12dc52e8a3514c60b141eb85b903861ffc46a8b4a849f02fc28b8761049e0bc41c2c7ad1ff50bc6127870b0496183c05f8517096e1d843d6877705e213dc9638a1f2046299a178c781100a194a127c24b146a12dc3bc84cd049e1c2c3078757058a287c524902314ce18dc6d6815f1b9617fc9eb8f310355093e81b870b0c1e06aa125c0bf0a2e1d841258ffb1c8e1eec532424b8496093c1168a690ec213b43d684cb146a0b141788a21144a28a431e8a27143a472c2b6868d1e110bc651a82c50ec21eb427684b71ce63f14533856d1491093e1258a35143e02fc1278a6914ca0c4c16284cb099a1de43ad875714ba29845368a490a9a05c45318e7305e22c7c1aa81b51a2a25320b8c3d702e10bc631e8be1163d093e5f88a64849702fc0f3c7bb1b8505c63508ac2827728145258a1d2712294205ec0bd0a4d02fe26584cf099a1de43ad84b70ec2144c05f8b950f761e1419a8171045a1904323824b08120afc2bf801302764b1c17881e700ea110c1278cee85e34b1c00987790eb612dc3ab8e25209e33ba15fc22d0f762e5428984cb099e14241788173227616cc259873b23823122125c4cb099e022c2be84b101f614242d985ab093a0e4c0c6856908e61d0a0b8c0bf0a261d843dd8785066a2e5426781711286194c15f824b0afa411a125c1ff0ef21d6c3ab801303f206cc39c824b0a023634889838b1d850afe0f393db15fd05c628980bf0f7607fc3b08785066a2e5426584cf099a1de43ad84b70eae05c431e83850a0215f40098e2302761bfc15f4385896e133c07d84cb0ef21d6c28490470c42004c827813b057f488c15f8a1920ae29f215fcfdb1652295c49b88d91a9907fe04581870afe444a0b8c6530996133c266875b0eae03ec0ff85090122102424785b30b560e2c0c681710a9231942b4834d08e6182c9c68a5b252a24dc47290bc83ff132c26787790eb615ac2be801302764b443eb904e83e70e141c591c1231d04ee12b8353223a0d2a05fc5130eae1d8405f85010afe04ec5be84ed06be1e1c19d84cd057e1de209dc0bf0afa15fc00985130ef21d6c3ab876102761914325864d03e606ac3d68785046606cc99e9143049636344e3413b8a261d8409d81d38f6e004209dc0bf0afe04ec05f857d0afe004c28084cf099a1d5c3b0860f19f6388c37f8f56827715ac5248f2b0996133c3bc8637223a36b205fc5130996133c26687790eb61d5c3b080bf188604ec19d87850f6e) (q (ReplayFast.packedGroup 6 0x1534372867914b518463a58611061d2b860de87d11ac12b5646e8b7319ed2ae635281c11d71271625d85271e4e04aa4c6c557124b034464349178eda24845cc855523e62dea48ace7b15c114162b5850524991abe5b286af10b9231e16480cd05d51f463a4874d16a919e61168a56879f3b542f685eb037a0f3a312c1870b6117f670b851f0f1d103e20784de8bf716e47ef45a5a4261382059c4e90165164e0128ad485f3007417c458d803a40da15fc2bf09f90efe09c83be8b0b15ec6d244d1899a2eda0a2c4d1122904fe0a2877882673b340d140838266020a09cc1390105036606c808281b7036c04140e3827e020a05bc0b70105030606080828147028c041401b8036038a072c01b01c9050e00d814281fb006c07e40198032050a07dc01901f5040600c81008a7b15345124537a4562982269cfe71bc504d635d813514d9060625d854b07a630a209ac6bb003e2ad409a8aa90d661aec9bc80151fce06345598a9713fa27144c281470d1a060450c876917c62484493857117b224243878711053e2b1c2488adf054209bc1388a3109a6291c1918b5c89a70c9c2c644918976152c22a8c2883031acc35d9379002a3f9c0c684e915662a5c4fe89c5130a051c346851514fa1da45f18921124e15ac2b88b6512121c3c38884a3053e16b4463806504de09c41ca8329182d04d635d8aa90d761acc00a8490803f00547f386bd0d761acc346802303e6007c0c0813489232a5c545937920ed0606325818105e2394c203ca6505a71b940d9c1f914c106060d987bb030106ce0d98a7f141633440698a3883670b4c19a818d07320d5489c8791126e216484c401f83e6192c7f38b95003e1d6c3bc8a4904ba06ca16cc2d7172d007e0f9864b0a261acc5ca8761003e2e5a169c73702cb15bc530415b82ca056c62d42bd85e2285212fc0c510b907ce0f982d904be008c00a8fe70d761eec5ca818d05a61afc35e86b30b9e44e46d6839b1cca0af480a829124b61a2a0f9c25f0046005435f8fe70d7a1aec35981f32272063491c82bd05221eec1cc90830efe098a0f9c7bb03e606341cc92390efe0af4046930d02cd07ce3dd91c102ca101c1ce877f03e616d424885ae880f0af40468089096a16d480b85130b090b66028825f1fce062419b87bb073205a482042d394b628145268a33149e0a762a6803084c706347ba425f8d761a343598015004602920fcd07714bd029653480a514da299453086e5143e29749158b2903da32fc49b840f267502965368a3514ca1b9453089a112c2287c0d7922b16520b140f683130f523fcc65f89370b8a170c7db8d7110ca1f1427280a5131506ce70e8d56835f12ec53041ad84b60a72059d30309e6322c97d40238166173c01186bd216600543598dad1cd2060653081638e6e057e2b78a5e8167008c16786bd21663f9c19590d90165008e52486bd22b60cac0118fe7044217f41818163016504d65598a8b1552386454b40239fce1af4011875521b229248ad80b38f760e62011c32b14910056359802314ae06b40118a590166005435d80231fce294c6f38c8114b61b940a3868d0f2225744ea8769208a249c5f189090e1e475438840ff9b9a3d82059c6bf185e3f9c26592030aee02cc2a08441018704d404140b3835a005405686bf185e008c7f386bd0d66173c265857723c215040ad80c3016503760e792e2818714548bd40b3803a2c7c77d9029036a281452c92c71c6639344908bd9157a28ca00ac6bb0d6606b435f8c2f00463f9c0a386bd0b9e02cc061843f0cf219c406e801503f203fc26585770ec641942a084b518c6205431883e902b616b452d85fd0a2a06cc1618a5914ae38cc7268921124e2e645ec888d208a28140af8a1d149628cc0698bc882bf4bf401b80eb13aa28745258a33008e2af420d83c900d503fe00a81f9003a33f43aa81b30bfa101c31940dd818619c421f80b3003a06b435f8c2f00463f9c35e86bb0d661a3409881810af643f43a9875b099633f40fa9167096a16c42d687bf0a36143c52d8a591c6624cc1aa816f02320e52061c0b300321aec35981ad0d7e30bc0118fe7028e1a342e79203018603743458f4d1d9e06bc07f808b08ee15e42a1825f23a218e41f48a5b14b2295c3b48a4d1bce24846768b990fa21e44822892506ae348207fc01d002a098c67e40dd81661bf465980148187096407340b3835a1afc61780231fce173c061808309a20bd422092270ad615dc2a291990dfe057c0ad80b3131a17ec31940b38046173c22080e71fce0fa41da80dd16d2296414880b303fa1d5455c80fe816717f405980ff8552293206ec3b50046173c22080e705b2296406e8625122d03761488e6515721db448f8c1d1492353c92740c38d7e30bc26991e11fce04d42a081ad0a8a19c435d80230d7a1a342e780c32126037452c85770ad604d43b58921123e2e6460e8a5b149a12e43c88cd706aa28140c58df481bb008c18880dd1c66296206ec2d318b1030e09a8c2f09a615042bd80130aee15ac29b87550a7a037406180ff0a1e292229ec01b080e18cc0fb8e6514b2293471983c709721db47c8892101d22d947b580c28a6f004c269875d0e36205416983e914b2293471982a98972308c3b641ad8d7e30bc7f385cf035a006c26981350a8247842bb857b009a1d7c31e8592835b) (ReplayFast.packedGroup 6 0x38dc5e84445937612c4045878b24d615ac2b78bd104fe38dc2248465108616aa107c4b1041e125460b437398b22f443c589bb0c8608143b58929178e24845ec82b104163c84627868d0f7a4b0c25984451886051c574807717da0dcc5cd839b065205f45db80471dbd11164dd868d258612cc3de878b0c8608141588089011a082c7908c630ad615c413f926b088a132c6598ba70b4614fa659d13114a131663c589bb0c860814158820b1e42313c34692c309663164621857318c726ec3de876b124e223415887a91e0e1bb45db8a55031e2e9a62cc9bb0f7a1dac4948bc712422f640a38ae900ee2fb41b98b9b07360ca40be8bb701de3c0a627c6ab0d3a2a6a624cc4b176d23fe2be88fe95771da4490878b24d6210e28a8bb70a9a12ec61483d715751c2639f8df90e1113fe54c869715450afe4dd84ff0c820afa27fc78b1aea13fc5db804d24d63fc44218bed01a62c443ff88a310b9210e0268ff10f1649ac27f8bb7153235d454d869f13d225c44d8900f17a2082c1f9854d01de236c71588b105962d944b14503808e169227fc76713760f9454c878b118601347f8926b1aea3c844dd91f714c61ee4105852f0fb62a044718ce5162222f227dc7bd16063bb462742bf857e394c5db89bb05e62fb45e8878b1086008414e926a857f26ec3de878b0d1a1d8c64082bf080a313c27d850309fe31243c088c2989326ec34687bd057e10146278c81041613ec28180f718b1140e3c5820b080610143b1850b243a14544618c49176d13ee0c389bb0f7a1e2c27d84cb0a0616cc2d784b30ad205840bd42bf8d1a26ec640878b057e230c6598cbb0a12082c28a8c63176d32ee3b189bb19661d5c61887790a661e2c3468c81057e230c07b8c59041532ce3c5868d1376320415f88c30ec61444956820b0a2a3162640c7bd0afa15fc6274c63863a320262ccbb7063a26ec3468c6318b232062658abb16f1318e3de81790afa313a62cc9bb0d1a1ef462c86f91dd931664dd868d189e05cc6248947057208441cd8bed16220d547f44c4f9606004c158873e98930c743b6892115763f745284abb96ca2a6c34f89e912e226c43c5926b1fe215344b1835f859646f2042c1cd010903d63b18abb239a141c07b80f506bd2aee3b1875715761de201fc403080a1d8c01f4c4398462a6c35693f898471a7c34b93f6841f1ef425892b50af23e5c218820e982f1ef491a8f97041f01dc6178c52840b0814790820f0636230a5f0c6970d5a27c448a8aa297a32a1434b8a80841f083c60b8be124461ee4028851917771dcc596420f840a3c841898bec841729dc34b8a72840b28c41028313148d08165188c1717c2488c18d88c30f720bcc6728aa914fa2a2c1f98aa124b2083c5dd820504162f4476c420f91c623a45e7888f1696083c20d4c17823629b25f6d3eb14792f865f08a31063228625f0cf2106322ede5098697141d2e6e3de915b07320e5c0c68175856e01da00ccb9b02ea00625cdd30502ea050a5c0cc85013607142f9406d98021bbc03648f980c2117c22b83cf1d1a23e25aec3d70e92161c64981c3038a06f473a87dd190a117c22c84e7083e034c0244b5586ae375c3c84b158ed22e6c64c4aff8dde2d32574c2c5062e0d646e98ac48aeb190c8764521831e1ef42ba41d18bce3dca09dc4a90e3104ce5248ae903a21484525863d14a20f5c4218a5702761d2425d8c7b149e04cc52d41d18a422ba4525863d14a20f5c4218a570276137c4548af51a9a35940e84ae98a421d7c5248ae917221eec524484390861fd429048438a3229242898a4d0f6e1484179864115fd07467aa8a5a827704ec2a48a490f7607444218a5a83a3292c52487bb0a4204ec195861d14a20f5c3af9035143a4cb4502804705e6403c9028a4d14ae25744ea899d0a9a426c52790251702074418c8b5d16aa17541618b1496ab3ef476a8ac683a3294450e8a05130e32bc0da81d101de0c6426a8b5506aa03144df4b8194a2292c52a8d4d0b762bd44ef89391b3d2d7607680c916ab138c6ac8106965b146460d413b8a4228cc574863d0c8a2cb4902813b149214643af87bb1c852cb62908ae90c7a19043228a330a921d7c289824b14921eec5968a5b0a9a293c2bb899b0b56059c25a846124312cb66c89275149e12ec09d4ae995d229345ca8a4895d32ba428c8a490f762bfe5198a0501a612e427492c701de28cc18a8a4b0a421d7c5d18a1d1f56011c2e68e7d10c12ba625c8a331492148472987bb0f122cfc19a813a90ab0fa430c45219492292c0268a4f09761484529885514ae08b43238a5b0a9a2e547298a4d2512281402783f309ea22c445a8b65160233dc64b83c714664ec49b68a55143a1704666485594a62ba4526804d10a92ba65298a4b009a293c25d85210ec21eec80785131742370c519824b143a281418f80d3258e011c0f68bad10c2408c0da80e914aa43fc286850b03e63e9430548559c32293a3bec647165919e60da8cba8a43294c0268a4f0efa294450285210cf22922290ca53097616e44ea899d14664b1c57480d30ffe1d3c2a6854f1146215452d8cd9045a43dc97380eb0a42148a33cd00f0cf12ba651992c727a11df60268a530efa292233cca4d0cf2292a3beca4f14a20cdc5258679149a1d8428b8b7114b638443dc87848cf315bc2dc8aef0efa))) (q (q (ReplayFast.packedGroup 6 0x1eb4289836f00424f542b68e1b08064ab471f83c50afa111a00cc0a50892079c00c8645035500660998449014a194c1258513099e0144178876114da0f843c2810f01ee298c52e8a1f146a1a840e18313091e33cc70d918d06aa3c5c201827f011e15dc2cc8ae5024e0d3c0ae801887c30c44289824b014a112432984cf14da0bc41f0922314c62974247c9d912c2268450f84ff14690f8628987611c363c5c20192ad239a15ac2bb857f07c24634572904b0d161a3421088cd14c111263b08b9509da29b4289824b014a2e543b084ed0f0e0bc46d5813314c60c4452e8a35091e06ac4ec89611342287c22484ff83863ac45338cf3074635e41ac8bcf120a0e343878f1919fd123e4698a6c88931344072c5d51c35029607287610a260bc49fe80a50b9a13441258539163e06a43ae40a58ec213b45ca804d014a1a3422485cf1e3d03963b0851327fa014412582f101ca1eb43dd877b021e03a431e85e104961d8402680a508922e5c1618a351d6e39cc50f81ed06260c3c39b88670ad62c0442a84fc889329b43488a66821f30b428540e58c7a1d8428993fd00a2092c6e1810f17aa142c28690ff0ad615f40488c0b0812007422480e5031613fc576848f026513fe3468ba50149039608f85b502d60392247d2a91e55112625a846d00ea2bb2087c7610a261e14125810f089215ac88985b3091e13f2224cdc30c7a1cda222c3e505e100360068804875f0c4c18c8a028613397432842bf8a9a258a107c3d70d2e46c45b68d808417034c506411b8a9a1aba054c5490b59028608d878b0152230c10780a1009a49ac2a682df08920afc8078bd115de082a107cbed0f1602a446189bb041e0384184420f8f1602a446182bf01420134935854d13761ee4107820a86133c843c580a911860afc050804d24d612ec5db938904150b7e4dd878b0152230c3dc80a1009a49ac2b7854d09762f4415f900f04162fb4070820f1e424e245db4293861222f2054c9bb041602a415c82930ad6082c3d486df015226ec3de868d243612cc2cb919b05be0e6a149c2930152082a102c69f1a4a3efc5af40a981421e2c102876b124e11245d58f2101522edc3b380470caa0ebc14f8f7e875f1dac4938b01014235d422489bb0f7a1a3439f86df0fb50a4e4dd82b901522edc3de829306220c8c1cb8bed06c232ca149c3af031a061c4dd80a90f7a11240508d751856313c22284b3096201dc8cd820b009e004c1328bed0ee224844938b991602487c03684ff13e22a6c149835917c10a4e4938b01014235d43c5844900da487c3b38c2b13760a4c0568c9d24d50a4e15c868d052634c411e44ff8d2e34943758b5f13d22f6c7df87f9095f154c6ea4449814213fa222c9bb05721e2c3de87670142313c346921b0e8e1dac36f80ad12421ea4935820b173215c483b8bd1157616ac2a4879306aa0e5c1938bed06b2310a1d7c9bb05721ef41cd821105bf0b7c5f643918a922b1216fc0a9176e0d541628fe881530b7c08180a90ad626ec3de876701421a34056857b0af2004c15887d70e7d0b7e0c789bb0f7a0b7c03a82b7174e32ca16fc103015202843b4891f124e2c044908c2b137630bc2d885af0966145403b8bd11bce47f40a38acb17c102a6105878b01421da44908b9916ca35d4615926b129a153425d885d206630a40aa80a905be0f5c06b8a9b13d2200c83f420f87ae0cdc25d851907ca014482080c509ca22a457a8bbb23fd05161628ba919c102863c580a1118604cc4dd82f300422fb493582c5097605145db831501a6217445188ad0ffe217c55e85e5057e046a0a2c78b0142230c5f889ba8143046c4dd820f028a028434687bd030e0e441d782b90e8e12cc3b68311062e0e7c8ad8bec875f1e2c0508145041e0e44102876c8723061c4dd87bd0dbe313c346878b12422d945cc87a9196615ac1b985b10e8e152415b8793185e49ac42e857102aa310a1b9c1870f7a1cac2598ba6841f051404480a113761a343de873d0e7e12cc15b8077196644e409786c5069d051605089bb0d1a13ea050c9bb0d1a0dcc1d780a1028a15ac107839115361ab44bc89f1028a1e2c4dd8643040a082c3b78927075e22343b38c4f196611145f6909706b2310c7df894121e10e460a2856b0f1626ec32182050ede0ebc4908bd90ece313c34b83910892310c2b98bd114a21ef40c385851b1e11141cc80f7067d11265748bed1966111609e8acc872305142b589bb06e60ebc34680a1041f2c0c1078012828b1e2c4dd8643040a0dcc3b783af0d1a02844908bd9189e1ea465984450d3e1a5c37693f7028e2ba45f68361059e2b341a5813d13de004c0a280e30bb20e4403b84af086248d2222c9bb06e61ea4307870b137227c4222801308ee2402222c3af1376190c1b98cb30f521b7c3b3808b027a2b3484b8355069a33743ac875505ae18e41dd922702810ebe222878b24d626ec321820504161dbc493888d124222ec62787a9075e310c4a084890dda43c454d43af80a6154c562814b0a52149c1d784850cbe10ac4dc8ed6888b0dcc22280130f1649ac4dd86431e420814105876f12522f1c4908bd9189e15c43de818718862ba42a98bed158a0d540a8815507320ca46244445937611dc3c5926b0c860814105876f124222ec62787bd088a310c2a98ac5029614a429384210982) (ReplayFast.packedGroup 6 0x26420e89dc92f3025c04c86df0de61c5c4fa4805812e02644bc4601812e02645ed876b036a249c30289091805134e3af8b90802b2f544fe809700f2015c029809900aa18044fa801527ee1a8438c89d1002a241c41e83131eb9005600a860113ea134c4e888410baa025c04c875f0c0a27e4346832105ef20143b54015968e18044fa84d317aa27f442085d5012e026417b86050dbe1a3400a89e51a3e1c5217bc4d310821754302801505ee1a2a5a3c8410baa2f845a3863097c3134c42085d51be12d1e2ea884103fa080c7e8460189a6180474989e88c0318044e882030bc22f843af89f9064239245a38cb897c321042ea8203123a07f47e846018de617543008ae313a9180642087551cfe2c5c1dd82d713a9134e101896f09a6078c9ed81a906962752267c6b3099d134e101896f108218042698f2313e9134e4e8820312de18040da8bd513fa21042ea809701322f844fc875f1cca134c73181a90d1a18c436f8715120a2e643c889d506aa0d2a300c6010baa496c3444be186422f6e3b58b471d8d2f567aa89d8908321045ea89f890830c6c4204bd597aa21045ed8be113a2080c18c89c913b2443c567910a97c30c4c4204bd593fa21045ea805500ae01e40298bdb27ee025c04c864113ea273e3508719120e357c606484193ba015402b807900a62f6c9fb8203139e210465c49cf93ba015402b807900a62f6c9fb809701262f840f482191083210444789ce97c3302c4fc89dd0c8227d42ea809301322f84420883d111e241c20e83e91dce1b7c7b04be1981627e45f0805500ae01e40298bdb27ee3b1c5f68c1b859e27525f6c1b517da305e17f832b13b130364e789dc97db27742ea89cf018a22245b283d717d9302e5f08bdb0406025c04987670ed6249c5d5888d043207a432c85d50126026437986391e1a27725f6c4e3096e1d725f0cbdb0ebe27e44ee831b00aa015c03c805327ee024c04c876f124e22341eb841e97b718f44ee863b17b627d44fc85d5012e024c04c876f124e24245d5888d1d8e107c0da83c71806182a5edc63d17ab0c6c4fc4bd18f522ef45e88ac713ca41dc4f04bd1935a41dc4d44bbd8ae615c453f4bbb8b9e42fa5dbc1870b46380490d467f86523cfa1a8c43f06a2136c00943518bb6177407187590cfe10e489c835097530acc03b4b9d8f5a1e0a5b3c51517792d7e7f48a148dd717043754b4f831e3cfc2588df90e8a37ec032871c967f15345464ac9938226045644af78e7a1cfc318862f09620a545ce4aed8c92430a1d4c27723120ea2572c3351c0d2aee16d83af062a28024ddc1b51ca1133e2ea84ce92f31a8442149638c86430a375c3f30dd63032480c3c70ed61796493888d1f450ea62f28f92874f0e9c1d448cd80ea01c42b44867a096004a42ac75b13e61de2421c769100b2d3c38c44818902121c292428982a2055408542058d3a08120b4c28902d201da0b2ca5f02ca35ba3c3c285141e256c540477b8d5631e48754777850a0f0c2b79177152d1cae27586a123861e3a227c5270d421e3c49b8d710f521ba456388950e56113c1e8842a8e5731ec27280a71da90af615e8a93053a2a1a0afc15f14c11c1e3bc875c8d8b0b5c3ae46af96ce3a5a34bc187174d19e63dd8ba08cbb0cbc70340ed81da2b22314c08d248d13b666a8f248937126c319440d881a13b454385891566068c2c2856f057a03bc95c875f0a721eb458c87830c520c44516804714ae35fc01980d31dc118a65d18a6889db10342c48ab325721d7c29c84ec8b13103415e85891dc2034c55582c5026600842c284bb19a2217432e8f848b33410c4514589881a4ae43af8539044229a2206d2b90ebe14e42c48787081a0cdc75845898a32103629c92b90ebe10341108eb0881b1b8c2cc8aaf081a1534314440d9d623b8420686e315ee166455792b90f76162459f92231d661e3c0e1893710b233622c4c6e315ee3b84206831f0406034c2cc8aaf25721b7c2898679150a162492a8c971c9e228c1f48c1d11b510363718599155e4ae429c86971d621eec30e87891d66144c20646978dc628ac19a8eb08cf33344314c1af1521166675881a30b0a1b8c95c875f0a7234b431483371dc22bdc2cc8b95150916660188a550a9230f229cc53902e2068c25d858595261b8c548453982e214e47708033026514e60b885390f5e3ac229cd2b90c8a18f429c86e314563acc53b938914261d7c758856d866e309229cc2f1161105c60d792b90c7a19147588539155e28ac5558a9b152229dc2b68a410a9a05c22b6caab1522403c2a6840c8a734bdc95c863d24463acc3718a79152614a457a8939165114a61eb8d8089ff1eb42b644cd8a2613343b084fd0a1a15fc9aa44d38c7a392a267c6f30d05123e09e834c88931b8c7fb444786ae3d1c7e043e18e3209bc3f241e78ade34620d7c021026502ae55980ab155d057605b875c821f0dfc3ae408fa16602d200cc0190ec2079c04791bf026639c43b0851327fa306c3d682f1009a043c0528a6c821f0b3c3b085cf172e1de40ea825d1c5e38942698706814b14dc5328a67264e48f2047c0190a261d8460d87ad03ce29b400c81330662079c1788a630042023c2a68a60811f1a8401082cf0f1e24dc46c8d7114ba06bc1eb8eb90cf2139200cc5130ec2092c052844900321eb43bb84cf0266)) (q (ReplayFast.packedGroup 6 0x6d411c93f70bd23e8a11cc751168d08464ec81e313fa22dc3aa834d069604a411c87bd13ea084400689cd03c627f440289e91b5227443aa834d02521d4c16f8333031e0e5496782ad1b7617944f290a9091e01dc009857925651796162880513d203fc3b68921173222dc5b9875100f2015c4a4805300aa153463684bb1652348c26f8ebf08420e944c488bd0d1a27c41e386810b8a180c30f89ec847327640f189fd001a273411c89f5100a27a46d482df06663e5216fc9d101fe024c04a8281a7ce272211cc0ff001a27340498095057214841cb89c9064e042c10ac0d313a108462a480ff0eda249c48489211732348c4f88255185e27947cc87a71ec1078e3aa87b506ce0dbc39187a083631db407fc00d139a0c5c18e89d113922764290800d139a27d403c805700a6015407f86e30dca27c44f68f55036217544fe90a5100a4fda0d4c7bd057224845cc87a904222e6c1cb818706aa38043c882df002f19245fc40158ed20f5c2f2400d801a27e418d800d13f22cd40d4400d93b2078c4fe822d13ea015403c805300ae005473686e503c627f411689f5012e0264006801713a218044bc401780aa01e40298057002a39b44ee81e313fa024c04c8f55201e4fe437589e0801b078c4fe87af045a0054101800d13a20a0419583770eaa1e2400b8652801b005402689e500aa01e402980571cda12ec0f189fd045a27d410182c5042a408c41d89f1117a00342dc93f683c708e44f081e313ea005431ac05500f2014c02b8e6d0dca41dc02689e4847308e44e8900f13b108e60f189f500aa01e40298057002a39b404b8099047220f410a46019abe204400a8093012a4abc28b89c9063e4f9a11cc9071ed1078e4ec87b9002a02540f189d113ba08e49578dc31392013406989e5189a356442e423983c6274444887d9042b015403c805300ae0054736809701260c4c7bf41e380aa01e40298057002a39b44ec89dd03da078c02a807900a6015c00a8e6d012e024c04c8d070ec2278435886eb112227c43ec8e51036a08520f1c05500f2014c02b80151cda4fdc2dc81ed13b2277480789e10d620fcc60c88868353015403c805300ae0054736809701263dfa00ac9d9121e274411c805500f2015c029801527f2080c30089f90e2627d431a93f7175e27f442081a903c518d638989f50c7618044fc863504721d541018bdb13aa06d416b82f918ad1c4e48789d10c0227e431a82390eb2015403c805700a600549fc809701321c543b58bdb124e06d4484888d0e323af47d14601921e274431a82390eb2015403c805700a600549fc809701322f9c4fa840d0e2a18f43008ec7036a315c30283c70d1a3e8c486871297cf243c4e88635045a2fb44fe490f983608e2480c403099918d64878239062627444ec831b13f21d549964239847224044fc4239802a015402b807900a618d49fb8239036a2f9c02a807900ae014c9fc809701323b1c41d883d179e241c1d189fd045a27d4206868f0e252f9e02a807900ae014c00a93f90c6a4fdc2dd8239036a025c04c8be70c8227d4206868f1eb61c4a5f3c3110ebe2f9c3c1490f8632272231ac239036a005404b8093013217344ee890113f21d7c31e890f13ea1034300821503d218d41f4937d1ec12f9e3dd89d892f3241c38b490f920227e41168c5513fa27444878bed13b1243e188861d0f722762480c239036a0c6c5ed4601921e3d8211cc05500f2015c029801527f208e44e8860113f225e44fe8baf120227a25d7c32103863ebc5f38ec69203015403c805700a600549fc860113f208e44e8832112f227f45d789f50c76315c30089f9047227441908900975f025c04c869105ed25e611c89d10c0227e4190805500f2015c029801527f2025c04c884113ea1c542e6876b124e24244468fa3078e182c34686e30e252106190805500f2015c0298f1d27ee070c5ed471580f2015c029805527ee3d745f38cf48c0318044fe822d13ea005411c89d100aa01e402b805327f2210448388d91abe33d44f4863d12f2315a300c23913a2015403c805700a600549fc86010626276404b809917da27d42068715120e23646b88cf513d218f462b8e53172a0f1c4e48baf13c12fb63208093012a394c4e480d30216203c5b2885d17c3275401089e48c0301e402b80530d1a308c2e68f40847308e44fc8601182d2f2e1bb92628c0308e44fc80150c02210417989f490831c2c2068f608c0318044e480c50126025448388110632042a300c015047227e402a807900ae014c9fc809701320cc417989dd13ea103438b890711b2326c4f4863d198508e602a805700f2014c30093f7002a2f844fe823927f221041aa82fb018a2f2c4ec460197c227f411c80c500aa01e402b8053002a4fe404980950b9a2fb466183110eda180449489f5178e2c8408580df13912fb604b80990c7627d434888429797024c04a831106521db45e589c897c32fb411c80c5012602543b48929178e042c4e48be105f60ca44ec4bed86220bec5f0c37713b12d1e3058979878e3e8a11cc23913fa40bc4ec423992f2272419280150eda24845cc805500f2015c02993f906020d544998dc90d1a08e4050497993b20ca417f48419c5a1da211cce9513e9005604b8093108200544ec823913f20c6c3b5892712122eac4468979043207a431983e90126) (ReplayFast.packedGroup 6 0x44a201dc00d006a153425d86a111921e3c498887719be113a01cc3071b0900d601d89a1124e223448f89a5077e26c4568899d006a265401c8da9036100ee01d8769138100e601a89950076270418b899d1b52266201ac03b13820c6c01d89c1006a1daa01bcca9129900d601a8039124e2eac10b8929178e247c568803713160c3c4cc82c3036a26744d08361006a00dc1808417050100ee4d28239135200d401d80ad01fe26c2056c1e3132202b44da863d1ca626820f1c0ad136a0bdc188824103c61872120c24113610bde11c89a9097200d401d89a106a226c41eb841b05ee221a1a8c239135202b44da875f0c7a0d44110899886a312e401a803701a6041c40682f7983a3d4a120c239135200d401d80ff87ae106c4438c1d01fd08e64d080ad136a078c5d189950a2602b44da81e30ebe2f7c4cc82390482264418f8f6510722b4443a4241815a26d40f18239136200e401a80370a2e33944cc82c505ee2654189824085ef19149cf4241838613ba11cc0ad136a18f43af851303c61e02056c0ad135209043b0803900760d442dc89b105ee18643728238877f00d401d8eda86a3487c17b89b111d2223c01a803b1db6269217bc8eb0fb202b44d482410ec20bdc01c803506a2266475d8995077e085c0da81331c1226821dfc2f7015a26a41208ce513221d8475d831913290d46475886b015a26a4120876105ee21d418883131b422652120c9c104820d444de4241807200ec1208317063626644d08995022226c46518bea84830efc1208994877f00ec01c8d89136200dc5c3898b077e2662120c2f7007200d401d876f124e2eac4468b01043209045e28beb0c320a7c4de89b913621b7c3598743134a128c20e43bf8222268217bc1e313820bdc1a8cca304810bde4d087bd137904460ed83270572192412182df2376013c0888c0e85bf0c9c32481db0572090c8588375164217448d580db009d0a0606281071321090601c803b12fd08e64de82158c8e2df20f1c7bb134106c643a899882831edc2e7801f27621cf42588ea90d0102b60a089ad098202b43078039006a00dc01d81b1138215bc27c88b5111a2c045f586170c3226c42db85c10dbe26e400f8603078e1b944de87b70e7a128c20c89a4828305044e081b1934a00e401b803b0ed2249c48f8b01183a185c3a488ae8283183c02640ad807200ec05689b102822faa056c0ad1382191c4de803900761b9430c814191d221e407fc4e9195902b63078767015a26b426090cf1ea5026616593ca812f003460e8ea101e22b2c1858f7c8127097412a8139025e10dc03b40799de603c42cc4057952608b454a40558a6e264a029c609076a2c7a00ac5551c71003600689e5002a05044fc400d81fe040c04c89fd00aa01e40298057012639b404b89e1002a27e400689cd0ade2774027854d07e62bbc60f89e901a64db44e840ff812600544fc800d139a272402689e507ca27d404b89e100aa01e40298057012638647364099802a27e411689f5012e27840498634812f276400a89f90ec2015403c805300ae024c736800d139a025c4fe85130cf241349fb84eb13e9025e00689cd002a27e419a87610a262dc2049c01513f200344e680ff13a20bcc4fa875f0c8a2d8c04989fd012e01e402b80530132015428c8e79139e4fda07fc01513f203fc5f041418042275207fc0ff13c2276404989fd001a273400a89f90c8a15340188e53139103fe00a89f9001a27343228b9513b1024e00689cd002a27e4322875f173a00344e6801513f20cd44ec4015801a27340d889f513b20ae44ea801513fa1ecc1b38bcd0735005600a800d139a07a407f805500ae01e4029809327ee1dac4938b0103c64fe464f89ed03ea07dc4ec8921036227d44ea88ef1732229c10a86df0df22c0c3d48b13077e15ac210851f0282279210ac05500ae01e4029809327ee32dc1aa800d139a190c00a81f705721ef41cd8745030e08e20f1c9d513b206c44fa821503c627f210ac3670821078e02a805700f2014c04993f701fe00540f481e31cda328436f8e2f040202244ec91eb036227d43b58921173208541aa91390d6e1a1c1a8894d13c9085602a805700f2014c04993f701fe00540f481e31cda328436f85b923d61dac4908b99179e0d2c5ff82c30d1a272c45e41e3836227d44ec89d5001a273432182b917fa1bcc2ea834900ee1ef40c68ba6836303fc02a805700f2014c04993f70ed6249c484809701321c6434786a113e22f544fe4093812627d402a807900a6015c0d881e31cd906c607f800d139a17340d8876b124e223431f90db1f4506c6346809313ea03fc04b809905ed02564908b99191a1e42049c0ff0eda00344e6864901fe024c04a8929178e276415c87bd17f227546d4913913a2407c1404015842a27740d880ff001a27340498099002a1db44f489270b1e223478642398962004a10ac05500f2014c02b8e6d0472078c4fa89d901fe1dc40498929178e00344e680950a420ae44e4804f0216090419382148473015403c805300ae39b40f189f513ba00344e68649002a4fda108c68f1f9906c60d889d483c703fc04b80990dca2d443b541b183c62f1c0d841e383c606c649481b08107020c03b41e393b2223c07f807900ae014c02a81e313fa1db44908b9917b208441aa83610f22274434682c505ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1d84007916309e21d7c05988b116ca2ecc45c886b116a2c041698d5b0b4a28345048a19142615344d084df0ee70f1c9d845a583da03bc18c830f0e960b2c16689948b1713c4169809900a20904007876122c61d7c4b48a7f150629bc5058a8b1446153418c804703da1dcc9a985a5036a085c41d8bcf16ca137c76283c70b151dce2a681010ec2003c8b18445117e149c0948acd026513c6169809900a20904007876122c61d7c1e18c0909e21cae2b7900114e217ee4ce8a0c89e31d840078bbd0ebe0f0c028824109e2288a2d2c1010ec2382452644f183da1d845378a0b008e0c640078a7f12d21c2c080832b09e21b7c9a985a5126e20f410b821904de0a922d2c761001e29fc2a68a6f22c61d543a8878f0f261a341aa8681253a496c2c5d3b1150113c62a681010eaa111449b879306aa04cc95b9365159911160f68047063235c441e88e5042e08646d7826f057d0b4e04c805104820b6c007876122c61d7c3bb82d3078630240f6898912d229fc5378a87141615343728319008e078c6b8883d11ca217463482190c32034415087c283c70c6448389371e521e4c0f1815182a203442d242d38ebe026408087bb06564b9c704836123ce45d41cb424185a6040211fc8bf126e149c457852481331d8400791630ebe1d543a893bb01322a0c1e18a751552470c54c83d719ee228c6b88c1d126e02cc395844481331d443aa93bb02020cac007876122c61d7c11f904d250e373c04c8b5311622f3c5b281331c120d840da84f11db108fe3a8875527760404195800f0ec2458c3af87750a32013c2c592871b9e026405988b1179e2d94120823f036a3b642788361026513c63a887552776003c278929d018a2174546424182020cac3dd875f0eaa274c10082410265162e19587bb0572162c12181a50402466c14d8dc485a714643b9415f8c6a123a080c75f14ca057c50f8a5d0ec2003c8b1810114be2674503415f82021d84007820302be0b4c2fd440787ae2c9c20385ea8bf7458c0b2896114c2297453188b1116a15bc1f983d70b7217ec5e78b65111a2bbc81885eb0bde07bc7ac854f080f09dc44842d382be04043b0800f22c61d543a893bb02ca29845038a35116215bc01882c512261f542a4853714ce0d54787415f8ec2297a080c10107ca0bc40af800f0ec20b4a0afc75f14c9040628c800f0ec21d7c080833102d21edc3c48a650c8e08b4007876102be297c52e853715de298a0d9c5e9091d05a61788a650dca458c52f8a61143e29742b781ed07e60f02080c00f0ec21d7c080840705e104063b0800f22c61d7c0808a65146a297c5318a1f14ba0b144cc410180a21d443238101163e2c8472886051492062c11685190eaa05a4673811e82d300743b08755224202246ee91c882031d544b781b30d8e04040b48d568367191c3db87510c0606cc1418c26820325bc28c80510ec21d5436a86c90316077c08f8101239204ca0d9c7b70c8e06cc39f49ad932228c24d4c67d1446356c542467d8cfa0fcc4d480b92686170450949a987e6280451580ef0b8238aa4d2cf8d1b0926860f6800f0ebe19f44ce8a0d141e15bc2fd499d87e607b4077831911b63f8445c874b207911fe1628abb08fe28245078a0113330fcc2dc934288ff0b1407789990b721d3c45e886b11620c3c23f81ed1441266651380b914e526561fb8fe093232a2c53e8a190172291a4c4c67d0ade44bc5498a0d11b61b9469d4777945a288c5128e19145102663bb9286806b00d404c4097806a025a006c00d15910ea600683a892ff00348464979806a00345ae48f9806a003447c411b806a003408d40ed806a003407643e1801a0f82102c00d0409253e0068b80810300d40068080879f003401a83ce929300d44e34915801a00d448a448b806a0034245490f806a00347c4409b801a026a035c00d006a01aa486c035001a476215fc035001a0afa381c00d0e0510b600680350859164e01a800d0b250796006803503c922de01a800d1ff10fbe00683ee915f00348f64809801a20221fcc035001a0fe2448c00d25e9221e01a800d1c091f9600687e48c9f00343274875801a40ea152c0350549210601a90068ff3003401a87f89073003401a8d0a901b003401a8cc6900b00d475347f3806a003456d47ef806a003474247eb801a44a23f4c00d22491f9e01a800d2199053601a800d0299131e01a84c68f9f00d400690088f9b00d40068ad28f9700d47db47c9801a00d44a747c5801a3ed21fbc00d07ed1f0e0068fbe8f8300d476947b9806a39d238ac0351da91c4e00680351cdd0f3601a800d0799002e01a800a8df300d43e546eb806a1f12358c0350f9118d601a87c28c3f00d40068ac68c0300d400687f28bd3003401a87ee8bcb00d400687ce8b3300d400687e880f700d4006807a8b1f00343e64517801a1faa031c00d00c513e600687e689df003456f448f801a3212227c00d1ccd106601a87c0801f1d843af800e83671d7c28c80510ee61d8400787610dbe06ca208c1850f6e146409287890e4a05e42d943bf87462a8460292590bdd0d46006803507e631fc245876e85ef3c0490442298ec6377c114423986fe08e2090c18301ee0482140c0db23f20482120c3611d2108e606d82fc83c700343c99045207506c62a68a92815b00345d980ac81ff0a441ca40ad933e) (ReplayFast.packedGroup 6 0x478a208c3d716de3ae21ffcd950f250f96423861e87031a4447889370bf90ce631a882c85cf033406a815e850f1c0c3b7420186ee1e5c3d14091840247ac37b868280af002453883d7005e247c4908b65065225b453f91632362152404b856b167212cc5cd402f80121da454a40098266298419c8355005e28940488a8d050e28ec0e18057152e002454986a1062633ca004c33922721eec1aa82871476002402b8a97005e28940488a8d0e160e041c483e517ea190454781c3058a0c4c1738d7717b21ab44a443e5805e014453887bb144a02445468e010e4e10443c48a0d0a26458c9c443818d6e12cc3dd802f144a02445468a3b0386486c1c08e01030e0e7419b8d6c872724745474385a43612c4259869700250e0632086f30e7d0ce653089a7050e00bc0488fda85b32f3c75c4287812200bc5308043859e002c19583611c124cb4021400980ae0244935800914760b3c530832b06c2403c17e9163018a462a004ca9114c202445468057152e00bc512800915263ebc46f885f11aa2cac1438d5b151d0a1e0178a2501222a340e1864114e2394c506831f27da2af2004c091151a015c54b802f144a25b43718cf51af2235457a8bcf11da24e44828b1b0892348c6e48f8b08a20d6423c848f108a224c12380090851015e0178a2501222a343b38057006613fc51d8a91038633d446f885f14c20d9c4d38cd91419045e374861e805f298408b822d0ece015c017854901222a3400583350f5e2dc46968e41235a2a4429c8a8f14e21a3c8628392822f045c547859d14c1045e54b8091151a13ac549800b0f6e193467880e114c100be08b8a0d001614641c28117141a0f945498519067202445468a9709d600bc54741178016045c51d832f050e2a5c3d68b9d0f0a0e041c9428794e2045c51d800b050e2a4c3db8d82850f0a1c0488a8d0a2635a453f4287822e28ec0488a8d001647d42ff8a9325362a3a08bca6101222a340698a711aa20a1c08b8a96850f024454680d314e235444548af50016368c5498c9b1eaa2a4208bc00b1ae224dc08b8da314c1045e0488a8d1a962a4a05cc3bb07fd024604887bb14c1008e005864b0b1a0cbc0ed865d0172013c08b8e71199246ac181837f2706182414683dd00461b620f9c4ef0f9502e60ed864b065e0a1c985409194c21d9c04884d3151d02465388a9500162e8405c8091201e28345129163133a29fa05cc00b0ad9024651d8a71152a002c5d08a25141a024405c8a7e8123293c54a80bf14e228340058ba1144a011c51d831f0416183c2898d6d03da0b140da886101d2142c286856b01223494548800b0b9e07cc72882d907ff0ffc99c44d3952a002c5d0863d0c3a134c188833714760b14506863d0b9a28940058b9514e2082c4db8651008e07a44304777859e40aa3bac06310f91dce395842a8ec3224c247475f8d1e298a395c8950c3d1be62e78680850701c47eb8283164119f62f48f6c8007000c28fc6e513061ea2001ccdf000630cc47840038bca226430f86e51c2e1324001893711ca2f0c64f83050ed5000e3c8878f02b209ac228851f09de000c21445fba55a10148894087881a021a2d2c5d10ba6036a2c5c1bf06ae41ba278caad062e290223fc0a10f1d021e0438aac882f0c5c5c143c18d3e1a74247428b9c664d1c5174253a3f2142a120c1d5082d0406129807681332a3c6458a7080f31be440f400fa33a1e72005c75f0202002c4a18f551aea1eec3b0800f22c61d5403c85491b1a0de43cf868d05162f2c85b82c510562dcc43c89a70f0e41444fb80d309c901e6080800b187a04ca005c761001e458c04c84f10016080c0288241135a0f04162847f00f215342fd8a7e88ff29bc538829d14110f0651c8a37133a280a03cc75f0ec2003c04c84f10016080c0288241135a0ebc29e807903da458c2c58a0b141211fc1f9867d0c8e0f0436f81408b1707b41018761001e458c3af80d30b1629bc48d8bad09c206d44518e51165626a22c5c031133a29c229ec1ed0406458c5de872b12d229fc5378a391416153416280d3008e218427080eb0fde228a03cc20317c621a2005c4f1013204043b0800f22c61d7c0058a7f152e289451d833514e20fcc03c858d0c96394c0278a0d2616236c0da88b117b2336203cca3b151a038427582bc801713c404c800f0ec2458c0058a39148e28dc4ac856f0a9a2d4c459823e8017026408087610ebe002c5458a23066a01e42c6864b1ca6013c505930b01a606d442e8b6b19b101e60709286801704043af800b14fa28842a680311412394c1f2864b1b9d002e2b782c509e2026400781010ec2458c3af875107e62d4c8189169172622c42e085c517b2002c5508aaf1462007c32586051ca606d49f8400b96ca2ecc45d856f0a9a2174634807901aa002c37c8899103e2712278c099001e04043b0875f15062a3c55491c3147e00c45088e5305a628a41f2864b14ea0af46b48a9885a7080c5478a83238600c4508818f066e146416988a3183a3614074916c85a7080c19b8aa9151e21740628ac2813304043b0800f22c61d7c3aa809900a20904278858b016622c45b282d3151e2aa442e80c502660d8495b42d381320144120858b0ec2003c8b184f10ebe02cc45a8b0111622d9416985a5144228c429e87ab15de137c3b98a268b4b026402882410b16)) (q (ReplayFast.packedGroup 6 0x5440528043192a283a021c4bb0e1616ec2dc81a31ffa070c3f387f519b215bc02140a58a9a12ec2728a3d146e280c50d85bf014a3b120a8c54d097635c427288d910522c4416282cb146e280c50d8b27014b070415f4055803e004407081af0012153425d870b0f7611fc594894d0d1a09e40528055042a256451e8a371406286c355804702a221d210ac47f0cb6326410a82c50ffe1ff446a88a31602087c0d140558baa015210fcffd17f61c4c3ed421592e22c444bf845d259902960d780091652253413c868d003e153423f865b09760044070870b0f7616dc02a93171ffa32642dc85c512e229cc5078a2712fe0afc22e84590d5d015600587f50c821bcc2898af68023002c05280550f6e085400885130cbe002402685d50c8237dc3798e7f067626bc1118c2f05820bd48b9421580aa1edc3858a35003e14645f8931d009a299453180090b7212ec2a683370f26297449b83d71b79015651a801f14d2015400c8133004202ce32e800880ab29a40d7878b001201542a689371ae23ab2052ca35014a02cc00c8589110502ce052801f01422fc40268d7514ba298c00482c516450296052865f03a5029600f8513014a02cc0fcc54d03a706bc00441239d322902059ca69132624dc46c8d6b14cd029600581d2803f002c0d780090a9a02cc289824b0efa029433c8a6903f2007c127856b14ca299c27e83e90245007e0fc80b30016144c3be8019014a19e4125801f149107e600580b30a261df4052867914d2381c2c6864b0032092c0d780090b9a1344583821f00a618b40da81f9045203e490e41f98a9a07e449b8859203228d4162933683f3348c53340a58166002c289877d003202940fc831e814b02cc00585130efa006412581af00121534099801f260e15c40528937129a1e3c948827906b217a410a897d07822aaa10ad0451a464fe2052c0b30496144c005878b035e00243be80190266007c2c493070ad6142c27e854d05a602943dd82150f0a07fc65f935501f6128c20485ab0b6602344668c6507164fd40ef8db50c150856169854d097635c427290f5058a1a4410a903885a7153425d8d7109ca285453c8a2d088a2a9200fc00b0a261df42e7801f0d8a02e426640b3835e00242a684bb0016167c20082d30efa1464189856f016622c45cc88bb129a114c3c7431385a6191c00587b70f060c443be8519035e00242cf8401147229bc5118a8314160b140f6853d175a26ec7f542d3835e00242cf840105a60c4a2cfc00b0cf2167c32f42d3835e100416943138016288c52f87bb0ada28e41898a830a7a397a169c0090ade0b4c178886885a7002434b8e190f1628a41698a648d2f386451f44018b9a18f4005840083f3173431e8b9503f1087e2e6863d0016467c727821f00a5197e51a8a070a9a00c452f403b8012153415e803b126e1e3c3508a810062283a01dc54d097635c442c88b309ca1e1c01d856f1416288c0e18cd88cbb153425d8993126e35c42728a5f14c615bc01d44e580520094272464da6ca316a322c77507b5187686d84de829328dc0698a08814f029c0a445ff92de0d3a229c2790a4e052c346852508a610843d486df0cbe121437c93f88bfb10343d444ff81a6046a19bc5b906ae287c1628313038622f44a4424fa60e4134795422d959a0d841679365256d085653b8aa3088a28aa0d1cec91441010e2898a0a8067010c09987ad09fe093c019822d03461d341628b11146a28dc5208e9907ae355446e85491a09068e01080090976008400491cb0d1a13fc1278033034628dc5208e0f1479068e127800b09fe1eb4010800923961a340d1822d042a0cdc53c8a7714ba28247e28d551442152419a803118be1e1219bc1a30f5a17f210ac7ad0042002412781a30016298c19b8a8118c24cbc10a45fd9646383c6ba8a6714262e8c9c48a2a866f298c5078d550a9200c210ac03303461eb400585130f0a1e6c19d41f9801619e431e8400834707e43d6800b0a321e1419b8b2d045a15740d1802119c64ca46c58acf031616bc2da8579096907e611687ad001614643c283370032002409984ff081a07e208ac6b1109102fe09c834c8087085428c80bf154229f408a8a3114322d845238a5b008629b208ac1150bfe085405f92590a2617f450c8a8b01de19140058d8511622d9496e822114d9045610a80bf1542002c554804d0b72002425d8513151604546048a6d1a7a368c9bc45ff8a32085653682150f760cdc00587848bfb2a5c0108a5a842b28645368215066a002c8a4421594fa02fc550800b14622d848068a46817f29b410a85ff0c8e3a2c53e8aa9001619e451880bf022a17f46048a8b16a6229445a45ff801619e45188215155202fc1108e531321085605f8a8b14fa002c31e85cd0bfe28c41108e53148e19441d78a19058a08522ffc00b0cf117f605f8a8b14fa002c02680210c7a173433c87bb0442394c5188783148e194450c8311258e08560f480ef27c102fe0058215017e18f45ca8a6c863f0cec4ff40bf8a26002c05f8ae514d902fe289800b017e403453640bf80323a2c05f831f07d22e7c27e431f8032286452380d314620c7c53e80470bfe03a408385fd102517fe0058513003202fc7458b9f0a1517f65188aa91d1622922cec2971fa114e663f876c89a717441db860285a30b444f944798d8e) (ReplayFast.packedGroup 6 0x12fc25e874917322d944b680e5151a1da4822892701c201ac27784f916020f1c26b8a250d621e3c0ca868d0c1a18fc54780810c2903865ec8009152a0c8c069878b12da138c273874d097a12fc81385550aae0bac1aa878d06ae14dc0358a2501c206c42aa855712da123c493890907c212942f440e197b2034c0048a9506460bac0da896d01ca2a34081804f0f7a0ae43248bf9047a0384258839b006e061c71840e586460f5c3b7892116ca039427140fb8966466a072cd510aae0c8c3b78921124e2f3c446897881c30ae40698a4f17b22d945e78009152a1ef407080e5151a0f5c4af84e30f1a409a072c2b90f7a1924205874681c3002454a832301a623bc5ec8b6512da35442738ef309c22a341e983c90e921d348138649019e0bac1ab87470e8a13e434686b30dbe1ac454881970ccd02ee1928e9a816b36a40ed8fc9222a182434684710eb60dfc94283b7018a4d9402790bb076615141008a5b19a2293a059c5a52355029615b8ba681170a8c02ac07b10a501361998dfc80870ae480f403b872a1ccc1cc40378f7a192415c82352185008e3138a28804329040698a12803300d444f40118bee400a005c00b0022008401b803b265a0bc400c80230086175402680b2808700842c4801100760cc401b87590086015402680bb0bb2175c06d8f0a80ab00ec010801901160022021c0110076002c9968a628077074c011851d014a00dc01d85d50042162428e80110116403c02a403b809a00242a6802300420044021894d08fe00ec1aa832b065e4b7c05a816280870084011804d0012153425d89371ae2010c052c0a514c500ee0268009002200dc3ac894d06aa0bf49b28bc10265008e01b8011001617340268009004624dc4a6835500760cac2fc822080471e2c00880210046038447280e48047002c33c802281cb00dc2e680210b9e1624008803b201e376a070c0370b9a013400480210b9e162483b4037802200dc005932d045a04ca052c011201e2a0425c800b265a25c416d8009050a2cfc11f88b30f0d022e2a6808b16521a84047d077150d022e49b8d71236241dc71d403783a600dc53180558a9a12ec0108a5d1aca29a2021c78b0fa6373a01ec54d0976359201bc011007618f43c5802100463bec00580370c421c1a01bc011007618f47f7803680771e2c00880210046013401d801902d100ee02680090a9a12ec3c580110042008c16d8a1f140e297453289611d6e29a4023844503c500de0088efb0f160084011800b11061b7c2068d3303f60a5c57181328043004400582f3009a0024010877d1a0e191c28988830dbe0504795856f26a60f0a010c00b00221edc59682f300421d5c01d8513007a00dc07d808b0afe21cc27e403d8eae46da01bc01105e61edc01d803700421d640058b2d1dd600f404493550bbe292412d8352807b144c3db803d096221cc00984cd01f100ee070803780420044179804d0012002c3db8b2d1b06403c01b85dd0142010a01bc0210022002c179804d00120cac80787b717221d645968d83131e03146688055011e24dc0f0803680430044179804d0012002c3db8b2d1b0600845c8832b201e010c0508055126e25341aa808f137e00ec0f08e090265023e03a8b9a80774d941aa8c5b02650086072802100220bcc289804d0012153425d800b0f6e2cb46c1803b00861a340528151011e04ca0a8c0752481023e167800b1b0642cc1a5825505761cfc36f8882804300443db800b1b060bcc01084b301c2054446c81650266023c6ba8a63192629720b2c01100161edc6c180a1011e29220a8c01105e60134004854d00161edc6c18937129a11fc1aa80b502650086072815100220bcc3db800b009a00242a684bb165a360c01e803b00861a34010415180220bcc3db800b0f022cb436f8725110600f60a8808b0afe16cc0b9803d242d0546009857d0321039600887b70016360c179804d00121534596808901ca1b7c700847f126e23943d490770ad6376c2898b7d201e1c940c840e580220bcc026800900161edc5968d8301ca0cac6b3900f056205443a1868d008505462d384b32731039600882f300161edc59680e10a2603943bc80110016482452440e58112023400e80fb08121434284904f20e1038600882f30f6e002c02680090a9a2cb45318a5d07ae46c44518c1d02c9029600882f30f6e002c0268009165a1dfc02a8937129a0d5453184bb14ba277c2dc8a6480ab00242a684bb11b235c44598c1509c2137c3c381b70bc61ab406480d110520b2c45b40438a9a12ec5948cd1126e23646b888b309be1e1c0db83d107b20f5c06480d114421f2453a403b814229745318c77041e2a8a010c68321ba1d0a00fc013096215f45c44011801600443dd856d00221eec00f800b0f16010c010833517461e1402690df0a26002415e9287026638642cd4021808600443dd801f0f16002c02a8abb02660084004803b09761534289824b172a07fc58486530c1e240407280a108fe17f40b88cbf058a24dc2b5857109463fcc46c881110ca266c28585fb02ce16ac11380e901f605f43e585e90c0215a44c580a3113620d422687150952283c0d08f6303e1015602a81af1fb1015651b8a43147a07e46b240438022007c0708043075e2aec50d4043835e00242a684bb003e00440708055126e24c446c8d7110b2))) (q (q (ReplayFast.packedGroup 6 0x306546829f00122a54549876b124e242438c87170d1a1a843728585152e2a3c3d285d50d0609ec6c640b18b76002454a81d30ed624845e7823480af030454987bd00122a5411480570dbe293c1b081a9144a1ea42b581d30ed6249c58080b1029e34440c3837319f106a615c8327072d02c602b8a4f06c2002454a822901822a4c3de81d30ed6249c58081a9144a053c0588187141a0926194839883530c9c0d440b180122a5411481d30ed6249c4468bab0182015c36f87a9016229c20a7ce0116060a12058c0471e9e1fe413082730549015e0608a930f7a08a40e98009152a0b6c4b6876b1242249c4948b99111a2f1c02b814f0cfe283452780b1094629c407d8a25008e2d2420e83e904921a341c289a302fa169c2cb810901d214244db42498ed6249c5d58921173234443c8845b02b221d413a82488163002454a822903a61dac0608a9312422e640a7867f149e0b3c506892716022eac3de874524361a34688879101622a346d4863b0d662894142ca8f1ab62a42058c159179e0b6c4b68285036a09d443a835b250621b43a4874b0b7e16f440c8635025a03ac98780b0850b05640048a9512da2c942f98a8f08b6190c43a8a71144a09261388e26829f0d548ad879109661a3490d405780122a5411481d30ed6247c60e89271756030454987bd12da0a7c15b82b9056228945388249029e29fc1308a0d00ae458c5468285151e0264897848a850b18ec77d873d03f61b1c6c387550a1d09860048a951c4e03bc52781b517920b3c1b0930e8493030454982b1056e12c4259801322b601dc527812f1781053e0608a93056223fc53882b9144a0a7c0048a950452074c3b58929178e249c5d587bd12da2e245068e27008e02ec0f481ed151e0c343b181091792361c0be814f151a16c40bf81c10a92208c68886ab09dd08d654680a1192506c60c68de48183002454a822903a608d4547876b124e2eac484892117322d9416d8a4f159a03043b18a7f238e40942f4886d11360924688879102b20d6c030827104ea1c6425c81b109522a346d48a250436389c2098a0d09c60ca40c780c5161d09260048a950452074c3b58a7f204a17a44908b9916ca25b414240c1949e0b6c1148235151e09843bb825b159a0d846d68009152a074c3b5892117322d944b68249204a17a443680c1050b1aa4353911b091d030616d8261149e0b3c0048a9503a61dac493890912422e64688879102b20d6c13882750e2206c436f8a8d172e46a41de80c084c3002454a81d30ed6249c484892117321c2c4b68a910b0a1a446e48d2322de3f340ac827108ae21d2124c36100122a5411481d3046a2a3c3b58927121229fc1248a910d22093e66f824b96661fe2124c2cf1b5a1754383423580122a5411481d30dca1ea43b58927160213ac546896d149e36a45128287045b07b44a587f884532a5c7aa8a9112862a341148009152a1b8c3b4891912422f3c4778cab0892337c4a08455074a10a444a87ca84532a5c1be8a9284473cd43b541d383a6293a0d4c6df0351074e10f822303a62a346d48a6083a7002454a81d3063a28320e9c21f0446002454a8a6114e2063c1b08c0f0ed22a4c49086a103a60b62111c009152a0c6c51242218a9211d210fc009152a0c5c51d421585723cfa107c2db03be298415c82078f7a2e9a100c197048d07fe0aa887483f31c5c388827708b213ba0f5c0090eda2a52072ca8f12422f645cc82c516aa002454a8921173232645b2896d03f207bc072861f02823afc1e640e594c207e44b68009152a07ac5128921173232644938b0112121bbc03689410e920c340728a0d0a422a4c82287e50e2d07e64b68009152a247c5688921173232644938b0116ca262c4a585e90c3e166424781411016245c3c78ebf08ba215c07941eb923e24845cc8c99124e2c045b2858b03da356c4a5861f108e05041248ebf03d60f320f1c3d10bce00d43ff41d38d42002454a8bcf1732272c5b281b512da31a43c883d712be324c1aa827525e6031417285bf0b7a28ec44887cf060603245308329141906c60048a950ed224845e786a11d7229c20d7c58f12fe21c4688835c8347138c97980d683231db448f8af902e7245c0d94171858a1db448f8ad112422f645cc88bd088e326418780e51416245c82a87c31f2103963b68929178e24845ec82c501a633646438107040e03920b4c2d504d9059e0fe8260816b0c9c05a4165839e18fc86b4163977e029a0a8c4bb1225000600380010c8905062a6896d0aaa13ba072c5570aaa2f645b284e305d60ba40e8819b06ae01be03784f881c3002454a80d316ca138c5ec84e10aae15544b680e502820382072c009152a034c5b2896d09c603940a0c3c914e103960698b6509c2155c2aa8b9906462f647a484f910f620c42778823091e03941748fb1033218d2072cc8f12522f1c069832317b22d9427085570aaa138c16e88bd03a2066c1ed80810391038619180d3157a445c17782c70c6a0d5c247408182fe3132035c8ef17b225b40048a9501a6039454683230e921d3425e84bf204e033c175835701022a4c07083d3028201ac3248a2481c32d940048a95064603843b64141836a25b41e383d30c1a13e4031868d0d661ac444c8a91032e199c3358485207d02065ec80d300122a54191874d05d606d48138357019e) (ReplayFast.packedGroup 6 0xbc4908b9919321e4c27783551b5a07ac105846525d203940d7c6df0dfa06ba0f5c00f0dbe07aa105c0571476003c01b8a93029e2a5c058869115221b7c3508a8d0b9e293c070814100d6063c017892117321e4c1aa8dad12da1aa43538c9909de16b4249846125d24ce40d7c01317a21de43b1906c81c3002454a80371526003c36f814f005e1ea454b8927111a25b405886a90d4e155c277878d03a6015c51d82c516621f2c3e184dd1e2101ae0048a9500ae28ec01b8a930d421a9c354896d141a082c647892116ca2e645ec80e100d6326425e902700c61e3443e83db09cd053e0a087b50f3a1ed40a08d8d06f21e7a0a0c009152a1da434680b1152e00dc549800f0dbe015c51d8921124e05045e78909031a2b3c5d28a91151a33d466f8d290e222ccc04541418d1a02c454b87b5006e2a4c00786df124e24240a085b109461c3a0a0c7b5218e3632058c0371526003c36f80571476074c0048a951a221dac4908927173224247a4879106b2050201bc00f00122a5402b8a3b0f7a00dc346871f029e2a5c0e980b10a9206bc2d88c53030e379436a8b03151a35d44998ceb151e2c2c16e84d7206506be2b587d7001d053e39087bd0d962fdc5bb8dc08163074c01b868d0012344454a403794e2015c51d8009152a00dc54681af151e16e40a780b1144a070c11140b1806e02c454b8a8d0f7a083c02b8a3b00122a542a48229141a0f5c30341af80ae28ec0048a95062e003c3798a91006e02c454b8a8d0f7a015c51d81af041f09ec3d241af80122a544b685491b1a09941eb876f12422f3c5b28ae10d322032058c009152a2a3400786df03a61dac3d48927160206bc54786f3016106be2dc92bd00da1fe201bc03712862a5a00bc2b9002d00de01b8a910f7a003c36f8009152a015c51d896d03a606bc547863b09f6061c3d4876b0ad624844948b99178e3d0c52783730b6216cc3a38549057234443c98a250d3a0d64277882302fe3d8c50681eb8a2a2f420d7c1d300122a543b585c1001e1b7c4938b0117ba184c1f880998ff21ea201bc5e10f7a1c2c00786df00122a5402b8a3b12da196c7a885cf1c022a5c0c381d30ed61ea4490856b1732293c1b985b10a921e4c1aa835906ae06bc1cd8dad089a1c9c15b820f0c09003e02b800f1526026410f803703d62a4435985cf149e36b45ff868112de020c1a682d7157e182a0f5c211152e07ac1158231151e003c5498099043e00dc5128233a68a249a118c00f1526026410f80370f7a015c31d84fb0e7a1cfc25982b700ee293c09785ff1d2908ae0048a9504222a5c0078a930f7a026410f86d5031a0e6c398873505621a3432d803703a6015c6888a4f0a9216c42b588ff1a4a2a3c3648db504561d5461b865084570d2c6f48ddd002636dc24d421f84222a5c5468a71043e02c60588a90843f015c51d8211152e003c5498a8d03d6293c4938bab0132074c3de821f17fe08ac12d8255096212cc1c2801300ee0a7c15c873b025e28941a681c3042616743aa81ed072508ae5ff8dad151a002439e8743053e0ae451286550386084c2ea81e90d02020c1a6875505ae0eec31c421f80ae28ec0078a9304222a5c53881eb124202645e787bd0d1a37940c6839b0572402c5124099801e2a4c04c84b32272293a04cc35501321a341088a9703a600244998a9481330d540078a9304222a5c0e987bd00122a5402b8a3b0e7a1d0c15c838f056228943b58ac51242249c48f854917322f645808c1d0b621e442b588ff14fe026454681c32116336c26e8586813325b431d8a71151e02647968c0107e61d24262844f0c2d08460078a930a5a293a049c7350735003e0048a9500ae28ec385800f152e024c5488943151a16ec3478585029e33a43b587a9037a071449088ef1fee243c58d414f80ae087a049c00f1eaa2a5a007c057147607ac4908b9919323d240a7800f00ae07ac4908927173224245278e2f04221a343508a8d0b9e1a04341825b046a1e4c1aa8083069a0b5c269843d157e004c3058187045608cc11883948107096c12a8093002610cc8508082846b25b435384ef17b215243c680571476187c23b86e900262f444bd8ce10a2a2832108cb990f1e0504374855512da06ca0a0c009152a074c4b681410f51053e0048a9503a61c2c02b8a3b12da2a4434881eb0b0a24844938b9912123d246e48d2319be0d640a0c14108ae1c3a0a0c4ef0f963f32060c6670cd2171c22884830ec210a2007c70b0946003c54b81eb124e24240a784a300122a5402b8a3b001e2a5c0f582110182074c7e686e912422e643c883590f1e3d240a0406b80d603820a0c1410c3d08460f581d301c907ae0e981ea829f2a442c286910e1d03062ea870b0d1a4da4340400f80ae28ec0048a95062e003c13d8009152a1ed4251870b029e0e6c0c685a300ee1e9436186d1152216141088a8c801f1c2c2518009152a09cc02b8a3b062e1ed41598d8d046a003c06042358e16128c13982ad050a28345bb838904690a1638584a304e61ed40c78333073209ee1b38a4e84e7015c51d8009152a0c5c3da8a4f06ce250c06092c084c31ed45bb8935072e06345d4423580122a5402b8a3b06461ed4251870b00ea12b42368461029e004c1b3818722c20e743b88585053e2d42114c7b50ace36342b283791a5d053e2b2846d0f49)) (q (ReplayFast.packedGroup 6 0x2e2224fc4b3063e0b4c2e087bd066212ec19787470e7a0ac47d38013093e0bcc2978b8d1ab60bc416588e317122d9415f82dc8a07140c1984657897601d415b82070a0705f40c782dd0632034416e850305e5069e0a3815f06561ef405081330d1a18ec27d8187034e029403b41a78656057c050868d026618ec27d818701121ef474a8d2b034e0f748c182d702ee0d4a316c15f0f7a028418f832f0d1a1b7c005863b0e7e1cf415b84b30fe601dc0a383c0806300c4178815f01421924099868d0c5a17341578c3100260cac32ac6490f7a0ae40c38bf9174d18b60af80a10c9204cc346832b0f7a0ae45fc87092272268c316818d1a0100c60af80a1026600c41728da9065500c62a680308ca7148416e403180620b74328c521065504c609883da8c97168c1984647862a0b72322c5c107e638aa320c18d0b5d18f61cd8397031e0c4a316c7bd0086192415c8aed009e1c2414d823c8bfb0bf418081db066d0be62e6863b05f2180a232c3cd0a8211948d041fd85ae004c29981fd0bf9189e28c853e8c4304f41e642af8c7e173437d81f7055e18cc3a083e50c05181632487470e121cfc14c834f069604dc3ac8c7309310ad615a8fd68bff262c66c80f28ac709143bb45618ac615822fec0e306a517ee2658dee8bf31a54349848e8b4718ec2d145e7857e0bca2f1c8fd05a1177e210853e8ba3337c18645a78ba21d722b0c56100ed168e6ad82d28abf1ecc847451b8abe146c009459f8f3e1e742b08b768b3736bc42045978a7e4b1400445958bb2386a2c6ca690ebe299a2c4ca87150a1a445454585863e0c3434782c082bf0c7c348830c815f22ec1af8913059a057c05745838a9a12ec5cc88bb1869160646587688af736b405f457981e21baa248cc3f0a420a2a23ec76912422d9423e8bd309221fe222cc71108b21c5a1f7c18b0a8616b2143c749050d016e02d83ee877f196c1df40af8e9a02ba05cc403017107463a581d089170fcc24545778976499a0b6c07102d909ce0f5827280071a44001456d8eaa1ce22b4c8150fc511ae3b1846a88ab1d8c22a454580e2200228ec51d0ad1050e28e814288871474221444b8a3a112a004c545001114fe29f80088a8315040044565a5b20022071c0e30011030e0618008887710ec00445638ac6002229ac535001114ee29d8008826304c40044137826e002209ec13d001110d621a80088ac31584004455f8b0600222aec57b0011156e2bc80088a8f15dc00445438abe002229ec55d001114de2ad8008887f10fc004451b8b020022218c431001111062208008887310e40044519995e0022265c4cb0011144e2eb8763003a100c78243ef88b623e2107c20f07dd0efe2f083be83f3009c0fc40b98bb602e21e7d091079d14362a68f2689fb4b8418643c386fe0f0a278c7bd169d098e039826282db05b46bd44d393ce0b9219ec33d05e9133649682f4854b0a94197449b8ec63bfa24cc6491a2d0b9e1928c4a81db0094173405980b203b2249c7b51e251216193915c890700a445b4475804e2242235c5d723210ea601383a881bb174c06e44638eb2395222ac5d51bbd0ee623183b888a7175433b40e78baa039a041c25d0105114635f8bba889f1d8c24c444598760cba219cbf70db510362e690a48817450417844099d560bca200d2ab05810fde4a2813287e32dd419743e5876a473a1f0ce3306610f6e2a18008879b151c004415d82ba11aa1e1c0771d3a495c93e81e08017002c77c43bd801613c21ddc00b24750a2e005828a801b002c00643b780162d9a1d9c00b1e350ebe0058ae68727002c8b5438f8016369a1c5c00b11850e260058e9e86f3002c9a44341801648ba19fc00b24150cee00589aa866f002c1a0433580161efa198c00b145d0cbe00589808657002c535431f80162ab2189c00b067d0c360058ab085eb002c55a42f3801629ea178c00b15110bbe005851a85cb002c52242dd8016285a16cc00b0ec90b56005865685a7002c55342c180162a7a15ec00b0cb10aee0e692e2854b00a465a8968815f02bc2954297885614aa008c0110c5d0a1e2de85bf110d0a16005915314d509f60058ab5155e2a845599259211109ee164815e817f0b5c05f42738d06020c34042478bca240a11ac4df09c2034445b42318016335c54441a7834e09f2115c3e5048d00ce01a84f88017002c01942298b3a0d3a111c49f092616b210fc4c126c213ca108c56f147105a62ee8168841f009401382ee826704cc52c415f884e108c0af420ba07e19a20f5c5dd13b500de1fb82c9006d074e3a485e7187106be16486b0829f1d2c308814181d61fba072c155190d00260048a6081c30f5c4bc92f9187230a406688f90c9d02c633e884280d73d3474a40578bd23ad441c400f8e7e16543a04009801e31040044037898a22f2017c6a71665002601b8a9300122a5402b8a3b12da053c54b81d301621aa435380e100d613bc017406b86b22b12017c00f0dbe00dc0a78a97152602c43488a91149e01ac35486a701c200bc89c80e5151e1bfc30f8dad0f522ef428a81ae81cb074c01b8a9300122a5400786df00ae28ec4b6876b0f522b14493835912122c04277848f109e1f2c2f48717129607b4151402f81c205040a78a97016201ac02b8a3b001e00dc54981d30d222a443508a8d0b9e293c35386a912da) (ReplayFast.packedGroup 6 0x30fc34683bb1ece1da4493818f0a2a2424250870f0f52128c2b5865727ea16b2032c28b07760c44172831505ba019415c86d50d8e062434b406585ca0c5416e807105160eec188818f0242004c15683950266140434682f506aa1e4449d8931126e01941dd82e5062a0b740c7830d058a0d9489c8fe708da119c1de8cdf060e15ac2d68515076e0bc457c88291d4a31d42e483db001a04a406687ec82430eec090821d0d7a1a5210ec50102420a3403282e5062a0b741dd818f061a0b1414583bd0db2337c2368467060e15ac2d682f30a2a0edc178864506f60b4a090c3bb05160b9418a82dd061a14040c78311259e04847f38077077a4fd42368cdf026615ac28185ad18ea1454178412187760c44172831505ba063c1458071061a14041ca8089278a087428a88ff22ca048210ec2f1043a41dc09985430a05087637282d30c7e1b7c2e787a7026604bc608834d017e1d544e1919f248e0874304450187761b3c145831104c113c623684b4846f0acc146901e80e30eec1458071062e250c52384f11ece256434682030a020ef47f381470ed212b44908ee3173218fc3c78b290a92156c21f8236895b1da44908927173224243c89045095a1c42280c071062e0eec1458943148e30fc0c784f11ece2564101865b0dc64f142508077089a1da43f88921124e155c5cc89091b9245bc256c2710fc9128614583bb06220acc146839480e313c414583bb06220c3417282c5062a0b740c78071174a3f9c1de85010e020b4c7bd869f00ee4fd425684670b5a12841db83e920bd14061dd82e5062a0b740c7828b0622140434fc07505661a5a280c28b1fce0ef45d284f107760b9418a82dd031e0c3403b93f5095a119c7bd85ad0a2a0dee31f830d05e231d411bc53f044b140428c41659e92123a038c3bb09e20c34346828b062201cc03886af12861b6417a85cf06f60bc4112822f05a61bf40b283070cda15bc6c28583116108be70c85430ab610fc34f4225846e08bc11286c905a604cc0b48e190cd91b262e786fd00a618ca1bdc3bb0516250c17a82e5062a0b7416284770a2a0dec1698133227236b433684bb1652153449b8ff31ae217142e18ef300190dee31f840501e901361bd804c8d5f0c441dd807305ca0c5416e818f0d2d13c614583bb06220ae432486af05ca0c5427882dc8d5f0a2c1dd82b9062213c461f469f87b604dc0994697872a1a5689c81328d2710fc34046878b9a30c233cc0770cef04dc2a0466d822a1464330c43f0cbf156c29f42238b5a12d424682230d0d197628a84d08cb310e429f46578f6a36342da464b826e002231ecaa50d222aa2190c2db06420f82316c6b1113d189e29e86268c4715246a3853c8b47038c2a0452f87ca34aa1c5c52d0265092603a80710a3905f600e85d708061de41e24145a0ee0bc208ac5370a8601da00bc7bd002d042e31d84fa80631a34099803106560afc4a182f502be18b408a83610492051410c810a828b14dc2a181750289042e16e82490bce13ec6d4833105a607b43de831f05e6483c47488eb178e1f640be829f17f2042a124cda906620d84167831f0c76192c16982f311d607b43ec821905ba011c18c8217036a4ef4180421986c2081e3de818f049105f602383190431042e1798da906620d84167867f040e0b740be818d008e0c6403b810b03ba385208ac32b026600c415f894305ea057c3de868d022a14dc2a1913900ee0adc0a286490c7905163de86230e8d045617282c500620cac09982bf12860bd4316831f0d3e057c197868d0a5e168c16e8ce110b62c0447985e70716063432584fb05a617040a284b709720bc42a385410a7e04547758bc507d214443a88653a4b637b2325c6490c950e2e2f387bd0b0a0e2c009913905622fe41ce86490625179e3de813d0aba061c2a084cb075d168e3de818f0b0a168c009855d0a0616c425991388b470bcc0c787bd05622e9c2598f9d25860edc28a82d326fe0bc22c2c4b10ab616c2297c03105ca0cac09982bf12860bd40af87bd063e0cbc346835506b20f042f484770716063c4d180130a0704f42ae849f869a1d6c2a0438b8f7a0e2c0098655030e0e5e189839887170ac41cb8313055e18120cec2e505160c543294115896e1d2425f84bd0a7e10843368fcb033a045215fc32b006204cc346838b0b0a14f42af41a79d82038a0b6c53d13d500c6195813300620bd434683671fe902be4d18012806312ec18f832f0d1a02840af869f0a9a00c4198832b034e0f0440c82bf02da061c27d80ae82db0c7c09984bb0142057c34f854d00620cc40d3832f0782206415f832b0d1a127c2818b6511760d7c29782dd02da0bc42b785270a4a04ac330897282db13ec3c58c8102d914be19785e68a07069c195831f0d3a0cbc34f84ef1046057c09984bb0142153401883310782206415f868d093e13ec0bf878b101e22c4179850305e2144c640816d05ba0c640238f6302120b940748efb027205ea0b6c0890f7a2e2428a84b30b5e05b428e45038976012c2f4449f863e12ec2a68331065e02be16981ed015e238c64f42bf865e18ec2d182d3015e238a0d3c32b0c5a057c3de80310662153418f869f014212ec099832f0d1a051c0d382d30b82195c03b84b30a06127c2d18b8d05e6238c16282cb0a5e2d9417282f1057e0d8416e89a311fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc211dc7e50f8613bc38b87df120e012444541f382420bd4179830d05ca0a2c10184010d4207cc6cb870f05c6241c46c8eb883e70bd435082f3065e129425381f304760d6427783058f961ea211dc08b1b3107ce17a86a106ae07141c784d480bb048417a82f3061a0b94197828b040608ec25284a703e61004350878f126e24e446c890900f617a43888853054601741c7894e83e71ea4090830d07fe129c17282f501b20eec197803b05160c441c984f1060a103c4718b991e9212bc0f9440f8976129c30c840f1ae224dc7a484af0f8513c6169863f09e50e4e09082f5061a03641458311077a00c4691893712720c14472890907261c4431f84f1053e073a1ffc4a502420bd409980d90776063c01d828b04060c4426883bd0062348c66f8937127215ac472890911e601ec3fc88531c160b4c31f916f053e0a8c34b81cf04ce14dc28c85df0cd108ee09082e505ea03641dd830d00760a2c18883fe839f073c0fa823a89e70b4c09984d102d213c43d44169839e07d40b442538a2a23fc12944f18ad615bc178851504a71de432e876304a50ffe099832f040632fc01886a1058213443d4857107fd0ace159836304aa4d02268c5cf031e12442618363259d130e0c78115094210e489c807100ed12869748f5f002614642ae853e892310fc2a28f5f0cd90ffe65f86a90d4e01ec30f885309de0a8c1ac83ff0e2d115642782a28817477430c4183a096098c37e8013030603dc09e817a84c7412c2ea81eb0d0210fc2208439002644e405f42118baa1bf4349412184c60d5414580d907760c4410a80d90776063c18b8a3305160844523812104c60d5401d82031ece1da44908b9908aa102c28a84570d4243d4200904b00ca18fc00984d10af5115e594878f0996151c2a492ad0a7e16b4202936688ab1da44908b99208a2d94519835512b2267c0568875095a2ca413286df1dc204542ea807107de1a02108c26306aa0a2c01d80d9077607663da901f0f4a0acc6c64121862e28fc0908f6703b210043b4892716020c145f441d9862e115452381d9042201dc0a381211ece3b8c13189590ed224844938b99121241143f58b0510e9115622a83bd1ea20eea108c21108aa0ef2108c5cf062e04847718a3f04c60d544ac8769124e2c046d787a914660c146d686150c32252c30085c307d21ac405183dd086e0f143bc82110a310766145831704c60d5401d83bb056607641478455077a09545194455862e04847718a3f0ed2249c5808305241d1026340834907df10e403b43d591fe43e2131c31704c6291c06c83bb0622063c3da8a3306ce0e621bdc7b50a7a1e92131d3190aae15342aa854901b20eec18b818f0f1604847b389590ed2248448f8b990f222f9435484ef046e102c28a84cb0a8e16b429f84391f0108de565861e838f17ac2f985bf04ea11d201dc3bb05160364290803a809b0ae45fb87b30099036661f864705c901962be840508aa4ab40fa8778807708dc01d828b077601940c78515038e0362032c26300ca0bd411b85150776063c3a484b7007601941868401071e12ec63d85470a9216b429f848d09e1098e11b803b00ca1004145826307750c5618a801284c7063c28a80d9038e098a18ad14301cd071e36181c684c70bcc18682f5068235943b185490a9a132c2a385070b5a1014278426181e2003211bc06505e20c3481283bb00ca0a2c101803b08020b941788263058a0c3434683110bd2187c426823704c212e43fe8af5121217b438c81c5054509861d986c104c108de1dd806500760bcc17282c5061a0cbc200868d0516129c0c787b5046e071c1db838f1f7a0ecc38a8acf019a051c20881c509dd098e17982c5061a0cbc34682f504c6307481285e90c3e213418a82e3037a07143c882a3126e36641bd882909861314006437b8e921c5407887a709e50c5618690250bd2213430f82f505e60cbc346838f09aa17cc1ab8359179e0a8c2778905094e1c62131c8d512621e441718eb880730bd4162830d065e098c2a88553007224c47c784ef022e41da01ccc1d0071098e2b784c10cb60bd418687a91fe6232436f86e90b7a10844cb844d0ee5087629186ea81b3063c36987b5046e1b5c236865680e304dc62d816f0a320364220800880cb0194204831705163d9c1dd818f0f6a08dc0e380711eaa3b820e3cd8d0f6a195c131846d00ed01c6145831712b200ec200868d040614543b48a391242249c1eb84b9179e242465a85f325e61c3c388826f08ae1f92032c4090ed23d9c1458317148e256401d84010d1a080c4908927179e2e64484878f0f22056403287190d1a0c5c523803b12422e643c8878f179e1004701845702b2256443a406584e21f941518cbd07aa213c2df81c70be500ee1458065062e00ec10e86b31dc618fc35d8a47077630fc7f381890d7a01c43468311062a1da44908b990f1e1e44594854906aa08941cc8a330b2219da18ac317148e0a2c1dd8c3f03120c4425a876912422e643c88b2906aa0fbc1ca855d055a004a10ec065062e00ec770812189220eea01dc065062e2564145868d040600ec3598fe70d763d9c0a384ad148d00ee032831706220eec61f8a3300763d9c183868d02421da451c87a919da248449387c516ca2e64484894310de2f94388899f04e20d6a01dc6d503120d9401d412180ca) (ReplayFast.packedGroup 6 0x1fa4149458d8d3216322e9c029004a009c864895887e30fc44ac45cb976625a21b6c36d0f3d168e1648483249617ba2cbc1c3097616ec3b790e712420b1c1648bcf16ca34a42f7857b09051636694848e8af712ec2a7914a8a6b1ec4283c53d0996151c14644f78b763f9224ec13d0aba150206eca490a5a0372236ca6714c6297c79e8a34886f28fc7f48a1087c72d7c52143d98996151c283434788ba117c67b43439f9a42244a083d90cf90bde2de80ec833319bc7bb819908d900761b682cf1b1a14f4653912d003a036c9de40dd81ba0caa0efcbcf16ca22f49258b2682db129c22f871881bb292406e8a5d05ee0d1c3b481df0f5215c425d86bb124e2c044908bd912c218040b68a6500ca0d0c1e38c291872152406689eb14690d0e2e786bb12ee180c0da82d503b60eec4638a3482db037452e82f714d21da448f834703be1ea42b885991016187c2f2907714be15ac0c084bb0d762b44493890912422f645b289610c1e05b421b904b077628d437e82c5002640cc1a18c2925e64be42a484ef140e4bfc28a818511890d0e2f0865b078e0f244bb85cb036a00140d085fe83bf29a43b4891f183a248445d834303bd0bde5248a6314d20f5c3b4891f124e2c04484892116ca2f3c4b082f70f5215ac24e83e3093e12ec2b892f30bd2123c04d871104de3ae21f1c56b0ff20f8c29a8a64893b41dc95e83e314c90bde53489610dbe3adc37487a70baa17a4495849d14be1d8c27b82f7093e12ec51a92f3129d127625c809682db12740b64437a0961d8c2e78e2f23521de405c86c48687173c35d86df1c5e1a04341892b24b636344bb8f0f036a0d0a0efc3470b9e1aec32d86df0dca1ba408b8e2f0d0209cc495889524b62ed46c689770c063c3c0ef91330c7e113421b8a830146079227bcd8d0a8e132c0fc8541087204dc03b44b58aba004a1a1c35513d60d0c6ff906f1dc50f8e29e85d5096a24ac1f144b58dfe1bf4009813d07b610e43389134893f12ec7404431829614aa1f1c53d07c610e4220913300ee110c09b8c5a87c72c7431343478b9e1aec248853d068e128421c913286e31d2c16282cb2506101a123c2470de10d1e29e87a2868b153c49240dd9492037419541f98a8e14f408cc4cb0a7d03765338a6907c612d408c8a5d19be15ac06e803b0ed224845b28b3719be15c425d86e3124e242478c8bd9146a0b141af8e6b0c3e18042f486b11de60334463854f05d207e4138848e81bb13dc29e84cb093e1e8c29f854122660dc41a2834724b604f421884351bde004c22185d301ba0b546f644b594d204641f186e30ed224845b288ef093a27ac0b6868d218209142648a6487c729a452e876912422f3c6ae416d93d62e94167836d1bfe443416881d507c5050e2e08aff0ff10466195814314ce297c3b48a69088a14f408c84f719be15ac24f87a306aa05b4490902509722f6401d8a35058a0d7c74184b505d1127e5d28799026e127a25ac61f019a1baa0b6c119028605b224ecd8d0c4607746ec416d86da05b45d28495826e2f021f1c2fb01be0cda08cc32b02320cac531876912422f3c09183e30ed2249c484892111de2f3c2c685ed038a06f4660846d192629da236ccdf0dc62ccc2bd41198ed224845b281191b1a188c06291708233298c1f1876914c60db43d1868d12422f3c16785ed036a050c17d89570232395c24e836d0f460b3c24a81130b5a11b425a848d0dae44b43134495a17223f4221c5190b45046608c82ee818f031c0758104835f0b1c0d743ab892a110a0a6c007075605322cac763255a142c201859523f110de2ed84370d010a2e145813d1c0115f62538fcc8af708ac58d4475833211d21c6c0091d1215020a1c38d14bd007600e8bc102860224830443b8876197a1c6c56f071914d62dc86e71699148e509802106462d62280cc7705e50dbe0998d8d0d9a1ec41b744f38f8e0cc2146c79d0f420a3429f8541161a4c6a278c43f0a7d125e018831f05e60b041c78ad50a51056e258801d05ae388458e825d02b60d9424b8fd30b6101ce00e8e21163a01cc221409f8b9e177404f44d58a9a32242bb439f8a6e04548ad82b70d722edc1cf440fa71a165c181440188721a221ffc2fb0eb21d6c305925b0b2d05de004853f02ee235a1dec54d119d0ede1398acc85331c1414c877687270d84108904b002604f45e0428b826e067471080e2833b11042ed86808243176469b403b824200ec0ce83ba81b310e499c403b80720eec14580d9007607643da8fff0f390c561088439220a002429f817706290c1e12a92a90a6a49a202ec97300b901966d7805d0b861ac202ecdaf121a184a01cc121061a0b9401d80d905160eec02e86df010e1b94169823b08020c1c01c851500ca04cc28a81eb20961de41ea403985ea175418686a100710c1e17a830d0d4217543b1803985e200e4131813285db14541ea423b8baa18fc340925b0baa180a0f9c5cd044a4e5c29f405d80ba152406c83bb031e048417a82f3061a0b94162832f00760a2c18881f304760d5c7a486a91b3224dc6cb826f10b222cc251830505da1ea42b58307026616b41db851510520bc42a680cd1f66134437585c9077908ee06c83bb02420bd4172832f00760a2c18887a90266155411d830505c7155c277423b8aaa0cbc081820304760d642a98d9709a2)) (q (ReplayFast.packedGroup 6 0x284c79e8a0a809b1db44908bd916ca034c82d87b909c60744026436d803a3014949867683f3007401d8a4712b228f46338a41140628e431780a101de245c4c689330eda449c82a8921059a0b2c5e788ef10ea324c1358e3d0cd5048e09e85e71f9e045206ec01d156e2c541b6876912522f1c77b891f12422e645b2821f1f1e00547d6848f15f217a2026cac1131a0b1c1648482803b03744a18123003a0132091c04d06fa048a026c0dd1eaa0e2c09182c105ca0ecc091830d009a0cc418f8cf511aa23b401884490842101c25c84bb03f20bc2203c04d09e50e2e06e8f550716141c0268407144e28ac2b38a1a880f13dc203404b8ede427448f85c70b923074078804b0c29148e0098187073113de2968a550076165c51943778bda30842b142f985f23194695421fa6ba070c3e8404d8c4e0ddc296837706fa0134526853509ee0ddc0268523043e4924528421fa58e4a2410f45358a0e0dde3138123009a0bc427b803105820c341bb82d3063e1b84249d0c505e50dde09185f105ca0b1402682f109ee00c41d9836f85820e3c969428d85e20b7407782c501a612e445e874f0bde22c442f8eef20b60ba4135822a843f15bc10f404d8cda0a34313804c851b03743d98377179a20fa026c66d051a03740c7804d066614542498f9d240d0a361b7866d09ee0e2c6ba853500761dbc4908bcf0976152c45e868d051a2c422a5cb6501ba12ec45e8b11258e157c2a4862309be0f5c0a4450781ba1ecc2cf86cd17ee1584628436f8cda0dbc203c52d14a10dbe1b7866d0a46037433787b30406101c28345238a420372037c4bb0ede3834490854f0a962f6466c8ce104ea01ba203c03b0976148c3388407146e19de1628ac0880f12ec01d876f07ae24845e78b6506be1a6459b84df23ae153c2034671a3ae2902291cc670b7629dc1eb852286df0374336836f0f66427c099466f81ba1ecc37986b512c519b63368123003b007409945f181ba1ed42f8466d81ba250c06e8f5502460c7c1d9803105820b9418682c505e6326c59188d503f223b4210844883130ca40c480df024d197e1e984e68caf173c18342978ec60a5a323c4cb0a3613c20f1c76b123e0b144908bd916ca2f3c2b8849f0af612ec0f145638dc6158c58d458d8a92150229eca990dca340a278c4f10a8204f400944fd953629dc010895e891329446498a4a8173132c22080b907890f8677583cc86f71c542f5436d95f60f821b3c6010c3e1ac4277854b1de5048e06e8943024509be13784e2824713dc09143439406286c7b88a3685530f5c6d8826f929e0334402419982b2193a091c1231aea4ae41b687691242249c5e78b011826066454c8a9b1a4a206c56e81d9890e0a4a0ccc36d0ed224845e781d9007606641a180dd0f6a0d9c25d826e8333048c6ba836d0ed224840ec8927121223bc0cc82c520650766091836d0ed224845e78d750552007425d84fd06220d0a091c36d03b200ec1f8876d12422d945ec8123147a2c4454d8a5119be0dec2b8857b0c3e21bc24484bb1cd60d7c37544898f16033446382e904ea0d721bdc0dd06ce1ed4137c53d0f41048e1b681d900761db449088ef16ca2f3c091826f1a9a12ec1bd426f83b209bc9638f7714a909be0ec836d00761db44938909124223bc5b28bcf02460dec8a3849f033215ec01d876d123e24845ec8bcf07e20b140f1d0330c3e17a43008715129e078c463419994823b848f2866f0e2209bc0cc437b81ba0d9c3da853d03f2151c265837b0c8a1a342338a7712be3e0c01041d9803a294400e82a906da1da449084bb01ba0ddc244831109fa16ec18d831d1456284c3cb81d889fb2d945e780dd06ee22f41618afd05f615240da92531c6912265e7834394aa1b8c3478c9b06850db64be8a9d1556122401d8a43058a0db425e8a790ede0f5c4908bcf16ca2f6457086991a521ee440680ed0b1a056427e436d86da2a72244ca57003b03743da801d1aa90aa606e853d227d023e543856f011e0aa424482468c8b337c224856b0bbd18be25c8a3886db16ec53c876f07ae0bde0ef89208247048c29e836d01ba3d5417b8a9d0c5e2a6a17bc03b0c8a0fc417b464594862aac2b3c5bb23ad13de7aa80dc85ef12ec8a3876d123e24845ec8097058a40cc30f8715019a074c463412381ba3d5409140f181e2361204bca390ade025a146c74b058a3a1c2f5412386da00ec3b78921179e048c27b891f07e20a3425d82c520663abc63a856f012e2a6a146c36d00761dbc4908bcf0246159c9638a51225615ac3b7892101ba1ed4761828d06aa2ddc25b906f166211346b09033038a0bda2b3c0dd0f6a355227bca9d1556483427b436d81ba3d5432285490a7a0074528912b097641e42b78a6e803b159c06e8f550f6a00741b64645a27e0372317cf9f19bd189e4a180dc8bdf457c333407996ca17bc77980788c2b1bac30f460981da074c17542978baa15b431786310eba10142ce88e0814f12ec5b284df07a2138459b849f117622f4304881d112e029c14b461396ca3bcc5b284bb09be0f446b080790bdd17fe37985fe8c131d344a980348bdf12ec5b285ee846708cc3b645ff8ec6361a17fc37f01b60bfa170cbcf0b1a34a45b285bb15c21ee445e82c90906138c17091da8bb716ec34d85da8bdf22ec27080a71f31176e0e085ec8527) (ReplayFast.packedGroup 6 0x7145e78b6503be22343a689790f72017c3ee889b101a25ac0ac8fe90091085636f921a84032484570804d8ed224845cc8f8f179e2c54875848f0f7240cc16484830e5a161a01fc01d00561c2c5238959147a4c5c51f803f146e0f5c3b4804d1616248434682010206145408d85470076085451a821f8f7a063c02185af06aa0e4210ac9271602134c97583e90dbe28cc28481eb033a47e2100c01d147e28dc98b8a470ed2249c5808aff12422d9451e83d71616334c13b8959140624542ab80d11aa103763b48921179e41e445e898d06e1025e170876880b7161c83d827708e9013600e8a3d147e291c3b489211cf62e6498b89590142434c23f917f0f221ea440d855704ea1f0a01fc01d148e256451c87691dd224845b28b992236245435688f722fd00ae01582e5009a016c1c7803b058a007428a876305ea025c198864301ea085401f83b3058615346d94097803a0bcc28a82e505820bd404b84b70976151c2ca8132812f03740e1901d26be16fc2de820080b700ac17882e5009a00ec162805b003a0e3c17984b905820bd480e80970b7e16f406e820181da1aac497801481bb070c35683571ae5025e00e82f3058212e417a90051a1a1e341b7405b8ca20cc2015c0dd0076025c02681030e16016c28a82150ede2484015821f14a20bdc100421f81ba00ec026805b012e08543b789210056249c44685150ec6040c38582f70a8e132c1ec859507d2292c8788a4909462e22015c01d17b22d945e78aa114fa4964570802a842b1d8c379864308a60484129402b803a28c4342802b1d1a2c9c7628ef51f82117c13c80ec80b7037401d805b042a2a0448b8e8f0eda248448f8b6517322f64565911b088e4fda10ac05b01ba00ec04b86f3009a0fc43b68921173232647c7891f03461ef410a804312c60d5483942158eda24845cc8c991f1e2d945e7821f15c200540c88a2314de070c80e8ef501d9068e52f8199922e085202dc01d01ba00ec026810315162a8494982c514fa49643b78b7b1242249c5e78b6517b2358445e888d09c616f406a80cd00b603b40e28fc104f217ca06ec01d148e28f44ac804d02061c2c3b48921123e046c06e85150a8e132c2ca8a3281bb007460e89590206291c5cc8b65179e28e4317911b002a06641018a3707ae037435681c70f21066650d801d148e2d9400a8c1d14722e6488d895902062f3c51b83d701ba1ab40e085f281bb2d9427c8287100625cc0d14097812e00ec02681030e16037428a828d033225c43b6892114a2046c1004199809a025c01d80dd051a14543b181030e16066432180f5007e0b0c17bc76d07e20b8608d8920851b007428a8763155e3014146864301ea00fc8eb82c38a8e132c285428d803a2a8428a8a310b2e296c100c5470996165206ec0dd0142025c10089711502245c3b68933123e0d5c1ac8215959606ca100c0dd012e01340cc80a112660d5423681b1866608520ccc0a10ede24845e78ad7136646d206ec01d012e3014949803b003a2a8492c8a7d05ee1dba04bc76912422f3c04b404d809a1d8c06e82c105ca0b740cc85d50de60bcc5b083310c86048422787790d8a04ca0ccc01d01ba0b74160803105ca013417a82f316c20cc4069832b063e1d8c26a81330a8e132c0cc8549114e2fcc6a841998572190c3de853f0a82179c6228ee50a66038a06ec01d01ba00ec02681990baa1bcc0d88aa1141e034c3b6892114a22d941a4885d1c5e04542a384cb03f314fc2208442836301340cc86f30baa037401d87630e1606c40fc89510ede248408d8a050996281c13186c527aa05f6220817c83f317543b180d300760fc43b6892116ca2e645ec885d1f1e326482d84cb0eba0b0c55e81d3158212fc3dc87cd091e155427341b1803a1bcc3b18a1924b229f40698b610ede28c4490864308a604845b28e7f089e23fc3bc857709ce461c2b2858c8333007406e803b033225c45508a9b141e0284069876d12663344490835706b22e645ec88ef08fe00b466c8517091e1fcc42587a9040203020ccc0dd0076066405083f10eda24cc4908359179e2d9417084fc833300744c28aaf180a286416280d3158212ec53e876f12422f3c5b28bd90d3234a46a8819919c1037600e803b009a1d8c3858a47147a1db44908927179e2d9444680970baa1bcc51b88f501ba190c090844f0ef21b1451940dd946e0f5c501895909d2183c50d83431692259c1f4847b11362274832887f03d20ff45c584bd03824bcc2774097946e007451e8a470142319c649404d8076013416082e505ba0cac3de80970de6037419882b912c637940c6813302e30d941cd40dd96c20bca04bc2c505e212e416e82c100620c7c1d9828d117a1e9c68d404d803a025c01d804d12e205c4550404d812e183c026803b03620fc43b68921123e2e645ec8c1d19323e3c0fc80d301ba0b1466c8a5f03a6449a0fcca0b122e07e206ec7bd00761db44908b991f1e326448f8c1d16ca2f3c1f886f301ba258c346895f0f1e29bc2aa81f9850e3a3a0d8c01d2526007450c80d3003a36c453e40978c1e013401d8959147a280c51c862f01de1db47c8891f012e15ac5198a350baa1bcc1a481150f7a098c0d883ae809b07e401d836d014200ec49983f10eda0d5c1ac8921173211fc2aa848f009a05c65078a81097203bc0b8404d809a))) (q (q (ReplayFast.packedGroup 6 0x1dac4908b990ba6152408a8793056e0d545db839a8ba7192435985cf0996151c330853f0a82496c305896f0d061bdc39292ba8b7f1acc2e790cb1e45165e15c80170f7a44e430280e10da900ae359802a8af312bc7a185790fe63e842f44579878219ec247403f8a9a12ec3b6803f190d146e1af857884df133c4b78e928123132c0ca809106ca44e420484390dee09ba048c4cb0122165c158851a8237153425d8e0d023500864938b0101a600840d6cd5b1401024626581950b2e316c28d80910dee06b22d1c76d12422e6464c8bd91d1e111e2238190887f1ee40f78bc48307065431b86830d0210240ce825b087e0d940c1459f87ba0f122cbc195079a110416b834c8b1b25745298a4d143a122c52545898e5216b22c3c08d0dea0e122bbc8ed0c89159e0fb86ff04b64082114c5d50ec608a431c846b049302fc8c3401d803a09222b0c01d0c79147600e851c8abf00742c4454b803a396203ec01d00f909f600e827c877f00741df40ab803a02aa29ac01d25ed14b600e8e8a8a1700749f84507803a373a27ec01d122113de00e857689e7007492c44d9803a4a4a26ac01d1a1d134e00e8c04867b007419e44cd803a4a1a23dc01d099911d600e8ed888db00747cd445f803a49121a0c01d0681115600e9264883b007490a4407803a488a19fc01d067d04fe00e813e879f00747f143cb803a261219ac01d06690e4600e8aae85eb007417a438b803a291a1c3c01d14310df600e8ab286e30074554436d803a2a2a1a1c01d070d0c5e00e86dc85c3007455042c9803a28c2154c01d14b5091e3de824684ff06541a6426f8a360f32123d21b070a12cc12d913917fd087e356879104ea17b2015c7bd1c021cf439f84b10055080600e8985058a41bc603861f02aa13bc4048f4a83bf007453e41d9860a1c5a0e8c6a70aa234420e2c49d037b084443340f38d1a03cc05041ab898241dc57c82468073190c01c4193803a29b20c1c0bf002505c63de928d11fd03860c6817080731a3405086f321d900ae1588012802b00ec01c82c100560c340708905003a0bd435082e5065e0b141468183032624dc46c8d71035613bc1e784bf002906ae1ab81c51f85064e7c7904509dd060e30f811712823e2a070c01d00720b0417a802b061a0b941978b99208a1a843c78c99179e272c5ec8b65043e0744137403f89fe248201cc039007e298a063c01d035500fe01c8193018e0eec01f40c7803a29b401cc01d0056064c070803912e22a845398a9d15321da49bb8be3162a24844938929173222345808bc71e92411427c858f09de1f84413817f0f8a1f2c9fb8065083a47c40248317018d00e600e80e1032600ac01c803f003a1dac4908bcf1826249c5808e8b155232845f787a90b720762070c01d005600e400e802b01c22a840c98a73162a2a743b4892117323d244b8904509de208c0bf8a5112522f1c4938909037a4fdc08b84a5228e1c5c7e6854708aa1a340508f630306283a0dec01d154200ac58a8a9d0ed224845cc8f4912e2078c54040e1803a00ac01c802b0326038401f801d0ec609f42ea81bd0996151c3ae8a5b05ae1104310827e81c30074015876b12422f3c5ec85d3124e22345b2803f14fa49645599293037a4bcc0ef80e100c20aa20f1c4b9032106f600e876d12422d9459b857b093e12ec5ec8bcf1566078c8a382c50c2617a481981d1129d064e00e802b148e256451e8a430d4228dc3b48d39124215542ab8bcf17323ae43c8827510e904ee3b5891f12422e643c8892712122b2c0c885e904e2226c09d403f8eda24845b28bd917323e3c01f8bcf0ba6064a01fc74b007d064e100876c807f1d242df803e81e71bcc131403f8b7a0054304402b807e0b0401582e505e60e3c162803b003a0b4c2dc82f5065e1c2c0c984bf097a03cc17081bd0d620d0c0e282c90aaa13e21a1c3590aae22aa170ce77164d03ce00e870b065e0bd40c984b9097a12fc26c8c7d01a6035435686ab09de03b44038ae103de218c079898a832716e40ef931505161ffc7de8f871112238c2aa88d50d5a033457f8b27037a064a164c4bf0f72120c24784e716da43aa152c5550ef50a361ac855701aa3cba145c3590aae03547dd421f979e2d945cc8ae1117a3e3c64c85a28327018c24788a10c6a12ac1e583ed082901661ac8ac502ae2cc2026c54d054a025a01fc01d00561c2c01f804d12e22a843b489271602294402c8193141e025c28a85470076298c3de818f1712087c2d784b323d2150c08a91391bca095415b9351051d064e00e8aa114e61da44908a51124e2c045ec8b65162a2a644b8870b01a615dc2a384cb041e064c70681c30a9235d42a08195826e37941454193803a034c1918aa112e21d348138abd06ae123c3dc8193032a327c54d897f1a2215240fc420f8aaa0f4c30341c386461da44908bd916ca2c546348e0d25f240cc1e482c7059206bc31a84f906ae083c499405994e62a645408a6309723ba43b48921124e2c041f9819f00b2283c29089710ed2122c513405f86aa148a02cc7690972247c60e87f725f20f2402c404d8e1600ac01f81c300be1da42dc8921179e304c026803b15c1017e4ba8a7507ae1da402f89210e9216fc2de8bcf16ca2e646d888f51f1e03b20e1c01d0e16261453e9259155216e402fc76919a6248449381c3037a) (ReplayFast.packedGroup 6 0x94c1ef871f18ae18c409088d080f315fc0c380890f7a18ec3b1851504a616bc88682f880571ef431d86870ec61734009871b0a6631747dc83e51cc90076015832b00560b4c172832f05ea003c00e82f10ade13042a682f307e62d4c27688b1116a0f24580819f00f100763de802b05a60b9417a8021001e005438582f30a9a054416e80d310ba228c45488ad10ee223440b811d0b9e1acc26d80e111fe061c32a81f30b620cc400e8047020e03a40bd8129025e04fc7cc8c6d00ee15c4210918307f23d7c1f483c50271047617a885d114623b425d82d3065e0c7c018800b0b8204743ff866506ae0d64163827a81c312ec3de832f0b9e1acc0708e0108ee056c340843d01460b143f7415189760b140c18151117a0c7c2db86b309b6023400f418391c6005c1988d5b063e02342e786b309b6007a04ac68d1a2100ae01580951469046e50f823314cd0256015800f03261c2c112807f8e16040c17b402b8042003c0158a3f00fe28e404a8a3680ff0e2c4ac8a370ed624845cc807f011a046a03fc38b146e1dac4908b9912b201fc08dca0309762534594818101fb26343f5402b801e00ac07e811b020603f438582f68057008400780150bc200ac32a808d02360e1c1e581df0592323c06984bb124224a470692f917b22f1c2a783c9030508963b6892112522f1c77b81fd96ca13fc42e41f3830e1ef42599139072d02362bf81870f7a145407b8b890b5e05ec25981610a3900ae010800f002a17840f983cb06e2077c25d876f1242249c4948b6517b22c045e3857b011a0e1c06992f9079200ac16481839ec62ee40bf8183035e2092015c649005644dc1c8408d802e007c22a808d01c107ce010800f00fe046e3b68929178e3bdc490870b0235038670087bd00260ac407086d5048d01fe3de8515031e007c15889a3174e0d5403f41838ede24a45e3892117b2034c97c8abd05d20f4c13a84ef0a2e208c419817f1ec60722008c70b00220aa2010c021026503f61b8836d03be025668e901a807f294c5268b3b1495008651982a9001e1c2c008c95d007d003e00a8021002204cc00a80210c76173404a8183001d02960fb93e88023060c31d85cd001f003c044855d027a004424e83cd0a86194a008c22503f9003e31d8b0301fa08f40098011001e150c08a86d505561cfc2d0874080231d4c2998518801f2c0c2e6863b002603f4052818303e6003c09b864b00223de43aa86330b3a0d4a007c63b0b9a1b54007829505560a443aa8343069508f60c1863b0b9a0234258855b03fa07cc141811483fb17343a9830883e717342a0853f026e194a07ecb03030618ec11280fd002607dc15783830daa3de42a1864a81fb18ec258855b01fa0ad408a40fd8c7607cc2a081370da902960c180a502ea061c2ae813d024605ec07e82d682eb1ef431d8b0303fa06340ba40a58f7a060c31d85cd031e07f411e8537014908f609e855d093a0de41ed875306e600420fec7bd0c762c0c0fe81758daa1cf439f84b302e907f63de854306ca02be2c280ae802f1ef400b91390085060e31d85cd0ec6151c2658c310306144c0fe813d093a11942a186f30d6610220fec63b0b9a07f20c1c63b0b9a30c426585470ec63ee4009813d093a0f342a1811524b61b549f140959466008452482a916f2025400a806b16ca2e642e58c9914aa48145268f43032102561548b79002a18ec04a85cd1862132c3b18b9917b200b47a18c9912ba292c2c7848f09de1db44138927125222345e3817f0bd21fcc4a087a90f8a060c50e8f63082a28141e382ed18de39920c1c7bd002e0ae424c8521031a323484c4095802a2954035c63b099e1acc951806a80430084195802105a60b9404a801503060c7c00585970b820cc411e82f1097219d4179423d830600c418f8547099608f416e935901a617045b28bd911de13243328245084214fc2a48543022a138436a91a50e9a2bca0d1c5c126b206665cc88ef0f1e19942a485de8043008404a8a35147e00540c18a410b2e08cc50d4021804229940108193033200843b68f2b12422e6464c89271602258453382c5005a3d0c48987c3087e123a0ccc015012a008414d81930eda06644908b9919322d942e5891f0d6612442e784db002615740ca8649044a150408a8265034506663b68921173232645b285cb123e297c50f858b03310a6e0ca8547099615041e681150882095456c4021812a00540c18597004225d41b88aa314520a6c54189170eda248448f8b99159632647a181b285370dc40c18aa312ea08f453a8a110ede24844948b1517322f1c0168f430535008600a80950306165c010876d1242249c5b28b010b961eac6ad8a7709162a120c1c5cf0d6606540c186371c02146424e80918a6e017632b81148043025400a8091047a165c0108387191e249c580845480431db4490892712522e645ec8b01178e326477b8021058a0ba41ab85bf244a288451585c100b916fe6ad8a771426083c14dcf6309de208c0bf423d8a8e1ef40c78b890a2a16bc25980a5814a0452048c5cf0d66024204ac133012a0aa4519895d240a168c5264095949228cc15485bf012a49743b640958f7a005415c823d0d1a1b540c680950ed908f615c80150c921ef4861870905361484027876d047a24840da8bd9258e2af450245bf8552005435987bd0b7e)) (q (ReplayFast.packedGroup 6 0xe2c1e5852d005e0db401d876b0f520b1449385730ade2c04300807907ea36bc3588391098a44f2017c001001e14b400a802706fa0dc41c583cb09d200ec3b587a9058a24844938b6517b22c046d7802f0396451c2bd861506ce03344638275166100be03c87f9090e1352013c2a9000300ec0004007a5fe0a8c38b40018002003c0138959147e1dac77180031242249c5cc88bb12122c0401781d1228e36bc30f8601098e22545a1800709de1f6c2a985c3158a10ac21840078ed617a444d884d0c3e22543008927160236bc26381d11212248445d8003011a0a8c2a98717158a12a40a580650a56001c215402f804e28fc000800f1dc61dac48f8c1d124e2c0401780830b5228da041c7a90ed6249c5808083045a286a041c76b12422e640018a410f5241144938b011212256400a820300f2280c3fc894100da4bfc3a4898d0041009e0138001020e020c0138a8300020b1402c80ed1452162c81280bc81db000400a8027058a01640418a83005e003c07687a90ae604a473686a906ae24ca094c6a70afa29d2076c2c515064ae437480791422323c4908b9917b23d2406780bd922e39b2013c083000203b405e4025804a009c60340ed8ed624845cc84af03a23d2470c914712d206ca05ec0bd00021dac4938b0112422f645cc8083002a178437282c5168203b438180e081db3d244aa8a23193241141fa851709f220cc0d791270b8a03b40e482ea820f0b143b581d1228e01644908b991e9239b2041c083000203ae3b58921173212bc7a48bd903a2451c1628b410365022e3b5892117323d24493890917b2022a041c4e9005e0054000800f01d625d4083876b14522484493858b17322f644848ae90252173c82280891cda045c18284771f9a1a3499c843908820b5c89c834b01060d3209cc363060e36b4221412995463dbc2b0824a820f03ac16289750002080c0838a11086e0d641ab8c8f1242249c5cc8909023b411404481170041041e10180eb058a25d401780150002003c03c92b91546158414684ac81d7000427480e18dca1ea43b5892117323d244938b0112122f648228c99058a2d043fc8b7f011902f600082030ed624845cc8f49124e24245ec90451932022e1628b41011900ae25d802a81133d248228c9909dd00be5198001011200bc3b5895d14a6287452686e50e0500be044802f14a61dac4908927123e4b1c5808c1d03962574526842d149500be101800114a64b1c3b5802f00b224844938b9912123d244ae8ee9011a1b94045845881130004044876b12422e647a4895d14a602f425781d109de3ea430f40bd8ed6294c50e8927160213a4372822d0f51022600082030112294c963876b03a201644908927173224247a4895d011b1b940104089840613a40008a53005f4b1c007876b00b224844938b9912123d244ae92e70dca1fe4017802080ff127433080128003003c03f8a15154a290c00083210ed6247c5688927160224845ec8a2d12fa034c5dc82c503da262c4a5861f01d61f043f7407f801e290c000832112fa01fc543920d0b4501fe081800f154a290c00083210ed6247c5688927160224845ec8a2d12fa13a428a81ed0b162ba44c580e903fa151c284894b07d2166430f8617101613bc3a48f370aaa321a000c03b0406003c552807f001e290c4be876d12422e6464c8a15124e2c045ec80150bc20b140298001041e02340d940018eda24845ec8cd9058a2e6464c80d312522f1c4938b0101123004377848700021d2425f84bd0c3607bc19c81c880031db44908b991932034c5b28d0909c622f42aa800108310236377806d1b5e1d242e1805f0aaa3422044c5990c02209c3f0817f165d01fe0078a430eda248452b801512fa2a940fe82c500f22aac489920d001e2a9400a8a430eda248452b897d03fa01e455585c125722e6464c89271602151c2658205033101e6199818f09a21afc7f3811506ca01c202fc51709f220cc0e491170d61014e1ab879104ee105a025c4cb0cb1008627787e503b100761ab81c8802f153405e878e801f00ec007401194ca297c52e8351143d003e00b832b002e004400e860f001e1c2c0c9807f0041005e008801d0c1e003c38580170043008417a82e505ba0a7417840218976014c3b683f10ade248448f88bb183a2be40d58d851ba2053428d861e802f008400780110976007400a801704de012c1728031063e0bd416282f10ade153446486630779012e25d807f07960e2c1b68391058a012c0ef405389760bc41b68a39141600ae2a68d08802300441958015003a003c008802b00a628d4385876d124224a45e38ef703fa064a029c57f011218ec3b185cd0a2a061407b82530a1244340298051034a047c6c389d702d616242d7402b802a18ec34387630b9a2c0c009871b0a66113c7dc8295002a18ec2e6802b0d8e0f7c732402b802a18ec29787408023005400e863b0d0e003c3de802b011201e400882dd05ea0b942a680d30266217432a8d7104de24dc018831300be1e52008c00f0022007203cc0e100f100460088959071628dc2a684bb0eda321c562892102aa2d945cc8c690fd61e3a008c015005615fc0c380890f7a18ec34380110caa02344a3826f08960c4c291835506ca44e42599183020e1b541104107958a40b41c340e18d8e15fc044863b0ec6173432e851521d2) (ReplayFast.packedGroup 6 0x104c4214035933e03545984001801e00941be802b05921dac4908bd916ca0e2c1e582c5006a451c25d8001070e142c97c81bf037215ec1d383668003003c012837d00560b243b5838b006a451c30f84bb124e2eac484892117b22d9400080150b9a0f2c0c7851503be01440c0857b09de0a840df8201180e086c10984a3018a104c0f4811f185214140544035804a003c1be802b05921dac1c58929178e24845ec82a9000200dc0ef83870a16011c67081bf020a0a24437835c8057000400a802507160f2c3078203058a00ac1b6876d224e248448f8bd911762b4460e8acb0c3e01ec44a8837055200d41c8804900f2077c029c0f103020792024c50b067a066c0f84035858a3a0c2e486eb03e24eca015c02507160004007837d002a0b141e581df0ed624844938b6517b2223401591470af642740c0861f0bd213bc3ee8035070e142c13a8fe8806b077c3b1863f04060f2c0818515017a197407a804900be114c1f4841b01460e441e485c90c2900ae0128001002a077c007837d0ed60e2c493888d121224845ec84e9058a18fc1548037070e142c7f481b506aa01bc36f87a90ff2250459984871a921052012c03b004a00d4015800f00a625645218a391406286c51b80818eda24a45e38927175624845cc813f008e033c144879302a6055c1734053805600d4012876d124224a45cc8bc71dee02047a480530105033e8128107036502461d0844281071db44908b991e9224a45e38ef717b2282c5378a2315d20472012c001002a1734015800f004a020c51c856f0ed61ea449086df0b063b82041c02501d60094000802b001e183c4be8a870ed6248448f8b99012100960c7803500020054015800f004a25645218a3914361dac490892716ca2e64484862f2236064451982650d523ca408a89330dbe3b841aa8138804b00ac067876b12422e645ec8f49004a2ba40418a4d240a0642041c0ed204a020a09cc26300e23f9a076c00f0eda249c48489211732000400a85cd0112045c182861f0f521c3c23b856b0d1a157c26192a900ea03962208138819f00ac040c2c5001e2a1c4be920d0eda0a2c4908e8f17322f642234053962a078a01ac02b0102014c0078a431472280c3b6891f204a307456889590002080c30780ef00f6180441b8a371f6600d418781f10342449a029c0810056014a05fca8703ce2852029c0e50002005431f85cd001e25f45438a150eda248448f8b9917b22b4460e82c501de033c029898b03d236e43d4857302e50206015800f0102290c51c87691242247c81288bb183a179444c80bf03a231d407881e4817f003c0408a430056005451b8a390ed2249c484892117322d944ac82030c5e28cc634911b00f23b84094408180560394000860f001e25f4543876d1242247c5cc8081012315e40d54081801e00543b68a5712422e645b28a8712fa01e45558f43241a00be88d8190805700ec0158081012202fc50189590eda24840e88b99005d02fe0768091810200ac1f8876d1242249c4948b9917562f1c0488a371406411405f8a1b008e041409f84ef0aae0a24562413f8d520a843c882751c4d02fe0078001002a02043b684e90122280c519802b12422e64822892712122d941f885cd040604fc3d48129028e155c06887f925222b14273847702d2159c7f38355078e004c05c80be827f00043b1800f0dbe3b8440a82630c8e1afc08a412996860082048c081099600ac3b68921173224a45e3892712122f641f88001002a2ba404480071046045c30f817f0f520c1459987170d1a1a44094813f004e284c04881c4827f28240a48cc519b104a6502802714950476023810509de041e35384a71a22116c5a441058eda249c44681170c3e03f67a787a881cb0fc4101876d1242249c4848bd917322ba400340818056020407e89590ed607444908b9909761534594894d01ca1faa07ec08101db03ac01540bd8c7e443412940838112187a040c515000200543b184cb07b20b0c20191f9010235045194081800200543b1851507b2100c16191f9099610141ea805f0ed624845ec8025123e2b44493888d12122e64074802b006e262c5258a1d0112045c30f87a9060a3d3c104871680bf0ccc31f82ad039d00ae0078a4300be02040158a148103040c17b805f801e290c162897d000200543b184cb0a8e29e452b8037142a0f8c3b680d3051a0d5c490892712522d945ec888d178e3364040858f09de209c30f802702fe250451681050c7e03a428883e900bd02062aa865e80bf06d45ec8b990bc210541e383a707a6183402f868d03361e3c26b81c280df18fc3b18569024220542278248806f151c26585150b2900be25d894d01fa2ca2013c0d30101001e7a4811c8003000400382c9001e0dc41c58027070e0c8c3b5891f124e2c041e5852d0f522b4419182c503da239c4a581411315001e0008027070e001c1b6800f06e20e2c191876b123e30745688927160224841e5852d01de36bc6cd8611006d001e101800f00020dc41c58027070e0c8c3b58927160224244908bd909d214b46d7838b070e0c8c3d480150bc2003c1be83cb0a16338403782750ff207244a0883110a2001a013c00f00020e2c01383210ed6247c568892716020b241b883cb0a5a1ea42b5802f0e060db2017c51503da102c4c54027802a009c007800106e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c28c81cd05f60d545288d9d14ad01560008327002a1754051800106fe110402a837502ed02e600080150baa1d8c26580bd000200542658763016e175408780b907720f9a05ed3d502fa043a05bca49016e030405e868d1bca03343b7892117321e3c2a482ef019e15ac3de8640817b000405b801501821bcc2ea86810d06067421c8f7913de16741bf915b017a18e43a98301018a4d943b7892116ca033c2b585410a924c82067d26d0edd03060008015064e190c15c8bfd22b6030435c81b1009e41d46388ecf162e11041e140c18de615d205bc015016e03043468d11000215246f286f3052e1ef42a3818d0e5e16c2066d10f00010306000801509961d8c37985d5033a043a05ec00122b60ca418180db01be040205bc00109961d8c37985d50c863ee40908e7f089e461c1bf80f90aca0572054c5e30001028e2ea80a300ea0c52051c001064e456c17d8055039a075c1e14099800214640e68986812b00042e693c2811704542ae813081131ef40c3855d075d020e0e0887480f712ec30e407992fa025a037c95d14ae01a6822802680cb46bc0004061800e294402ec21f10e9016684085b0802b292400a82a880ab0004220840e808b11041bf401b80020ffc181401580360054526876b240a24845cc8b652236249c484895d14a6011452b803703210116022800080931b942d440458222163200ac95d0ed624845b28b99002a15344a68b29097609e4013845d18510056000801b0ed6249c580888d121213a4529801514ae1b943d48a4b0ff225044a591f11e9e1c5c0f48a1d008a0a7c6a9401580021dac4938b011756294c3858111143a292c6ad8a55002a281401dc04703da3d144a58054806f1b945a140358a92025200dc2a914a2294c00d85b90ed624845e78b651732304c10f802f949a4814017401b855229245288a5309d61dac49089271cf62234580801a805700043de80a1064e0ae407d839f0c4a003a00dc007179e16e45cc821f18262d9403e8973004e006c68887910aae21d2013c007129a07fc42e401b8002001c050868d0b72292c1eb8cd3002a281400b8a1d01ba0ae407d82150b35005e0dd8e450c5a259a00ac0010a8e1ef40c783290a2a0e7c2d7400f8d1a02847008742800f0b6c000c00700020caa003c0170036003c0008a69077603ac00083bb001e1dac4908b9914d225840448823149224a45e3891f124e24241628059002a08dc00381170c3e297c18284770ec6132c7e68a5d0d1a1a440138a67140e412c176401580020054195401d888214fa00ac0010776003c00b801b002a29944b08eb7003a1dac1628703122e0a34045401d80020eec53280eb01c1006e0008192802f000451a40158002003c534400180760002002c3631bc1000600080170036003c18682e5000a0bd417983310a9a2f5c19782c5051a1ea42b8861f011213bc49c89091e510016000800f006a005400d85e10c1e0c34172832f05ea1e9c162828d0a9a12ec37486e3022e01ec5df8089126e24c441488771f32149409583b1000a1fea00bc01b002a00d4000801d05e241dc178856f0982003c18682f50dbe021c11d868d002e33440b18116803b0004172803500560b14101801b002a1784007830d05ea00dc0af831f009215c42a68b29077a24dc2e385c910b2003430f80cd118e20bc00e8f2e8093003c00085d0806f0b1431f820305ea159c0b4825305ba12ec14680d310ba334445188ad0d4e1ffc42f83a905d5006e0078001061a0b9417a801b063e00dc1789025058a0a3425c82c5065e0bd430f8bbf011204b449b893d1d4a20a42e48261043900de000800f0036021c18f82f502be0c34172832f09d2132c2a382c5051a337c3fc89411666365c65f890506ae155447781990a2e03042e490a28037005401a802b00be44e400d81bd00ba140a00dc05f22721afc7f38115031a04dc0b78071003500d60078001061a0b4c01b82f11c320004172800f061a00dc09982d306820bd401a815f00920c7a01ac2f105e60c3481283f30dca0cbc17a8035066207b430c861f11c62e64044405f8a6e017a01ac30d05e22f8c2b58079006a0bbc08a805f00ee0634117917a80bf173c35e843909221282024c2d30b820bc425c832f05ea0b1414683891fe6349449b85550ae617a40b2401b98b6006c05b834c806f0004007830d05a60d04172802b006e0cc402482f509761b9419782c5171a170c2e28be30ae2187c0068089019a01a2024c00f00020c3437282f50996151c024815f03460c7a024c5470b9e014c03a85450d7e039201bc02b09d20004007830d05a61b941a082e505ea00dc16e80d300be057c18f8cd10091017e16e80d304061b9419782f5006a014c25d854d09c233444548d710d4e242449b8c990251014e2658547022a012c33c4037805613a4000800f061a0b4c372834105ca0bd4179803700f2057c18f80498a3e026201bc2f5065e15345f185710dca180430f8089126e35c44728ef300c900d635f82b28057000409940258452096c1a7400180760094007837d071600ac164876b1242247c45d8c1d00020db4812861f112a077c01a8c7500a500d63b5892116ca0b1401a886f124e223401b8061068e2f4c1e9835d1086107c106906e806f1dac4908b65006a23044938bab17b20f2c2778559054206fc5bd88090436) (ReplayFast.packedGroup 6 0x2f3c0208b99031e006c0224041816e25f200dc00716ca2f3c47a83d7173201042ab801b014248c40268ad6808334e4020401b800e2d945e788f507ae006c35090111d72013604181c6803700040038b65179e23d40078a2d0036013455283930d1a40440418eb8809b0f5c5e781ed0b722d2c6c4897307da1f3a022c507008a259453c89230d4241142ab89cb027629bc28a84568083006c05e40218002003c02681df09e602941be82e10796080c19483610ed22484493891f179e2d94484888d1602107402084bb030213dc97980c5060606d423a8eb91dea183c352809b09de008443f82370dd21c341fe90f08083077c170804106e214b400292bd08d902365b28b99004d01360528103009a015e03c854d09761da469c8c29124225c453983d316ca2e6401386a91651013600380a504061da44908927179e2d945cc8909009a028423f9231044e155c2aa887500c209d45a18ad715390136052800f0ed2247c493888d121224845cc8b65179e080c08180410a0e304c00284cd09722be488d8c69009a0fcc02b80370119001600082cf000a014a020c00106c201041c940bd958a344413c86ab07ae033a052c0010432003a051c00106c2024e167827e809330a40148096801f003c52440458636288200dc31b14590056000818f08a242c42e7851503120a047f38ed0801f003c1fb8014801f003c00a8203008a012403e85cd003501f60038ca500aa49bc3b486a11a72248480885570aaa2f3c0e3831d036d01260228203001e063c03e8049055101f6000840d16d213f423884848093003c3b48921179e2e640514045855201240228014809301f43b4891f183a249c580800f14a6295c5268049149501f600a807d0622024c0078a5714aa000c5294093800214540ed80b3031e024c03a86bd0c1611a423783dd08c616b417f88ff04b20aea049c00103b6456c5ab848480fb003c03e404d800e1da44908b99179e2a9454c904507ae1a840e39010801f003c524402b8c761ef400f84b30d8e1cf200fcb9b0001003e00f8015001e38a40c787bd016a040c188804d0125003e000801f001e190c15c87bd0a4203ec3a28747160600ac239818705de3e7200fc0150622029471480510f7a063c28a801e816b0c6c16440a58002003c00a83110c86033415c85210f7a013c07d80a504861d143a388ff0de62c0c1e784330c49021600081f501090136385804c80df0b241928386801f003c5244055863a0e1a007c2a90e160054037800f016a015471440b5801e01bc3de8015062238a40c78093873a00fe00082b1056e00fc08a80c1269a0de201fc55b0969003e037803f001d0156081804c8057466c000400f8002044402a800105721ef407d802b0aba003a037c7bd002a0c440378e290a2a063c028801f824a03dc9d5801e80df1c2c00a806f097615346148029063a025a037c0010222151c015800100ab1ef43b4892117321e441aa81a8808b0c74502402f879a14fc0b08e1e803b00041938af08037000431f80b4802b0aa4524876d12422e6400d868d0f1e153400a801b0d1a024c52b8a550eda24cc3f88921124e05645cc890901a5005600d809300aa00547f386bf0d7a03540178051018600040c6854306ea0ca4287818907321d6c1bf8591003900be0008fe706ea173431f80410169006e049876b12422d945cc801b0a9a2534688827900dd006e049876b124e24244908b99008a1e443c7815901a600040498055002a10343b58a5701aa24845cc80450f1e15243c88355124e2424061802f06522d0c00d86df03aa067411c4045812649440498a570d4e1aa405e804481ab00043b184cb0a8e17ec24d80d506fe144422083e081ab00043b184cb093614541ec40bd80021e343b5892116ca015400a895d017a033c2fd83c702fa0dfa022c055002a1dac4908b990f261524022802f8ed624845b285cb173200ba022c0010996151c2fd80450a7d034e0038a5714aa00b43718b432371030e3b58929178e3bdc52b8a4b143a28140408a4c815f1a9c34e8aaa8117000405c86d5031a1ef41ba863b012a045477d808b01820224057407b8d1a01ea05ec007015a293205cc63b0b9a034a049c093171e005402a80930c7617343468603078e153425d8c28812700043b589211732015400a863b1df602f406a8d110f2215241aa87bd01160304177808902161b540c680930b69022e066863b0b9a151c28980b901160f6c06186d481ab005402a863b0b9a1a34069c60324b6022e31d85cd0c0602543de810b0aba061c045918300ed033e003876b12422d9456281ff09cd0336000863b0b9a103405a81db05be2d5c36a40bd8c76025437984cf1d263c8c7678f4d0bfe18a43194061800e02847598b1911ea02f202ac0550ed624845e78b9900c10306103800081731ef43b18513234212cc23385b1030e13ea030c0a1044e11fc3c8815914aa29442dd928300c102de5ad822680ab01543b5892116ca12ec2a68a4b0fa6294202ac0551491028e84d80c080ab02dc05c80a3016e1dac4908b9900aa1a345e782030183001c3c7879102b2295c5258a51208a02f61eb81c680ab02e405b805501471dac4908b650b96247c60e8b99179e295c525909b149a29442448a1d208a446c55c828680ab000405b876b12422e6419380a300aa152496f40a38002)) (q (ReplayFast.packedGroup 6 0x12ec2a68769263230a449082790052117404640118092004405885808023003c00d801100ca31fc0588d110a92016c29c892117321e441aa81030202249c4848b650b9641140ac8067143e04641328f2900ee017c7584103826e035c0c5816e8163006c02d806518fe14e408086a90205019e08080670036234a033c10100ca0434222810d00361da448f8921173241148088b65133e2b2c5e78a63143e046455c82a101610196033800f017a01940b08203020a04040868445021a006c3b4891f12422e64822901116ca267c5658bcf14c604640c2827107ae02c2086c05b0036297a082c067001e02f403281610036234c08040b382b22a7453c855507ae0612033c0110036019c29c8101143e31fc4938909020a3adc79440799506000c542406780f2003c05e8067003602cc29c8c7f02021aa4082c05b020724845b285cb1732006c52f911b03c50406008801b14d102ce03c868d00b6004400780bd00ca024c0a480b3020a182c06283c707ba496c3b480db12423d7c5b2925509c501e6008801b0a61016e007801102aa016c00d807918fe34443b5854912422e643c883550a9a145405e8547099604040228541066a16bc2338137029201dc089809f019d01e602d800f02aa02f4033c5f502d9016e081800f003600440aa868d020201e4353869100ce31fc3b5892111762d942a68ac504f212ec272805a80cf003c00d801102aa1a3408080bd02da0d5403341018a2a02f42a38335023a14dc08a80ed0292027c080834b021a054412885090c160ed406d411d8996151c28a80bd008a150424e85af0b5604dc230848d01da052403b80130226027c126811d051d05560c88c830a9a05520c8c1550022006c08188d300f1055628a800f0a8e132c2ca801b0022031a05bc0bd080e014e0298255016a0d2a031c68d037a101a02dc103190e055403184f91132200c28680b6800f001c02d400186ee00020c4c5630001061600381c683070a640004181872600020bec3b7000105ee2fe800082ef0aec0004173970a00020b6cedd000102ce059800081f703ec0004165835200020b1cd3500010586578800082bb001c11f4157848200020a8c5a5000105361688000815b001c0564149a7720002088c1110001051e33f800082832154000413f8eee000209cc451000104c62b6800081b7036c000412d86fe0002095c62b0001049e77d8000824b37cc0004121881a000208fc8fb000104769a7800082372d140004119800e21d208bd2290001043e1538000821745c40004107a5160002082ccc900010406938800081ff456c00040f99a8a000207bd111000103d600387ea81db42cc00040eba16a0002072cda9000103865e0800081bf20fc00040dd86ea000206bc0df00010356566800081a7001c1ad40cf86020002061c2fd000102f61678000816f001c06b40b586d20002052c3610001027e0ee80008127076c0004083839a0002038c32700010196196800080af0ca400040118022012600d81928023015c000800f009200442e6863b2786019474a8d2b03aa045428c925b006e0e3432581a680cb000436a836b09290046000800f059e0124032801b00e21da44908b650b960042038c001001e0b3c0248065003631fc0078a650536046a032c001065a076c0598064809b000435985cf09b6114459e404b822a00da024c01b0326013438580490002006c63f876b12422e64007807100962b12038c01b14c6006c63f876b12422f3c0078549006e02845cc879100bb0174533404b88fe0d54049403780020b3c0ca80370095017600385bb0f1e0564848928300b9013600d8193009a015e38580498206153425d8048809b006c0c9800f009a0284101801b0ed224845e78b99044e11fc5318033800e15548088159038e272c56b83d109ba074c13a80332065013600082cf21aa065401b8115009714640048439188d01162a38118806f00040ca825d18b6177485986b70801006e0008329001e0b3c1b0801b05fa3b7412080db0096029401b837d031e01141c8833f18ea337c1b6856b0ef21454665404b80020ca400782cf06c20bf406280370ed224845b2885c808b00040078361059e0bec6df9175072900de0008329001e0b3c1b0801b05fa090406d93b90a32063c29b849d0876004c07f87768043249c5808a2114ea356c53b401b80020ca4052802100360f2c16482e106fa00dc25d818f016a1dac02881df09e6248448f81811b624bcc5e780c51572049c2778515046e0db201bc001001e0294010801b05c20b241948361031e02d43b4827d03be13cc4908927179e2d94484888d006e278c762403783be0df455c83cb001e152401b864f02ae4bcc4af84b709b21a3403f85150a8e012c12d8222806f1a8c25389fb02d9006e052810300ae001c0008021001e02943b48921124e2f3c5b28b991602010400d8a9d208a00dc98c878f08fe1a343f5839302aa349c29e4037800e02943b489211732006c54e9045179e010449389090aae00dc9188eb3168621d201bc0070002003c05280210aae152400d8769153a24845cc9045144e0c6c5398bcf0082249c5808bab12120af40c7832906c20b3c0388045202221d41328f29006e32c403b809f0dbe2a640f484390c622c740f08c6a808b000434686a907262a648f893f68037029401087691242) (ReplayFast.packedGroup 6 0x12c010876b123e307400880bf03a224845cc8b650b96009e4a68b2904f2009a025c0bd0a32097402580ed06950016002876b12422e645b2854d0976253459484e504f201a401940058042001c00784cb000a1cdc2b5802d0b9e10e435e80d91ebe0f3421780e28097173c35e8400805b03b405e802c807701e4543402d81c20d2c09b9272804300843b58007005a00ec3b54041818a05ea01dc9271602248453289610076299a016c92117322d94008800f017a00dc4a6835504be05ea011c075013e03aa010c76b000e003c0728041002224a45e3801b1dee008c48f892117322d940168a291506446c56580ef0bd220840bf8109008e0082016c92716022484016803b8b82327c0368292805b247c60e8a2b150a256c3d387028047003c385876b000e0394020801b09d20084019876b124e22344908b99004628a45518047005a00ec37680fc8077249c44685e9113612ac1fd85e51109008e3b5892716022eac01d8927160228ac0a180228083003c38580a3006700443b58929178e3bdc4908b9916ca153425d894d012e344479d898d08ba03d200dc9271602004450881ad1425004e25d8344800f006c0c9801b05c200cc1c8800706fa11ec3b4892111de02ac2248cdf04d2065c4874007803600cc1c8800700220b8400984bb00820b24037876b21ce24844938bcf16ca223434c85db003612ec3858011070e0b841e582cb059a08d42a7848309de41240ef40418f7a0102009c7bd0e16006c269839100220e1c17083cb001e02f4091804100aa0b243b78921124e24a45e78b6512e622345e386990bb6012c00981df09e60efc2a4804712d606ec26f87b91135012e5b28011070e0f2c1b684d906be08d4327815301a24162019c007001e006c019837d006a451c2f4861f003612ec00883870ed224845b28bcf05c20f2c27984f725e6032404d837a806b00a405e803503021c8c03f4033800e17540078029014a006c00883870de61ef40258049006601bc0fd876b123e30740f3836d02564192003c01b06e2014c003839108be0b8400880550ede24844938bcf1602027422a81e900e20ae488f81b5077d014e00d82e106e216e41e5837d0a9614b43b4881b1242249c2438b0105262fa2003c01b002201543b78921124e223400340498f7a00a405280710091001e00d800f014a012c25d82e10b7222f41658011070e2d9424f8973179e196c1e58fa90c3e029c375854f07a2001c72281de809702f413f4041801e02940b2403382b601ca00dc76912422e6400d847f0a9a0044019805300961da449089271212006c5cc847f24620d54714805902b22f3c0208555023209c4030806480b3003c2a480110ec6132c2a38045093a0af49b485411dca016407185d90bee060c6db833a80b30cd402c401b803600cc00880530ed224845cc804b001e02f402e833700b640443c7835500c6146432680c280c7152400780bd00c601fc12d834d0a76039a031c00f00221504278853f26ca412c21c80f7062d016e019805d0022012c19b907d00a6175400780bd0d1a018c8258211027a016c5628355069637a462d82550a3207e406183cd02d60fba02dc68d0a92016c2508519087203b462d405d801e014c3b48921173200a40c0868d0f1e152403f8035814a02c2019c04b00ba00d453182030ed224845cc8bcf08fe0104050803280bb006c007805300ba17543b48921173202f428c806720221e3c1aa854903f237a4339807f04b60d3429d868a80cf003c029805d0a3200d4008804b050a02f434680632096016c5628355069637a412a811503f101762ea80bd010607d41364035806a012c00880530ed224845e78041124e24245cc80710036026402e80a1246211fc0ac8555023209c413a80651396087c75c83a31d5e2aac509831d0275019654d8eb322de2a72030c76912422e64918827508fe15540ac80a1179e01044e5821f1d720e8c757813b15550176007802903021a343c7805b8a9201fa01ac203006a016c531876912422e6423f804b01422f3c020803280b7012c00d80530baa003c3b48921173202f403290110f1e0d542a486470dfe07dc12d8177069a11ac07140358406012c3b48921179e0104493890917322d9401a80a1246211fc0ac8555023209c405980610e2100d6007801100a6006c101804b0052060403e80350c8d00260048439023d012e02580a12022016c008922112422e645e7804b01420174531405b8022012c02d80a120221da44908b9908fe05645e78227124e2eac2aa811904e209d456b8a0f144e389c5394013801e00443b184cb0a8e150449f8eeb08861444202801304ae04fa02dc01100a60284808876912422e6423f8159179e089c00780a50c8601c4042801b0aaa046413280e126ca038c08b85d702ce04fa025c053001e175437983490036012a012c5d5014a09cc0f5802480a7016c00d808d018e023402984cd001e00a405280670a9201fc058cdad0a31014e00780bd00a50016002800e811b006c0078037832a00dc08a80b504aa0492033c76912422e645b2911b179e304c3c79319068e03d2032c0b7001d016e6ba80a10ed240444908bcf173223bc609847f0aae155402d401b8ed224845cc854d00361e3a02dc119043e09ac54c8a9b23ee1322024c0df0572148c0c68de50b0d00a612d813e8037))) (q (q (ReplayFast.packedGroup 6 0x76001801b0016004431d8095022a02e436a80dd018202240ba81328037002c00880cd0c7604c400e40198022002c00d806a8023000c19580090006008c17880190022153425d82c10ade0bcc1c78f3b09da228c6b883eb183a21dc49b82311d4203c4293879505ba03a41aa814b00ae063c0108f3f161e0cc415b80c501ae104403b844d0f9d008e0048003058200442a6800b071e3cec4548af500320bcc6b889370f2a0d5401083310bd616f42f981c1115a205c44688a310ee13a425d860f01820b7418c80471e2a0a2424083fd110221bc06940218f7a059200cc003001e00241c780110a9a12ec00c82f10ade3cec6b8815c8033000c004800b057e1bcc3468039004a04ca008c0030656000c004800f0582002c385801105e2008416e80ef05e60e3c02780230662004c01b80f3063e0ecc24b852906de155446a88dd183a223c7d9801912cd008e3de800b0c8601c415c80fb02361d1408a8089160500860018011007e051c05281328023000c00482f300220b74010833105820e3c3858023063e00c41d98529054a23744478e9712ce25042f4889a8047002c26585470ec61754379802f088204b43ae40218016004402785470f7a190c03882b901f6046c3a38745022a2c0c0c3871c8023151c3de8057031e14545c485af0966045407f82b71e7d002e001832b0006002401080230062002c169831f0b82004408883310a9a12ec5c68d5b0596238c5b28b9911de1e54333866504d6108c213859310b9008e00980a5017a004401487bd0046009c70086f5030e0dcc6f485230b66015c17740278d66173c0be40238022008400987bd0d66173c052817102fa38040c3837301aa0e6c2d8812f0e4e11e428e402180060cac001802100220b4c08883310046009c18f80030b820bc425c81ed05e60fcc778830b1fc1009e05180128047000c00980a300150086001832b0012000c00881110662132c169801301460c7c018800b0a8e068a00bc009001e1554171401180060cac00182d30022005c001800905e215bc2a680230581005e0048003002212ec2a682d30582004c01680170062009a00bc0030012003c1c782f30976153416982c1066216e4385803305ba009c0108aeb1e761aac1668017115100ce052817100521ef402b8b890962148a016c00900060b4c02480310a9a12ec013c0030a01005e446801680472bbc179402180064c54179401180060b4c16085b9002600dc18f8031001600441988d5b11c623bc3338245027d00460018037001600c418f80a50f7a0b0416980430022000c00482d3058216e41c7804f1c26235459588ed193e19940f48421021e04540224013800604ca008c49305e1003e001832e8013000c17a40078a9a01ec3c7400591363cca001c00303260044001838700aa1dbc48f800906fa3074493890900420f2c003800f01ca0b2401181e7228e004c1b685e90c3e00141c8853519be17e4730870f08fa13ba011c00f014a000c0088387000e00842e680bd0bf60db40778ced07d203549b28137029a042c03b851901c610d42cf40098022000c02a876f123e30740038021032618ec0088387001e02f400481e7003a0db2010c01100060e1c1e58007001e0dc402a876f124e247c5808ad1004214b42a5819301ca0b240f688e71762252c0a786188043000c0c9801100060e1c02a876f124e2c045d58371000e003c05280e5059211540f6813500521ef40ef80bb053e0e144858e008013004400780bd024605d2001c003000e002400882848013003c00880e51c51000e0048003004600443b58929178e3bdc010402380061c2c0194021806607443b58927121224845cc80211b92348c3718159009500863b58921173200445558a1303a225340108b28803b049c6ff4003803a000c003800f017a17ec004876b12522f1c48f892117322d940088ef7001e02f45338a0714be2b2c88d85e9078220843c8817f06aa010482c401d8006003c00380bd0bf60074052800900221dac4948bc71dee249c484892117322d940118027208a00b488d803b1b921b8c025cb43023100ee3b5892117322d9488d84b9208a00444948bc71dee284c515808103c61aa409d402d8abe093c542402780221dac4948bc71dee247c60e892117322d94003800f15562a1c9068a151596446c4ad835f0bd20f042b588211a2205fc2a490590c020314064814d01221ac2011c0090006022c0034021802603d2004c0070006001432d860f001e00840048023011e133c31d81730de61674791804d07ca18ca011c76b12422e645b281d114be25340568b28801300440078009066e008c02f80ed00ee04dc0704009817a024c09081691fce146409b81070012058a010c0070006001400780110ed624a45e38ef7123e30744908b9916ca006c01080bf03a2009a010c00f000e060435e802c803702f400e85cd099e18ec35986f30b3a3c8c0c086810c6637ac55f83aa800b003c00880bd1bfe05a407c825d027e0cda001c0070022003c05e8021000a4c1c00d800305b200ec052856f01aa04dc05485190b4e038a00dc00500421dac4908b9916ca001c007800301ca012c00d854d09762534594801309ca02bc07a400394ca299c0018a688097003c00880a501aa04dc9b280a90216038c08a8077086a0112002c00f000e02f400282d9172e) (ReplayFast.packedGroup 5 0x24e44848f2911e61ea42b883bd0cce0b2c1154005802a000c005800900320034160808705e6001449b893911b2242447983a31f1645bc58d8197094a099c11540058006006400a800b001e003400483b30582000404388a72462154c2a8811916863f1c10f400180060cac0058015000e000c007800d0012006400b8001010e004c05e80e5014a17ec19882f109720014812801b126e24e46b8890911e631a4730870f0bd2123c1828557112a0d2c67b8245041500160058015001a005c00c80110006001c0008013017a17ec17884b9014a021c0028937127222cc47990250bca22141a582450cce171c2e483ad04c213d2002c00b002a001c0018009001e006400680170002004c05e85fb05e2021c6e48d23208a056408c826b04e2001433486670b8e0034812872b0851001600580150006003400b808711de241481285e90009006e0058015000e000c0078009001a005c00c8001002602f42fd82f101ca0cc40438dc91a4641140ac811904d63ca466f89050ae623bc33486670bca3ce2000c003065600540018009002e0064006813307660b0400d8331054a00040e0801d127223cc0c4401d8006006400a800b0012003c16088a72462155c08c401b802a000c00580190012003c006801b05e2021c1d982c104060bcc64d8d69054a2bd45e7855712722414094401b802a000c0048019001a0ecc16084cb05e60e3c64d8c7b11aa15242bb4019802a000c18f4017802a0024005800302bd0056001832b001e00240018013017a029400a82f1002e15bc260854d02ba35c4459895b05ba015c64880c2802f001c01a8012802b001c00980a5017a00546ff8def0282055c32640158006002400682c105e600f40038003002600d419540118c1e001e001832b0016000c006800905a60d043728017000e0c7c00980e500220cc2003c00d0006005c16986e5028a002c001834105a6005c00c82d5066207b40288013017a029406a85cf000e030c00a9364800f000c00482f30622015c16e9365008e033c0da821710762d945cc80068033000c00c40178006002c004800d05a61b9400e815f063e006c19887a91ab6238c4728b99120e3ca43878d23002e1f2a00ec00b00060d0400d82d50272045409380130a3200a403f401b8016000c1a0801981ca04ca008cd5b0f5223941c0400d8016000c186400b80060cac004800300320c7c00d82f10972002c00880cd066218ec00e854d0ade0bcc093801f05ba011c4ad80ef0632269445880c916ca22ec1af8cf70a4a0e94212800c803f1ef40058011019a18ec2e68057031e00ac581801f0d8e11e42598d2b0b620f740bc80db161d)) (q (ReplayFast.packedGroup 1 0x17a430f8133000a039417983311e523c6424780070b8e172437580cb19a1001e00a800b000600340048019002e021c00081330656001407283311652) (ReplayFast.packedGroup 0 0x540058003001a006400780170012021c0008b290f5224e42b8832b1212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h31 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u32 := (R u63 (R u31 (R u27 Z1541 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1547 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1552 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1553 27) 31) 63)
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z950 u91 91),Z4015,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1784,Z2586⟩,⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4125,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1971 7),(R Z2747 u125 125)⟩,⟨⟨(R Z526 u91 91),Z3824,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1320 u122 122),Z2207,(R Z2853 u127 127)⟩,⟨⟨(R u112 Z769 112),Z3933,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1528,Z2419,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z981,(R Z4036 u100 100),Z981,Z981⟩,Z1852,Z2626⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,Z2005,Z2764⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,Z1390,Z2280,Z2889⟩,⟨⟨(R u1 Z808 1),(R Z3953 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1640,(R u112 Z2475 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3514,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,Z1895,Z2678⟩,⟨⟨(R u65 Z412 65),Z3739,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1215,(R u57 Z2076 57),Z2787⟩,⟨⟨(R Z627 u69 69),Z3895,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u91 91),(R Z2325 u125 125),Z2908⟩,⟨⟨Z858,Z3973,Z858,Z858⟩,(R u65 Z1684 65),(R u57 Z2499 57),Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3572,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),(R Z4093 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1935 70),Z2706⟩,⟨⟨(R Z469 u106 106),Z3784,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1277,(R (R (R u42 Z2140 42) u44 44) u58 58),Z2807⟩,⟨⟨(R u70 Z668 70),(R Z3913 u32 32),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1508,Z2363,(R u121 Z3028 121)⟩,⟨⟨Z894,Z3995,Z894,Z894⟩,(R Z1742 u100 100),Z2541,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,(R Z4020 u100 100),Z957,Z957⟩,(R Z1795 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4129,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1977 7),(R Z2751 u125 125)⟩,⟨⟨(R Z552 u44 44),Z3829,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u31 (R u27 Z1333 27) 31),Z2218,(R Z2858 u127 127)⟩,⟨⟨Z777,Z3939,Z777,Z777⟩,Z1624,(R u112 Z2463 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3477,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4042,Z986,Z986⟩,(R Z1874 u5 5),Z2630⟩,⟨⟨(R u1 Z376 1),Z3712,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,(R Z2033 u48 48),Z2768⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,Z1413,(R Z2300 u61 61),Z2893⟩,⟨⟨(R u65 Z826 65),Z3959,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1650 1),(R u112 Z2480 112),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z162,Z3521,Z162,Z162⟩,⟨(R (R (R Z1028 u5 5) u23 23) u29 29),(R (R Z4077 u29 29) u32 32),(R (R (R Z1028 u5 5) u23 23) u29 29),(R (R (R Z1028 u5 5) u23 23) u29 29)⟩,(R Z1903 u69 69),Z2686⟩,⟨⟨(R u42 Z425 42),Z3755,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z2792⟩,⟨⟨(R u6 Z638 6),Z3899,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2329,(R u57 Z2926 57)⟩,⟨⟨Z868,Z3979,Z868,Z868⟩,(R u42 Z1695 42),(R u57 Z2506 57),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3578,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),(R Z4098 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨Z474,Z3791,Z474,Z474⟩,(R Z1292 u58 58),Z2170,(R u63 Z2814 63)⟩,⟨⟨(R u70 Z676 70),Z3919,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R Z2380 u106 106),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1746,Z2560,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z4026,Z972,Z972⟩,Z1803,Z2610⟩,⟨⟨Z315,Z3660,Z315,Z315⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨Z564,Z3833,Z564,Z564⟩,Z1375,Z2222,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z786,Z3943,Z786,Z786⟩,Z1629,(R u112 Z2467 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4046,Z990,Z990⟩,Z1880,Z2642⟩,⟨⟨Z391,Z3718,Z391,Z391⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,(R u112 Z2045 112),Z2777⟩,⟨⟨Z610,Z3873,Z610,Z610⟩,Z1417,Z2307,Z2898⟩,⟨⟨(R u65 Z837 65),Z3965,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1659 1),(R u112 Z2485 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3547,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1035,(R Z4083 u29 29),Z1035,Z1035⟩,(R u6 Z1914 6),Z2695⟩,⟨⟨(R u42 Z434 42),Z3773,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u121 Z1251 121),(R u121 Z2107 121),Z2797⟩,⟨⟨(R u6 Z647 6),Z3903,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),Z2337,(R u121 Z2936 121)⟩,⟨⟨Z876,Z3983,Z876,Z876⟩,(R u42 Z1701 42),(R u121 Z2522 121),Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1071 6),(R Z4104 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1950 70),Z2729⟩,⟨⟨(R u27 Z490 27),Z3805,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1296,(R (R Z2191 u44 44) u59 59),(R Z2829 u23 23)⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R u63 Z2396 63),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z921 u23 23),Z4005,(R Z921 u23 23),(R Z921 u23 23)⟩,Z1752,(R Z2566 u58 58),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z4030,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1822 u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z2000 71),Z2759⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,(R u27 Z1383 27),(R u112 Z2268 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3947,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1636 u95 95),(R u112 Z2471 112),Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4053,Z998,Z998⟩,Z1886,Z2646⟩,⟨⟨(R u65 Z403 65),Z3724,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1207,(R u57 (R u42 Z2067 42) 57),Z2783⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,Z1421,Z2315,Z2903⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,(R u65 Z1676 65),(R u57 Z2490 57),Z3308⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3566,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,(R Z4087 u29 29),Z1043,Z1043⟩,(R u6 Z1921 6),(R Z2699 u100 100)⟩,⟨⟨Z448,Z3778,Z448,Z448⟩,(R Z1263 u91 91),(R u42 Z2124 42),Z2803⟩,⟨⟨(R u6 Z653 6),Z3907,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,(R Z2353 u48 48),(R u121 Z2943 121)⟩,⟨⟨Z884,(R Z3989 u32 32),Z884,Z884⟩,(R u42 Z1710 42),(R u121 Z2529 121),Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3623,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),(R Z4109 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,Z1306,(R Z2196 u59 59),Z2838⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,(R u112 Z2410 112),Z3095⟩,⟨⟨Z937,Z4009,Z937,Z937⟩,Z1768,Z2571,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z951,Z4016,Z951,Z951⟩,Z1786,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4126,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1973 7),(R Z2748 u125 125)⟩,⟨⟨Z527,Z3825,Z527,Z527⟩,(R Z1321 u122 122),Z2211,(R Z2854 u127 127)⟩,⟨⟨Z771,Z3934,Z771,Z771⟩,Z1531,Z2421,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3470,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z982,Z4038,Z982,Z982⟩,Z1860,Z2627⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,⟨(R (R Z1184 u23 23) u32 32),Z4153,(R (R Z1184 u23 23) u32 32),(R (R Z1184 u23 23) u32 32)⟩,Z2011,Z2765⟩,⟨⟨Z577,Z3860,Z577,Z577⟩,Z1391,Z2287,Z2890⟩,⟨⟨Z814,(R Z3954 u32 32),Z814,Z814⟩,(R u1 Z1644 1),(R u112 Z2476 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z4059,Z1003,Z1003⟩,(R Z1900 u69 69),Z2680⟩,⟨⟨Z417,Z3743,Z417,Z417⟩,Z1216,(R u57 Z2078 57),Z2788⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1459,(R Z2326 u125 125),Z2909⟩,⟨⟨Z860,Z3974,Z860,Z860⟩,(R u65 Z1685 65),(R u57 Z2502 57),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3574,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),(R Z4095 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1938 70),Z2712⟩,⟨⟨(R Z471 u106 106),Z3786,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1280,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z670 70),(R Z3914 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2365,(R u121 Z3039 121)⟩,⟨⟨Z895,Z3996,Z895,Z895⟩,(R (R Z1743 u100 100) u106 106),Z2547,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z4022,Z959,Z959⟩,(R Z1796 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3830,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u31 (R u27 Z1334 27) 31),Z2219,Z2859⟩,⟨⟨(R u112 Z778 112),Z3940,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1625,(R u112 Z2464 112),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3486,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4043,Z987,Z987⟩,(R Z1875 u5 5),Z2637⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,(R Z2035 u48 48),Z2770⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z3864,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,Z1414,(R Z2301 u61 61),Z2895⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),(R u112 Z2482 112),Z3301⟩⟩,⟨⟨⟨Z163,Z3524,Z163,Z163⟩,⟨Z1031,(R (R Z4078 u29 29) u100 100),Z1031,Z1031⟩,(R Z1904 u69 69),Z2688⟩,⟨⟨(R u42 Z428 42),Z3756,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2102 121),Z2793⟩,⟨⟨(R u6 Z641 6),Z3900,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u95 95) u125 125),(R u42 Z2334 42),(R u57 Z2927 57)⟩,⟨⟨Z872,Z3980,Z872,Z872⟩,Z1696,Z2511,Z3323⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3579,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1065 6),(R Z4099 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨(R u27 Z477 27),Z3792,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1293 u58 58),Z2181,(R u63 Z2817 63)⟩,⟨⟨(R u70 Z677 70),Z3920,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2382,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4002,Z902,Z902⟩,Z1748,(R (R Z2562 u52 52) u58 58),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z973 u52 52),Z4027,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1812,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1994 71),Z2756⟩,⟨⟨Z565,Z3835,Z565,Z565⟩,(R u27 Z1377 27),(R u112 Z2255 112),(R Z2882 u52 52)⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,Z1630,(R u112 Z2468 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z992,(R Z4049 u29 29),Z992,Z992⟩,Z1881,Z2643⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1200,Z4163,Z1200,Z1200⟩,(R u112 Z2051 112),Z2780⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,Z1418,Z2309,Z2900⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,Z1661,(R u112 Z2486 112),Z3305⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,(R Z4084 u29 29),Z1037,Z1037⟩,(R u6 Z1915 6),(R Z2696 u100 100)⟩,⟨⟨(R u42 Z437 42),Z3774,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u121 Z1252 121),(R u121 Z2109 121),Z2800⟩,⟨⟨(R u6 Z648 6),Z3904,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1480 u95 95) u125 125),Z2339,(R u121 Z2937 121)⟩,⟨⟨Z878,Z3984,Z878,Z878⟩,(R u42 Z1704 42),(R u121 Z2523 121),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3603,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),(R Z4106 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1951 70),Z2730⟩,⟨⟨(R Z496 u15 15),Z3806,(R Z496 u15 15),(R Z496 u15 15)⟩,Z1297,(R (R Z2193 u44 44) u59 59),Z2833⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,(R u63 Z2399 63),Z3083⟩,⟨⟨Z925,Z4006,Z925,Z925⟩,Z1754,(R (R Z2567 u52 52) u58 58),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1823 u44 44) u52 52),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4148,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2002 71),Z2760⟩,⟨⟨Z572,Z3841,Z572,Z572⟩,(R u27 Z1384 27),(R (R Z2273 u100 100) u106 106),Z2886⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1637 u95 95),(R u112 Z2472 112),Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z4054,Z999,Z999⟩,Z1889,Z2674⟩,⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1210,(R u57 (R u42 Z2070 42) 57),Z2784⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,(R Z1422 u91 91),Z2317,Z2904⟩,⟨⟨Z849,Z3970,Z849,Z849⟩,(R u65 Z1679 65),(R u57 Z2493 57),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3568,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1045,(R Z4088 u29 29),Z1045,Z1045⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z450,Z3780,Z450,Z450⟩,Z1269,(R u42 Z2126 42),Z2804⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1502 u29 29) u32 32),(R u112 Z2357 112),(R u121 Z2944 121)⟩,⟨⟨Z886,(R Z3990 u32 32),Z886,Z886⟩,Z1716,(R u121 Z2531 121),Z3341⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3635,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,⟨(R u70 Z1086 70),(R Z4110 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1965 7),Z2738⟩,⟨⟨(R Z521 u91 91),Z3817,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1317 u122 122),Z2198,Z2839⟩,⟨⟨(R Z735 u95 95),Z3930,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1523,(R u112 Z2412 112),Z3096⟩,⟨⟨(R Z945 u91 91),Z4010,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1769,Z2579,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,(R Z4018 u29 29),Z953,Z953⟩,Z1789,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4127,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1974 7),Z2749⟩,⟨⟨(R Z550 u44 44),Z3827,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u31 (R u27 Z1327 27) 31),Z2214,(R Z2856 u127 127)⟩,⟨⟨(R u112 Z772 112),Z3935,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1532,(R Z2434 u127 127),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3471,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z983,Z4039,Z983,Z983⟩,Z1866,Z2628⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1187 u23 23) u32 32),Z4154,(R (R Z1187 u23 23) u32 32),(R (R Z1187 u23 23) u32 32)⟩,Z2017,Z2766⟩,⟨⟨Z578,Z3861,Z578,Z578⟩,Z1395,(R Z2297 u61 61),Z2891⟩,⟨⟨(R u65 Z821 65),(R Z3955 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),(R u112 Z2477 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨Z421,Z3749,Z421,Z421⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2080 57),Z2790⟩,⟨⟨(R Z631 u69 69),Z3897,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1460,(R Z2327 u125 125),Z2910⟩,⟨⟨Z863,Z3975,Z863,Z863⟩,Z1687,(R u57 Z2503 57),Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3575,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,(R Z4096 u32 32),Z1057,Z1057⟩,(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨(R Z472 u106 106),Z3787,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1286,(R (R u42 Z2142 42) u58 58),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z673 70),(R Z3915 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R u112 Z2369 112),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z896,Z3997,Z896,Z896⟩,(R Z1744 u106 106),Z2548,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z963,Z4023,Z963,Z963⟩,(R Z1797 u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨Z556,Z3831,Z556,Z556⟩,(R u31 (R u27 Z1339 27) 31),Z2220,Z2862⟩,⟨⟨(R u112 Z781 112),Z3941,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1626,(R u112 Z2465 112),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z988,Z4044,Z988,Z988⟩,(R Z1876 u5 5),Z2639⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,(R u112 Z2039 112),Z2771⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u29 29),Z3866,(R (R (R Z604 u5 5) u15 15) u29 29),(R (R (R Z604 u5 5) u15 15) u29 29)⟩,Z1415,(R Z2302 u61 61),Z2896⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1656 1),(R u112 Z2483 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨Z164,Z3545,Z164,Z164⟩,⟨Z1032,(R Z4080 u29 29),Z1032,Z1032⟩,Z1905,Z2691⟩,⟨⟨(R u42 Z431 42),Z3757,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2104 121),Z2794⟩,⟨⟨(R u6 Z642 6),Z3901,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1477 u95 95) u125 125),(R u42 Z2335 42),(R u57 Z2928 57)⟩,⟨⟨Z873,Z3981,Z873,Z873⟩,(R u42 Z1698 42),(R u121 Z2516 121),Z3327⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3598,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),(R Z4100 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨Z478,Z3801,Z478,Z478⟩,(R Z1294 u58 58),Z2183,(R u63 Z2820 63)⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,Z2393,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4003,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1749,(R (R Z2563 u52 52) u58 58),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z974 u52 52),Z4028,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3663,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1997 71),Z2757⟩,⟨⟨Z566,Z3837,Z566,Z566⟩,(R u27 Z1378 27),(R u112 Z2256 112),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1634 u95 95),(R u112 Z2469 112),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,(R Z4050 u32 32),Z993,Z993⟩,Z1883,Z2644⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1202,Z4165,Z1202,Z1202⟩,(R Z2060 u100 100),Z2781⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,Z1419,Z2311,Z2901⟩,⟨⟨Z845,Z3967,Z845,Z845⟩,(R u65 Z1670 65),(R u112 Z2487 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3563,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,(R Z4085 u29 29),Z1039,Z1039⟩,(R u6 Z1918 6),(R Z2697 u100 100)⟩,⟨⟨(R u42 Z440 42),Z3775,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u121 Z1260 121),(R Z2112 u106 106),Z2801⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R u42 Z2346 42),(R u121 Z2938 121)⟩,⟨⟨Z880,(R Z3987 u29 29),Z880,Z880⟩,Z1705,(R u121 Z2525 121),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),(R Z4107 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1952,Z2732⟩,⟨⟨Z504,Z3810,Z504,Z504⟩,Z1300,(R (R Z2194 u44 44) u59 59),Z2835⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,(R (R Z2404 u15 15) u48 48),Z3086⟩,⟨⟨Z928,Z4007,Z928,Z928⟩,Z1760,Z2568,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,(R Z4034 u29 29),Z978,Z978⟩,(R (R Z1824 u44 44) u52 52),Z2623⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1158 u95 95),Z4149,(R Z1158 u95 95),(R Z1158 u95 95)⟩,(R u71 Z2003 71),Z2761⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R u27 Z1385 27),Z2276,Z2887⟩,⟨⟨(R u1 Z804 1),(R Z3951 u29 29),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1638 u95 95),(R u112 Z2473 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,Z1890,Z2675⟩,⟨⟨(R u65 Z408 65),Z3735,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1212,(R u57 (R u42 Z2072 42) 57),Z2785⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,(R Z1423 u91 91),Z2320,Z2906⟩,⟨⟨Z854,Z3971,Z854,Z854⟩,(R u65 Z1681 65),(R u57 Z2496 57),(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3569,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,(R (R Z4090 u32 32) u100 100),Z1048,Z1048⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,Z1274,(R u42 Z2135 42),Z2805⟩,⟨⟨(R u70 Z664 70),(R Z3911 u29 29),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1505 u29 29) u32 32),(R u112 Z2358 112),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z889,(R Z3991 u100 100),Z889,Z889⟩,Z1725,(R u121 Z2532 121),Z3351⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),(R Z4111 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1967 7),Z2739⟩,⟨⟨(R Z524 u91 91),Z3818,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1318 u122 122),Z2202,Z2844⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,Z1525,(R u112 Z2413 112),Z3097⟩,⟨⟨(R Z948 u91 91),Z4011,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1772,Z2580,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R Z4019 u32 32),Z954,Z954⟩,(R Z1794 u100 100),Z2590⟩,⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4128,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨(R Z551 u44 44),Z3828,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u31 (R u27 Z1328 27) 31),Z2217,(R Z2857 u127 127)⟩,⟨⟨(R u112 Z775 112),Z3936,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1533,(R u112 Z2462 112),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3472,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,Z4041,Z984,Z984⟩,Z1869,Z2629⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1190,Z4155,Z1190,Z1190⟩,Z2023,Z2767⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,Z1412,(R Z2299 u61 61),Z2892⟩,⟨⟨(R u65 Z824 65),(R Z3956 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),(R u112 Z2479 112),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),Z4061,(R (R (R Z1025 u5 5) u23 23) u29 29),(R (R (R Z1025 u5 5) u23 23) u29 29)⟩,(R Z1902 u69 69),Z2684⟩,⟨⟨Z424,Z3754,Z424,Z424⟩,(R u57 Z1225 57),(R u57 Z2081 57),Z2791⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,Z1462,(R Z2328 u125 125),Z2911⟩,⟨⟨Z866,Z3976,Z866,Z866⟩,Z1693,(R u57 Z2505 57),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3577,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1060 6),(R Z4097 u32 32),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R Z473 u106 106),Z3789,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1291 u58 58),(R (R (R u42 Z2143 42) u44 44) u58 58),Z2812⟩,⟨⟨(R u70 Z674 70),(R Z3916 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R u112 Z2371 112),Z3052⟩,⟨⟨Z897,Z3998,Z897,Z897⟩,(R (R Z1745 u100 100) u106 106),Z2551,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z965,Z4025,Z965,Z965⟩,Z1800,Z2594⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4134,Z1105,Z1105⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨Z559,Z3832,Z559,Z559⟩,(R (R u27 Z1346 27) u59 59),Z2221,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z784 112),Z3942,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1627,(R u112 Z2466 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z989,Z4045,Z989,Z989⟩,Z1879,Z2641⟩,⟨⟨(R u1 Z385 1),Z3716,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,Z2040,Z2776⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1416,Z2304,Z2897⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1658 1),(R u112 Z2484 112),Z3303⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3546,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1034,(R Z4081 u29 29),Z1034,Z1034⟩,(R u6 Z1912 6),(R Z2694 u100 100)⟩,⟨⟨Z433,Z3763,Z433,Z433⟩,(R u121 Z1249 121),(R u121 Z2106 121),Z2796⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1478 u95 95) u125 125),(R u42 Z2336 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z875,Z3982,Z875,Z875⟩,Z1699,(R u121 Z2519 121),Z3328⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3599,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),(R Z4103 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1949 70),Z2727⟩,⟨⟨(R u27 Z484 27),Z3803,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1295 u58 58),Z2188,(R u63 Z2823 63)⟩,⟨⟨Z682,Z3922,Z682,Z682⟩,Z1516,(R u63 Z2394 63),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u27 Z913 27),Z4004,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1751,(R (R Z2565 u52 52) u58 58),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z975 u52 52),Z4029,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1821 u44 44),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3665,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨Z568,Z3839,Z568,Z568⟩,(R u27 Z1379 27),Z2259,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1635 u95 95),(R u112 Z2470 112),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z996,(R Z4051 u100 100),Z996,Z996⟩,Z1884,Z2645⟩,⟨⟨(R u65 Z402 65),Z3722,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1204,Z2064,Z2782⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,Z1420,Z2313,Z2902⟩,⟨⟨Z846,Z3968,Z846,Z846⟩,(R u65 Z1673 65),Z2488,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3564,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,(R Z4086 u29 29),Z1041,Z1041⟩,(R u6 Z1920 6),(R Z2698 u100 100)⟩,⟨⟨Z442,Z3776,Z442,Z442⟩,(R u121 Z1261 121),(R u42 Z2122 42),Z2802⟩,⟨⟨(R u6 Z651 6),Z3906,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,(R u42 Z2348 42),(R u121 Z2942 121)⟩,⟨⟨Z882,(R Z3988 u29 29),Z882,Z882⟩,(R u42 Z1707 42),(R u121 Z2528 121),Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3620,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),(R Z4108 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1958,Z2733⟩,⟨⟨Z507,Z3813,Z507,Z507⟩,Z1303,(R (R Z2195 u44 44) u59 59),Z2836⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,(R u112 Z2409 112),Z3087⟩,⟨⟨Z931,Z4008,Z931,Z931⟩,Z1763,Z2570,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,(R Z4035 u32 32),Z979,Z979⟩,(R (R Z1825 u44 44) u52 52),Z2625⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3691,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u71 Z2004 71),Z2762⟩,⟨⟨Z575,Z3858,Z575,Z575⟩,Z1389,Z2278,Z2888⟩,⟨⟨(R u1 Z806 1),(R Z3952 u29 29),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1639,(R u112 Z2474 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3512,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,Z1892,Z2677⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1213,(R u57 (R u42 Z2074 42) 57),Z2786⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,(R Z1425 u91 91),(R Z2323 u125 125),Z2907⟩,⟨⟨Z856,Z3972,Z856,Z856⟩,(R u65 Z1682 65),(R u57 Z2497 57),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3570,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),(R Z4092 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,Z1275,(R (R (R u42 Z2138 42) u44 44) u58 58),Z2806⟩,⟨⟨(R u70 Z667 70),(R Z3912 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1506 u29 29),(R u112 Z2359 112),(R u121 Z3027 121)⟩,⟨⟨Z892,(R Z3992 u100 100),Z892,Z892⟩,(R (R Z1741 u100 100) u106 106),Z2537,Z3352⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1968 7),Z2745⟩,⟨⟨(R Z525 u91 91),Z3823,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1319 u122 122),Z2205,Z2845⟩,⟨⟨(R (R (R Z763 u15 15) u32 32) u48 48),Z3932,(R (R (R Z763 u15 15) u32 32) u48 48),(R (R (R Z763 u15 15) u32 32) u48 48)⟩,Z1526,(R u112 Z2415 112),Z3098⟩,⟨⟨(R Z949 u91 91),Z4012,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1783,Z2583,Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)

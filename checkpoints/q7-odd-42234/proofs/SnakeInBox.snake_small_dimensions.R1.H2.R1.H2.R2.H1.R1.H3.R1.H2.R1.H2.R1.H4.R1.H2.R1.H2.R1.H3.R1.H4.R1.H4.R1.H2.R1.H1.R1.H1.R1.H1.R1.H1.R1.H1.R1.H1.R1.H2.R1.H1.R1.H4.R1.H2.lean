import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2470805 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363505) (lf 155653) (lf 155653)) (node (lf 725166411895472272) (lf 10201735192) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614297269) (lf 46734747664404)) (node (node (lf 385041) (lf 1157564759124410608) (lf 385041) (lf 385041)) (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 6376087631)) (node (node (lf 117108525703317) (lf 3178809) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 10201636888) (lf 50031738707987) (lf 50031738707987)) (lf 1482805) (lf 981897982156300482) (lf 68727060930605))) (node (node (node (lf 1597587) (lf 1859763) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 136901614182553) (lf 47834259308566)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 252224121671548936) (lf 116560715481146) (lf 252224121671548936) (lf 252224121671548936)) (lf 12819325087) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449468967) (lf 125908377182403) (lf 131407277777123)) (node (node (lf 981886983818403986) (lf 14630821978) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996995733) (lf 5436465223) (lf 132507057823949))) (node (node (node (lf 581639) (lf 17181941996) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 102816351084699) (lf 119311374647448)) (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 6789194545579406164104) (lf 16912449608) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819341489) (lf 6308888608)) (node (node (lf 7896026205551489900678) (lf 3277139) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11215841098488869093392) (lf 98530627489893313900199942) (lf 136905372803303)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 279253966913945638) (lf 16040714439) (lf 13503584177088541343790))) (node (node (node (lf 368645) (lf 140754603065566) (lf 368645) (lf 368645)) (node (lf 56627600613411) (lf 117659019165736) (lf 56627600613411) (lf 56627600613411)) (lf 11658900734477227950108) (lf 745549)) (node (node (lf 46731190509587) (lf 3309861) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550791339) (lf 139652339056726) (lf 12550791339) (lf 12550791339)) (lf 1153025970829459632) (lf 1859747)) (node (node (lf 101715094462613) (lf 3244399) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 43985364631560) (lf 15906660523)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 1515577) (lf 131955422757008) (lf 140203773452495)))) (node (node (node (node (lf 286727) (lf 141303419314385) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 12080783412) (lf 3422855203) (lf 3422855203)) (lf 101717107875993) (lf 14497259668)) (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 8523604055)) (node (node (lf 7822122132367603810436) (lf 3178813) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286629) (lf 7315529805) (lf 13429788193594314162220))) (node (node (node (lf 73733) (lf 141303956185273) (lf 73733) (lf 73733)) (node (lf 1351717) (lf 15436226662) (lf 1351717) (lf 1351717)) (lf 34638576115739) (lf 119311441649815)) (node (node (lf 139273) (lf 3293453) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 126456320278586) (lf 101716168335525) (lf 101716168335525)) (lf 17114325175) (lf 140202699612319)) (node (node (lf 100615582834835) (lf 3342663) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 1026937276495052932) (lf 131407277777063)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 846777897163571364) (lf 6375989319) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (lf 846779546229620890) (lf 6376087635)) (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123400) (lf 125358553464916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248542905) (lf 6778806307)) (node (node (lf 13745439023113) (lf 3162463) (lf 13745439023113) (lf 13745439023113)) (lf 11879702697) (lf 127007486173379) (lf 132506789388457)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 279253416822489110) (lf 5436465225) (lf 16175194319))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 12685107357) (lf 8389353549)) (node (node (lf 46732801155093) (lf 3260711) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 1153024871049330848) (lf 55531981545509)) (node (node (lf 119307817394325) (lf 3252619) (lf 119307817394325) (lf 119307817394325)) (lf 3959840803) (lf 1486237360290627659) (lf 16040681643)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 5704933395) (lf 62129856946257)))) (node (node (node (node (lf 9518817198302440767492) (lf 8892402629997261095088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 12483436602) (lf 6644129827) (lf 6644129827)) (lf 12416622745) (lf 1761367)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 52232909938767)) (node (node (lf 30238247673875) (lf 3162431) (lf 30238247673875) (lf 30238247673875)) (lf 8707709976289488486564) (lf 55531042021443) (lf 61029808365639)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 2213861519564692815892) (lf 14027432139) (lf 16175177933))) (node (node (node (lf 1122437) (lf 140754200363192) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 16644186232) (lf 55528894275619) (lf 55528894275619)) (lf 270248416591036442) (lf 118761685827734)) (node (node (lf 1187977) (lf 3244303) (lf 1187977) (lf 1187977)) (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 1004422578034032798)) (node (node (lf 118209782161559) (lf 3260747) (lf 118209782161559) (lf 118209782161559)) (lf 16040452267) (lf 47833655337027) (lf 1071984270166999206)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 14027448523) (lf 69826572574823))) (node (node (node (lf 79791760533807327459983364) (lf 8523726910) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 136349643374616) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 122610245001371)) (node (node (lf 12013707411) (lf 3178785) (lf 12013707411) (lf 12013707411)) (node (lf 1342104577880981547) (lf 138552693194836) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 17248526521) (lf 15504023779)) (node (node (lf 31338296188949) (lf 3309923) (lf 31338296188949) (lf 31338296188949)) (lf 132503030833321) (lf 1035941177349128326) (lf 1080992019110461608)) (node (node (lf 6375612447) (lf 12214919222) (lf 6375612447) (lf 6375612447)) (lf 100617327796375) (lf 62127843418185) (lf 132507192058031))) (node (node (node (lf 1286277) (lf 17249067261) (lf 1286277) (lf 1286277)) (node (lf 88859811084653856798556166) (lf 100067638165556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021045) (lf 696349)) (node (node (lf 83418980840616371454885892) (lf 3244331) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 131956697071716) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 55531914428452)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170915) (lf 13893214411) (lf 130857723052202)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119913) (lf 6107586627) (lf 62129789599792)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 14228267092) (lf 12013838499) (lf 12013838499)) (lf 136901614280857) (lf 52232641372183)) (node (node (lf 1302663) (lf 3178761) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 136351656640566) (lf 26940786647049) (lf 26940786647049)) (lf 11732696719070832476190) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (lf 7449485359) (lf 97926090784102505085681668) (lf 60480052543558)) (node (node (lf 120409073868947) (lf 14228168788) (lf 120409073868947) (lf 120409073868947)) (lf 270245118056103956) (lf 15906513101) (lf 15906676909))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 103916399583387) (lf 119311441764505)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 128104984289445) (lf 15301640264) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833775) (lf 778321)) (node (node (lf 118209782210711) (lf 3342673) (lf 118209782210711) (lf 118209782210711)) (lf 8781505959783715651750) (lf 56630687899719) (lf 1071983720075411622)) (node (node (lf 499741) (lf 17046741118) (lf 499741) (lf 499741)) (lf 34638307680295) (lf 13893198023) (lf 69826572574767))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 8412526040113556504708) (lf 100066832859176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570810925) (lf 122060489179290)) (node (node (lf 801725406134829203) (lf 3293473) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234467) (lf 126458199326806) (lf 11611234467) (lf 11611234467)) (lf 17248493745) (lf 1892579)) (node (node (lf 252215324504653832) (lf 3309933) (lf 252215324504653832) (lf 252215324504653832)) (lf 1466419) (lf 44535120437257) (lf 16040960227)) (node (node (lf 6375596055) (lf 1105992) (lf 6375596055) (lf 6375596055)) (lf 855785096552530070) (lf 132505178595533) (lf 16040911055))) (node (node (node (lf 1679517) (lf 141304224751857) (lf 1679517) (lf 1679517)) (node (lf 127004935774371) (lf 117659824472116) (lf 127004935774371) (lf 127004935774371)) (lf 12685058205) (lf 8389304349)) (node (node (lf 99516339626131) (lf 3244337) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 131956831289446) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 128108474425509)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282388627) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 10625473221738958618640) (lf 16912539772) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11511308765289750265880) (lf 5704933445) (lf 141303419363561))))) (node (node (node (node (node (lf 286725) (lf 141303419347177) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 11274616849) (lf 1335331) (lf 1335331)) (lf 12416639145) (lf 119311307415701)) (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971869) (lf 8523604059)) (node (node (lf 117110136316053) (lf 3211577) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638579237) (lf 1679437) (lf 68726792429645))) (node (node (node (lf 1597603) (lf 1851570) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 15301640209) (lf 12013887651) (lf 12013887651)) (lf 9150418326558640242840) (lf 51682885550102)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 252227970163589128) (lf 117660227125306) (lf 252227970163589128) (lf 252227970163589128)) (lf 17114325179) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 3162439) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449600047) (lf 125908377247941) (lf 128108608643271)) (node (node (lf 981886983952621714) (lf 15301640197) (lf 981886983952621714) (lf 981886983952621714)) (lf 99517816152213) (lf 6376005711) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 140754468831420) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 10201137176) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221098) (lf 136354006220952)) (node (node (lf 3422740499) (lf 3211543) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123428) (lf 17046683720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819341473) (lf 1859683)) (node (node (lf 7896026205551422750854) (lf 3178845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11216124826914795126800) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 279253966913945622) (lf 16040845519) (lf 13503584176538181550126))) (node (node (node (lf 630789) (lf 140754603065534) (lf 630789) (lf 630789)) (node (lf 30239724216359) (lf 119858042454056) (lf 30239724216359) (lf 30239724216359)) (lf 11658900734477227884572) (lf 1024091)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550758563) (lf 125358956118106) (lf 12550758563) (lf 12550758563)) (lf 1153025970829459616) (lf 1876069)) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 43985364615176) (lf 15906463915)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 31339772813353) (lf 5839167571) (lf 140203773452463)))) (node (node (node (node (lf 286739) (lf 141303419314353) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 12214255633) (lf 6644080675) (lf 6644080675)) (lf 136901614297257) (lf 118761551593620)) (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 8486285992611741450374) (lf 12214403126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 6376054815)) (node (node (lf 7822230218758660702340) (lf 3195197) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 1062975421309026468)) (node (node (lf 120407194837147) (lf 12214255621) (lf 120407194837147) (lf 120407194837147)) (lf 33538930286613) (lf 630853) (lf 13429788191944442740780))) (node (node (node (lf 172037) (lf 141303956054201) (lf 172037) (lf 172037)) (node (lf 29139809902627) (lf 16107044881) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205636650) (lf 122609976533143)) (node (node (lf 270353) (lf 3326221) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (lf 17114325167) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (lf 16040468655) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 846777897163571348) (lf 7449731143) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 855786745484361882) (lf 6107586587)) (node (node (lf 3025491222364862709779) (lf 3195163) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8560118009301034107016) (lf 126458065109076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819243169) (lf 6913024067)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 127008023044291) (lf 136904835899561)) (node (node (lf 2214846491) (lf 12080021511) (lf 2214846491) (lf 2214846491)) (lf 101717107957927) (lf 62127843434569) (lf 16175194287))) (node (node (node (lf 1286289) (lf 140203706269886) (lf 1286289) (lf 1286289)) (node (lf 56628540137507) (lf 136350717116456) (lf 56628540137507) (lf 56628540137507)) (lf 16980091067) (lf 8389353501)) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 59930162274341)) (node (node (lf 119307280490633) (lf 3187075) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 1486237360156401730) (lf 15235375275)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 66524279136297) (lf 6107619411) (lf 62129856946225)))) (node (node (node (node (lf 1204357) (lf 9445818464107209818288) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 589841) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16711622837) (lf 52232641470535)) (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3211583) (lf 47830433718291) (lf 47830433718291)) (lf 1433647) (lf 55530505183301) (lf 61029808365607)) (node (node (lf 102815008776339) (lf 589829) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986916) (lf 13758980293) (lf 16175177901))) (node (node (node (lf 1220741) (lf 140754200232120) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 16912449553) (lf 29140078370853) (lf 29140078370853)) (lf 279255615845777434) (lf 999917878962077846)) (node (node (lf 1319057) (lf 3260687) (lf 1319057) (lf 1319057)) (node (lf 128105521160359) (lf 14227767368) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 1144036915530088606)) (node (node (lf 100615985488019) (lf 3342667) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 56629748359235) (lf 8781695141208057757862)) (node (node (lf 270365) (lf 16912449541) (lf 270365) (lf 270365)) (lf 1499191) (lf 14027448519) (lf 62129856897103))) (node (node (node (lf 79791760605864921497911300) (lf 8523595838) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 138548666662936) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860085) (lf 14899962058)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 12685025441) (lf 1876195)) (node (node (lf 31338296188937) (lf 3178861) (lf 31338296188937) (lf 31338296188937)) (lf 16174686381) (lf 1035945575865442438) (lf 1117020816129425576)) (node (node (lf 2080595991) (lf 12482723847) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 7583965261) (lf 140203907735759))) (node (node (node (lf 1417349) (lf 141304358969585) (lf 1417349) (lf 1417349)) (node (lf 88859811120682653817520134) (lf 102266661453876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 139100906021037) (lf 1024077)) (node (node (lf 86321931657363) (lf 3309867) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 59380406452260)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170899) (lf 120410282221763) (lf 129757540335786)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 66524279119897) (lf 6107586579) (lf 62129655382064)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 14362001425) (lf 15235063971) (lf 15235063971)) (lf 12416524441) (lf 51682885648454)) (node (node (lf 1433735) (lf 3211529) (lf 1433735) (lf 1433735)) (node (lf 2066251531580122365960) (lf 138550679928886) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 11732696719070564040734) (lf 69825364418639)) (node (node (lf 47830836371475) (lf 3178821) (lf 47830836371475) (lf 47830836371475)) (lf 4228243499) (lf 97926681115943859833552900) (lf 60480052543526)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524872212) (lf 15906480325) (lf 16980484301))) (node (node (node (lf 73735) (lf 8389500989) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911276715) (lf 136903762043033)) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160357) (lf 15435874376) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833759) (lf 778273)) (node (node (lf 6715326495144419672198) (lf 3162451) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450033) (lf 56630151012419) (lf 132506789404901)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 34638307680279) (lf 14966972619) (lf 69826438291535))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 14698496154)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 12550774955) (lf 131955757547606) (lf 12550774955) (lf 12550774955)) (lf 17248493729) (lf 15504007363)) (node (node (lf 252219172996694024) (lf 3342701) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691421747) (lf 43985364631620) (lf 16040960203)) (node (node (lf 6375858207) (lf 14227767303) (lf 6375858207) (lf 6375858207)) (lf 828762948696850582) (lf 114912791199888) (lf 16040911023))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 100617059377319) (lf 119858847760436) (lf 100617059377319) (lf 100617059377319)) (lf 16980091061) (lf 12839492371139302883356)) (node (node (lf 117108525670547) (lf 3260721) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 3615931174303144902723) (lf 130307497681093)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 13893198019) (lf 62129722662989)) (node (node (lf 10805829789) (lf 17046683655) (lf 10805829789) (lf 10805829789)) (lf 12416639157) (lf 5704933397) (lf 132507192074449))))) (node (node (node (node (node (lf 548869) (lf 132507057856689) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 11275477032) (lf 2617548835) (lf 2617548835)) (lf 12416639129) (lf 14497259716)) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 9298010295745849426076) (lf 6376087583)) (node (node (lf 117110136348821) (lf 3277113) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 139654083887216) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 1062977070778040516)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 630859) (lf 68726792429613))) (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 15302008932) (lf 15235113123) (lf 15235113123)) (lf 1531963) (lf 122610110881991)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 252227970163572744) (lf 119859250413626) (lf 252227970163572744) (lf 252227970163572744)) (lf 12819292335) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3211591) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702699) (lf 954875284410613892) (lf 128108608643239)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 7449747535) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 17181941948) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 116558433779736) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844221082) (lf 136354006204568)) (node (node (lf 5570224147) (lf 3227927) (lf 5570224147) (lf 5570224147)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542909) (lf 6913040483)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (lf 11216124826914660876304) (lf 98531217821735768159698950) (lf 136904835915945)) (node (node (lf 12684861589) (lf 10201653272) (lf 12684861589) (lf 12684861589)) (lf 252231819058266134) (lf 8781650092566125297862) (lf 16175194343))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 12685107381) (lf 745501)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 837765199746654370) (lf 126458467762266) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153025970829394080) (lf 59930162520133)) (node (node (lf 119307817394327) (lf 3309935) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 1663051) (lf 16040878283)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 31339772813337) (lf 6107603027) (lf 9372026984762097385646)))) (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 12215001142) (lf 2886000675) (lf 2886000675)) (lf 136901614297241) (lf 14295793812)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 8486322024707362447494) (lf 116560447045686) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 8523604047)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15906218149) (lf 55530236715075) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 31339638464533) (lf 7315497029) (lf 16175177957))) (node (node (node (lf 303109) (lf 136904835801273) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 16107315312) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636634) (lf 122060287959238)) (node (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 136351925076026) (lf 101716705222823) (lf 101716705222823)) (lf 17114325151) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 3195211) (lf 100615985504407) (lf 100615985504407)) (lf 11745452199) (lf 1026937276964839556) (lf 131407143297191)) (node (node (lf 237595) (lf 16107217008) (lf 237595) (lf 237595)) (lf 828761849185206420) (lf 7449862223) (lf 9298240007367613317292))) (node (node (node (lf 40134926082057) (lf 69826438225983) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 1548349) (lf 52232909905947)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 17248542897) (lf 6913024035)) (node (node (lf 31338296188951) (lf 3195235) (lf 31338296188951) (lf 31338296188951)) (lf 16174686383) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 101717107859607) (lf 7583965263) (lf 140203907735783))) (node (node (node (lf 1417361) (lf 141304359002361) (lf 1417361) (lf 1417361)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 696397)) (node (node (lf 83417800140907063963435012) (lf 3162411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009387) (lf 139652607492186) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 59380406698052)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (lf 12282405043) (lf 113813212455107) (lf 130857723248842)) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (lf 66524279136281) (lf 5839151171) (lf 62129789829200)))) (node (node (node (node (lf 1335429) (lf 9445818464106941382832) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1187912) (lf 11208532131) (lf 11208532131)) (lf 101716973658265) (lf 52232641470487)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672799) (lf 52232909938719)) (node (node (lf 30238650343447) (lf 3277119) (lf 30238650343447) (lf 30238650343447)) (lf 3288719399) (lf 55531042054213) (lf 56631493189671)) (node (node (lf 120407194820755) (lf 1089608) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986900) (lf 15906480331) (lf 16980484325))) (node (node (node (lf 1351813) (lf 136904768684216) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 16912621692) (lf 55528357437477) (lf 55528357437477)) (lf 103916399648939) (lf 122060220711062)) (node (node (lf 1450129) (lf 3293455) (lf 1450129) (lf 1450129)) (node (lf 101716705222821) (lf 14362001480) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 1144036915530023070)) (node (node (lf 118208171532435) (lf 3178833) (lf 118208171532435) (lf 118208171532435)) (lf 16040452263) (lf 47834058006599) (lf 1044962122311188646)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 34638441930791) (lf 14966989007) (lf 62129856897071))) (node (node (node (lf 684626317392527492) (lf 69826371108926) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860077) (lf 122060489179290)) (node (node (lf 12013723795) (lf 3244321) (lf 12013723795) (lf 12013723795)) (node (lf 11745468587) (lf 119861129461846) (lf 11745468587) (lf 11745468587)) (lf 17248526513) (lf 15369789635)) (node (node (lf 2066179465188917542920) (lf 3195245) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 16174686377) (lf 40136939708425) (lf 1117024664621465768)) (node (node (lf 4228112411) (lf 12483354682) (lf 4228112411) (lf 4228112411)) (lf 7010591510958326464662) (lf 7583965257) (lf 140203907735727))) (node (node (node (lf 1679493) (lf 17249067257) (lf 1679493) (lf 1679493)) (node (lf 88859811120685952352403462) (lf 12080185396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021021) (lf 1024029)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 130307766132963)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550856883) (lf 13758980291) (lf 130857051963562)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 132507192107241)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 16711622825) (lf 423386199232135190)) (node (node (lf 1695879) (lf 3227913) (lf 1695879) (lf 1695879)) (node (lf 252227970163589156) (lf 139650191573046) (lf 252227970163589156) (lf 252227970163589156)) (lf 12819325111) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3195205) (lf 47832446984211) (lf 47832446984211)) (lf 7449468971) (lf 117111747289283) (lf 56631426072614)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740197) (lf 1062963875027697860) (lf 16980484269))) (node (node (node (lf 188423) (lf 8389492796) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911276699) (lf 136903762026649)) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 128104447385737) (lf 16107044936) (lf 128104447385737) (lf 128104447385737)) (lf 9371806279240076607646) (lf 6376005665)) (node (node (lf 7895918115861830975622) (lf 3195219) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62125695688745) (lf 56630687883331) (lf 136904835916005)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 30239992635415) (lf 16040714443) (lf 69826438291503))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 25841275035683) (lf 11274879016) (lf 25841275035683) (lf 25841275035683)) (lf 11658617006051033448476) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 136353804124246) (lf 102816082649251) (lf 102816082649251)) (lf 17248428193) (lf 15504007331)) (node (node (lf 252219172996677640) (lf 3162479) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959857203) (lf 360328107062231048) (lf 16040960171)) (node (node (lf 10805829787) (lf 14228185172) (lf 10805829787) (lf 10805829787)) (lf 855785096552431766) (lf 1080978823360118928) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 17249050865) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 16980091053) (lf 1826911)) (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 130307766132933)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 12550824083) (lf 14698537163) (lf 62129722662957)) (node (node (lf 10805829785) (lf 17046757502) (lf 10805829785) (lf 10805829785)) (lf 101717107974313) (lf 46734814781461) (lf 132507192074417))))) (node (node (node (node (node (lf 155655) (lf 141303419347121) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 12080021521) (lf 2885984291) (lf 2885984291)) (lf 16711622839) (lf 118761551593620)) (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 127005875364007) (lf 139650057355316) (lf 127005875364007) (lf 127005875364007)) (lf 1564735) (lf 6376054863)) (node (node (lf 6641530511650192507012) (lf 3309881) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 1017924579749298371) (lf 1062977070778040484)) (node (node (lf 87421711769747) (lf 12080021509) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 663629) (lf 13429734148748914294828))) (node (node (node (lf 1089541) (lf 141303956185305) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 15435874321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638710399003) (lf 122610110881943)) (node (node (lf 1187857) (lf 3260685) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 125356808634426) (lf 97318121824421) (lf 97318121824421)) (lf 12819292319) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 3227975) (lf 87421443301523) (lf 87421443301523)) (lf 11879702695) (lf 1026932878448541828) (lf 131407277777095)) (node (node (lf 2214830107) (lf 15435874309) (lf 2214830107) (lf 2214830107)) (lf 6936804533563976614036) (lf 7449731147) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 16980476092) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 117657945423896) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844155546) (lf 1794139)) (node (node (lf 3422773267) (lf 3277079) (lf 3422773267) (lf 3422773267)) (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819308721) (lf 6778806339)) (node (node (lf 18143619768341) (lf 3342685) (lf 18143619768341) (lf 18143619768341)) (lf 11879702701) (lf 118211393151171) (lf 136905372803301)) (node (node (lf 846764701413228692) (lf 11274616839) (lf 846764701413228692) (lf 846764701413228692)) (lf 279253966913847318) (lf 1712209) (lf 17114734831))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 12685107373) (lf 8389353557)) (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (lf 1153025970560958624) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 3342703) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 1486230763086635074) (lf 16040878251)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 66524279136309) (lf 5704933443) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 12416622761) (lf 118761551593620)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 8523603999)) (node (node (lf 1237015) (lf 3309885) (lf 1237015) (lf 1237015)) (lf 15906349229) (lf 55530505150531) (lf 1892455)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 33538661720085) (lf 893005) (lf 16980517101))) (node (node (node (lf 565253) (lf 140754200363224) (lf 565253) (lf 565253)) (node (lf 29140078338083) (lf 16643981329) (lf 29140078338083) (lf 29140078338083)) (lf 279256166205571098) (lf 122060287959190)) (node (node (lf 663569) (lf 3211535) (lf 663569) (lf 663569)) (node (lf 97318121824393) (lf 138550948364346) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309487) (lf 1144036915530088654)) (node (node (lf 118208171548823) (lf 3244363) (lf 118208171548823) (lf 118208171548823)) (lf 12819226795) (lf 1630279) (lf 1071984270166999238)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 846776247694688404) (lf 4058707078566841499718) (lf 1957999))) (node (node (node (lf 79790579942186610048679940) (lf 8523726942) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 131951596797976) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 423388398255423514)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 1342097980676988962) (lf 136353669906516) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248542881) (lf 13060754226330580041762)) (node (node (lf 18143619751945) (lf 3228003) (lf 18143619751945) (lf 18143619751945)) (lf 11879686313) (lf 963883583311200390) (lf 1117024664621465828)) (node (node (lf 4228128799) (lf 12214255623) (lf 4228128799) (lf 4228128799)) (lf 105015642841239) (lf 5436448841) (lf 132507192058063))) (node (node (node (lf 1679505) (lf 141304359002353) (lf 1679505) (lf 1679505)) (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665309) (lf 1024085)) (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 59380406698020)) (node (node (lf 6789122479188201341064) (lf 57349) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 120410416455883) (lf 130857723248810)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 5839151123) (lf 62129789829168)))) (node (node (node (node (lf 1597573) (lf 9445818463007429755056) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 14227767313) (lf 11476967587) (lf 11476967587)) (lf 136901614280873) (lf 47834326425623)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 131953610063926) (lf 26940786663433) (lf 26940786663433)) (lf 11732412989545260630046) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 3309887) (lf 47830836387863) (lf 47830836387863)) (lf 4228259887) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 120409073901723) (lf 14227767301) (lf 120409073901723) (lf 120409073901723)) (lf 252230719546621972) (lf 14027432133) (lf 15906676941))) (node (node (node (lf 1613957) (lf 1153058409375531192) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 103916399648923) (lf 136903762043093)) (node (node (lf 1712273) (lf 3326223) (lf 1712273) (lf 1712273)) (node (lf 97318121808009) (lf 14630469704) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866527) (lf 1144036915261587614)) (node (node (lf 118209782145171) (lf 3211601) (lf 118209782145171) (lf 118209782145171)) (lf 16040583343) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 237589) (lf 17046683653) (lf 237589) (lf 237589)) (lf 34638441930775) (lf 16040730831) (lf 69826572574799))) (node (node (node (lf 756683911430455428) (lf 69826371108926) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860061) (lf 14899962010)) (node (node (lf 12013756563) (lf 3277089) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (lf 17248526497) (lf 15369789603)) (node (node (lf 252219172996694036) (lf 3244397) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855234388183685070992) (lf 44535120453641) (lf 1117024664621449384)) (node (node (lf 4228112407) (lf 589831) (lf 4228112407) (lf 4228112407)) (lf 855785096552530086) (lf 101553901283135817486237712) (lf 17114718439))) (node (node (node (lf 1417373) (lf 17249067249) (lf 1417373) (lf 1417373)) (node (lf 100616656707747) (lf 116560312827956) (lf 100616656707747) (lf 100616656707747)) (lf 12685058221) (lf 8389304397)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 139653278580836) (lf 4094009381) (lf 4094009381)) (lf 5570617411) (lf 128108474425541)) (node (node (lf 7969822190145161576584) (lf 139269) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388643) (lf 14698520779) (lf 1941613)) (node (node (lf 2214830105) (lf 16912449543) (lf 2214830105) (lf 2214830105)) (lf 11511025036863824265240) (lf 1744981) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 6577340466) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 16711622809) (lf 51682885648406)) (node (node (lf 1433759) (lf 3293449) (lf 1433759) (lf 1433759)) (node (lf 216195324652584968) (lf 12482838586) (lf 216195324652584968) (lf 216195324652584968)) (lf 12819325103) (lf 105785658223678075989245982)) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (lf 4228243495) (lf 125907840311491) (lf 60480052314150)) (node (node (lf 981886983952629915) (lf 14630469637) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973740181) (lf 1695823) (lf 139104396091621))) (node (node (node (lf 319495) (lf 141304224653501) (lf 319495) (lf 319495)) (node (lf 88255274414894044026257412) (lf 100065759117336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911211163) (lf 136354006221012)) (node (node (lf 5570207763) (lf 3277077) (lf 5570207763) (lf 5570207763)) (node (lf 128105521225897) (lf 16643981384) (lf 128105521225897) (lf 128105521225897)) (lf 12819341497) (lf 663585)) (node (node (lf 7896026202252887867526) (lf 3227987) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 62125695672361) (lf 56630687948871) (lf 128108608659625)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 34638307581975) (lf 14966972615) (lf 13503521126143398363182))) (node (node (node (lf 237573) (lf 140203773386943) (lf 237573) (lf 237573)) (node (lf 30239321546787) (lf 116559507521576) (lf 30239321546787) (lf 30239321546787)) (lf 11658900734477227950124) (lf 745557)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452195) (lf 138552827412566) (lf 11745452195) (lf 11745452195)) (lf 855787295642878112) (lf 1859779)) (node (node (lf 88520954929301) (lf 3211631) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 40136872591368) (lf 15906660555)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (lf 855784546461073558) (lf 131955422773392) (lf 17114718383))) (node (node (node (lf 253969) (lf 17249018097) (lf 253969) (lf 253969)) (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 16980091037) (lf 6376087639)) (node (node (lf 99516339658901) (lf 3326257) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 139653412798566) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 6863008549520194945170) (lf 14698504387) (lf 68727060930637)) (node (node (lf 10805813401) (lf 10200743953) (lf 10805813401) (lf 10805813401)) (lf 101717107974297) (lf 5704818709) (lf 141303419363537))))))
set_option maxRecDepth 524288 in
private def p2470805 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x213a611c47b07f6138a610c35509cd0a6e14d8982983f11c42224c1d86ea0f6260dc02f0056305a60cc7dd10c1305e2f18600982b0db420083d898271a84608c57d0cb9303e28e8604981b1eac03e4c0b8542260a604c875180f1d1420e883097a72f3c4c9486990d2121c4cd8005029a074c087805f005a00ac000896f17a6262c0928be3118610a64c388891196060c214839697a7043c1dd8bd317bd300633e884e97a700b40158c0117a530163e688629803121c0f9817b180e121c0bd8c05133e103c6004c07936e1234591898e980b25e44b886a303e22ce44354c03881e07cc600cc0109c611ec5ff4c0190e22ffe33189b297fb18dc41a4b958c6e2e544cb4bfb8c6e20ca5cac02f00562e525fcc637105d2fde31b8bf58e7a20d25f9c67d10a52fc643a8bef882620c25f6c02d00562fae1ad839697d321d44184bdb89462c8a5dfc6a30cad21a6002814d03a6043c02f800112de21a44c5812511862314444888d119622c40c18bbf17b6269a5f3c68310a52f9633e862e97b72f6c5ef4be386da0fec1ec4bdb84fe1c544c3835d005a00ac13f8bda977f2f7c5f1835906ba261c1fe83d909522efc4db4be388062efc4db84a907b20db45f0cbb5130d21a64348bdf93062f76016802905412f663528634977f25dc4b7885310a216b45ee486987820d6440d835b06c6261c213c98f081e11945df89a304a20ea21dec35509d109ce4bc897104e61aac35680a484e725e44b886350a9a1cb405284ad10d100160a681d3021e00141de811904e50f563e38860872321ec422427384e6262c4c1825b00be000c000896f090e0c7c13788e51112232c0c18429084e0e444c3836d07fa0f52139c98b1306096c02f8003000225bc5ec8bdf04e6239444487151196261c1ae818297bf2f6440e881b174e0d6402f8977000225bc38a83df130e0d744c781830966232c4db888910a222bc5eec7bd01212f6e38a8bd297b32ed438a898697af10745eac35505912f4e1cb8986977311f403e43bd800a260c12d814d03a6043c02f800112de0ef44c5812511862224465818317721c561b683fd07b50ef6002814d077a1c525e8c99313562f3e017802917812f3643d88329797105c41a4715828a1c525e2c7b110a11c564c1825b12f225c4016802b004e1c545e289a7072e261c2078bc91346094402a82c697931b145df4bc5805e00a44c9855f0a5e1cd436186d1177e268a38ac983005e00a45e289a71326157c2b187150baa2efc4d5874913452f1e3bc89a2978b00bc01487431787264c4d58bc18baa158a5dfc02f005a1bc25dec6a30c692eee29b871892631b1437848e992e2009c448c37906ee00922d7c96911cd15ae203883080c71f143984005829a00b401482a5062a23a408c898b03a6043c02f8977000600044b78005012222bc4588889111a232c473818504ea17ac12d867f0c361c5c38a884f136e12a41ef8359103d00160e98bbb062a074c031806100be25dc00280011732061446488cf110a224447a893106861ecc2b585ae97770c5402f8003000225bc13a88e311ca221444488f5119606142f586910c3616842d5884f136e01844bb83430cc61fb44d98b938eee2e46438884091d305340e9800112de2e4409288c5118e223444888b111d22e4a5dcc987176f0d745dac02d00560e5a5d9c40710652e4e4bb896f176609945c98090976700b4014800312de09d418a82a4976318dc39e841310692ebe39e882e975b1edc4284b9183a6098c1338b90971f25dc0178029000a25bc5c74bab8f2a210a5d4c4a9136d2e9e29f861b0b5a1c625d2c413174721fc4184ba1805a00a41524b9f9162249e4b48926972f02445cb88ae973b264c5cdc5390abd2e662f586910a7e186a5cbc88911de0b3a5cac5e50c012e4e5c48992872300b40158390972325dc0178029000a25bc4c98b89171f0244458888d124e15142af4b89805e00a45c44b8d88f613a25c5c36d08020f6a5c4c55f0b42158a5c3c35d08a60e4a5c2c35b07c60e5a5c1c5150de12e0636286ee96ff1dfc3c0806896fb148c30183af08f22dee23b807c96f318dc3174b778e121c1c2cd87a300f92dd638487070b3614925b5c5c116d52dce3f185c101492dc6171877496df09e43a2873496db1f143ba4b6b866e029216bc87310c10b4e0c88199032e0b4c01282d705ba01f42b780a485a706440cb85730af201f416980a496d3165432d4b678b2a21025b2c4370cad2d8e25b84b501492d8636b882296bf047c08e8b1c96bb08a43854b5b81aa208a5acc4b70d5a21aa5abc44503de195a5aac1990cad2d4e28886ec96a304641e14b4f84ce0f025a6c87110892d2e438886296931d7442c8842968f10ec4114b458d521a9c0524b438db2208a5a0c88700212cfe38587050e960952594c01104722ca259ec37b06fa009259dc76f0eea0c3c2ca807c96731f7c3ee80a4966f22bc59ac06916672224451488391060042598c6df0afe1dca597c775165b1b7c370802496570044594c069110625ac4504b278f3a1e6c03e4b258afa1a9c3294b2386de11942224b21891a214258fc5790a0d2c76135826d16370044048888712da22ba58cc889162f22bc0484b158a0213fc3b64b13826218c2588c27f0e6916be29f86870b9a16ba587c19b002601f2586c033019e06f40cd809300f9) (ReplayFast.packedGroup 6 0x18e43184c958f8a1cba649c7af109d32461aa84e0991f0d3c1654c8d84ee0f6a645c7cf0e5d32263bb8704990f13f43024c8584b61ce2641c48d186132060178029173531fe361825b0e6131f620f883298f710644194c798db21cba639c25b07b5317e4cb8bd19836266a5d4c4a907b12e7631d8834971f1f1c16b471583e605da000c10f173a26bc000811913162f441fa83f31306261c5f18ba90e2a2f8c13f8487171d30f60488497122b22cc4b18914986b096c38f4c0b84a21d243834bd1800204644c5810f17a226dc2548be3130e00b40158029072e0d641ec83df0806096c605490b92da242a5e8c02d005631cc5e8898698431e3c4204c038a721c625eec6d3104522de0cc80d88003043c5ce89af000222dc4c583f3005a00ac5e8cbb7072e263c1ac88cb093a100c1ef898304b62f7245bcb9d135e0fcc5f64001973a26bc000898b021e261c5f184a9136e0db41fd83db090e22dc1fa898304fe2e3e4d3885117921ec44d189ab04a21d243698b898f1a1c1a45bc0011316043c4c3899b17c612a44db8487005600a442988b702b90a6e460896b11a109ce2d18c3c8003043c5ce89af130e04545e88001053609cc4db4427881e3082139c02900560fb44cd815d028a09cc61a84271306121c601899f0d462192139c99b03e625e44b88027134e2f4c4d58993171201544c1840f06aa1d0c27382c9095609ca5c4cb8917ba098c5c7442783e60fb461a842717a6260c4d583bd089a1194216898e8537261c5e8829a877b103c1de429b805200ac5ce89af07da266c087815d03e60a6c45b8852853700b40148487077e12344c7846509ca138c19d840f053525264b5894897a32e744d789871336043c5e889b310e221f44db89ab07da00ac014815d116e214c427848d0f62263c4d38bdf86de2d0a5e8cbdf136e21dc5e84c578692137a61bc36f08ca0ea2213c3ed186a260c1ac881b06c6109a61ac26717b92f7e4c3884b005200ac5ce89af07da05740f98839021e220445b8853090e0efc246898f08ca2f7c5ffc40f06aa137a45bc02f005219f435e86350a5e2ffa44bc091112e22da5cecc5f0232262c0878c57186a30dc4c383ef173a260a61bc10f18be04644c58c37182931de229842c986b0f84016802b186a261c43d88cb1366263c1ae8453073131d62ea86c0986b305424388751869315e0878c5f0232262c62b8987080e232c636cbb7131d315e62f81191316043c6368407005200b45f18b8b0952096c4db8c57181531ce5f18c71890e30c2636c98b10f621d420389b3136e232c344898f18e231b44c34c71805a2e1a637c8210edd31b643a89b718cf2f8c630c48710a5317e4cd810f18c2317c1f0883118ce261c1f78983180e1d2c634cc69134d319e6338637132e19bc5ca89b298d32f244d14c6787c220ca630c99b18c231a46334c6b903a1802634c637132e00b4015866f13662114226847b0736261a633cc61005a00ac61c8bb3130e31965f5898a98c713f42a84c619336043c62fc87b10fe26cc4d58c5f0c6e30ea62fc9930baa00bc01486310abb14bc2ae4c5d8baa316e33e86c098b306642254c4f8f4201f25cac47b108923a63c68810800b1eec4274001800a043c0008119131623a44d78c4f090e2e544644c4f82f623241f9898712f225c45f184a50952129c4db80a510a619f43498c11133d1e9e3d287a6984f12a45f148e9800a000408c898b02f6043c62c8487182a261c20383d907ba23a4613883111920fbc6274c2790f6309a62cc0010232262c002810f11920f8462c89b710ea12a460a83dd130e0fbc4188c4f989e260a62ccc310001315e4188c070e9a1d2c4d389931356268c62ac53918a71ec4628c6c50e31313e12d827f0e96269c4c989a3189b14e4625c6c50e392e760178029180e2e744d34c1d9836265a5e1c6c50f621c6a465c49d1839223613f873080bf0dd42598444800300140e9810f000225bc5e183b3024a231444688b100be232c4bc897112ee25bc46483f507e6260c4c3871504fe09ec5f189a70952129c4db80a50b3e0244624c7bd10a1311e3558c458fc221825ffc55d1325232e24388cb172b0f841f983d906da261a465c0051191017e4d7805f03a600044b78bc3076604944618889119606144cd800511920f845ff8b951065310e19980a497ff21ec5ff4c418e8220ba5e1c99b000a00ac014898b17860edc0ae4c3f8d1a1b0461ec5a5109d30e62098832978730e4002802f005223241f083e907da260c4d788310e9a2f0a3d3c7a700f930e6002810f005600a461c89b710ea26bc1f6815c987323241f689af10f626cc61c8c3b8cde265a61ccbf316f12326015802902b921a64b588c88853214c2d68850829b25b4465400583a6043c0a6800510d204642144c2d86ea30b2214c98b03e610a461bc487095230d661889b698671de45c04c318d12214a613c9b30cc6267c611c57f0cb510a64c5802d005600a42148be3130e0e6c22684e309ca100c19d829a8853262c214817b1846309c4c74c2f909e0c8c24b4c2786ea0f6426884449847309c4d9442982f610a46118987176a0d641ae898f185b11ac2224c2b8f8e218a214c05f12ee00b4015800112de21c443e89b713561a24429884f06461edc04888af17c610a2614c61b0b56213a613c02d17c62e1c4c34c258f6e)) (q (ReplayFast.packedGroup 6 0x397e3518ac70cc621c45684c4f8eee1fca3d1c7a3189d39761a080911c5223d2491c96b1245396e37786f30d8e146272cc27f07ad395e1b1848d0859395614283de9ca72114728c6570ca60c3c0df8b6700f9393e29c86229c9b229c4b188d7114225ac4568853109e0c8c24a8091187e16ac0fc8e4b8232188a724c4950d3a214a681c6dd1a05391e2a785b31c8b17044084e4389a213141eb4e41875a0ea40e281089c7f129c09683d896eb2dd471ec0370e1138ee2cc85da9a171d346854d17848a1c1a621c047188534063c787c71a2e340271cc7d5096a218a718c033006e182a68bcd1710e6218443186ab0d5a38c271bc35d06b62a2271ac6370c1138c6255847f014a25d43d388409a2f21cc68b4b63814a2d8c7184e33897638c635688649c5f27d40524e2d83d618d2715c1bf0cb538a64b588ac9c4f00cc0e287a69c4b00cc01b860c9c47128c4354e218f9a37fa4aec96b12b9387e04881211166258c4634e1d86ba0e4a699c8711a65386e25983de9c3302dc05a878d1c2f21fc40b4e159b0e28e2697cd2f106133764be89c119b9382e3eb8e0a91d302dc05a87c511d1384e22088229c2311ec1d74e0f90ea2192706c8751065310643f8c409c1721d44304e0990fe30e26a8c6c51aa1381605b80b50eee38126c8c4871b21381e07e83aa9c0b1f144094e03821e18d2700c97d138200944488b609bff21dc4304dfd890e13926fdc76b089537e63d88d489bef21c44324df584a20b026f9c09300d637c606b819a9bdf208c448c97d138222426f6c09300d60dd41bc819a9bd71b143bc8b189bd30dd44114de784b632aa6f2c7771bc71ebc3b74de18f5e1fb26efc97d138233744114ddd86b22d0a6edc41b09bd376604989c11baf04ec65a8dd581a611126c4cd89072d2cb659688229ba708dc1cb4dd19b2218ba686c82f106610743a84cf3816a02cc2438cf31a1a139a68ac0b7016a3452679c0b5016633ca6e7c5810ed937360b88a009b9702dc05a87771b931f144084dc784f21cc26b9c36d104534c66b98d31141937163d788509b870dbc5ee4dc186ea2f726dfc87d145936f629c8dbb8baa156a6dcc36f104536de1b988229b6b025c0378023042e16043b94db38e8e205a6d8c683109d36be36882510e7e1c226d6c53918a12e3605a80b308262e326d5c73f0e0936a61df871e9b4f22c40484da58f8e219a6d1c5390c41368639d87049a670f846678d331411367e087816e9b3b1f5c4304d158f5e34526cdc7491409366604888b312c6235c0fc4d97891a214a660c3f5198228126cac8711935364e04989c1020603f409d4d91821e0f0a6c7c57f1662110432e4d8d85c6112a6c5c9c112fa2cb26c4c237140935c605980b1083218f46b84d8790ea02d405984a9080e139a6c2c0b50166137c42e84e89b071ddc3e388129b03025c04986b69aff1b146714d7d812627040b080cd027535ee3f2876c9af30dbc2224d77890e35d622684de9ae702cc05883e107ce0fb45048a010c7235c608181789adf1ec44274d6d893a28426b5c407106935a605980b10262359e2068176997702d40598871197535961ba84429ac71ddc4214d61890e218a6afc52f1a21355606d8d549abb1ebc4314d5b81fa0eba6acc86f1a2d355e0988c969aab14243054d53846e2e026a8c2370de1353e3b3844a9a9b18ec63d4d4b8e8220526a4c6d91451351e3bb86ec973f2e7c0484d4581d20e5a6a1c6c51a83099c38d4d3f883a281269ecc6109c934ee0988d39880a05da698c0b301620f841f98d309a6f1b643b64d358f1e210a699c0b501660f845c64d31940204c40bb4d2f883e1902696c06d12fa086412a4d2b84ce2812694c36d1a4f1b444114d2582ee280265ec0b501660f841f68cbc9a4708dc1cd4d218826282268fc7d710c5347608c861e9a3714e450a4d19897e20ca68bc0b7016a1f1c68ac78f1025344e22683929a231ebc38c4d0f816a02c42058cb09a1b101c5064d0b882e20c2684c1d90d81341e0fa86c0998302d405883e107da3302682c2850e71340e14287349a0321bc4214cff8d12213a67ec515178133ee200836d075133e62ea87f299ef14e438e4cf5816a02c413f82c099e7121c24684e519e311ac5084cef87f613a2676c5130dd933ae2f6888299d302cc05880931382040c1d6816f06e60db40a14ce78a121832672c777108d338e133871c99c318043388cdf8bce17a45954cdd86e20dcc0124ccb8c6e285428a8a1896830f841e2835b1995221e4b68886911322242888b40966f2cdc0484cdb85e21fca66cc1190c41335e08c83c499ab17543f64cd386b60f0a668c4170595333e05a80b307ce32f2666c0e50729305e0748c169997103c5044cc9937a25e40538111022a2c72663c67d0cad331645080689987128c2724cc1859209fc5064b198a2a1bb2442cb191145220e4428882997f14e430d4cbd941a32ee25484e6997303a41ca4cb781221efc45a894b12c924ae4b5892a8a5713fc2c9852a879b08541e683ac996b035409d4cb3880632c613f82c8977311fc5dc4caf8b32165c3824cad8fa20a0c3984cab88060f5a654c86110ca12b45b54c8b8a9a322a653c7d11029328e42087a90f56328a652c6d10e11328e03e8ca188fe211264fc3ef009a057264ecae10c6e2b4a64dc4a910c9326623d83aa992f) (ReplayFast.packedGroup 6 0x1e140344ebf907a116c76e4e8f86460c841e04e8b892a3a26347885285a70d542328bff06de11944ee8a191332198c5638e8f1646110c0fe82d30ca61a847444e5f910a2dfa59ec6d90e7122c672f8ab3167a106c5228b2d151a103c53b84d111613a0e072845b072922c62ea88b11d81239e2498b36916317541ad83e1142e276c3d787b90f621edc56586d91dda07d404888b112d2239c74187310e5e096c29783c502961582741cacb06b60f8414889db05661cfc39c8ac90a5e15840a5814f078a0e5c11882709cbf2acc59e841b148a2cb4546840f14ee0d6c1f08425142e276c56985d51cbe2b1408c83c3078a0c7c48ace830d161a1c48a4e838d82188c0fa85351229397e55985d5167a106c26b864510e22b445228b2d151a103c53b835b07c20a4450b89971d7e397c74187f10fda21ac17a87d715963b1c74c826d1d15399e19d8eac9ccb06dc1ca4b459a3a20741e24b3d968a2b4c26b8ab3167a2b143f388810baa1a242358eee967b2d145698ec515663bac568846b0baa3b044ee8a1913321ebc3d88acb0db21cbc77687310a9a152c0f98eab1cce029459e8e649d8b2acc5a28ad31dd62b4423585d51d8a3b0676087ec9d8b2acc2ea846b1d8a2b143448eef8d8207cc26f833b19ca1fca762c7b115961b643d78ab30baa277450c89991dda07cc26f833b06920ac43f987390eee15342a58c6f014a2cf47624e659cca1112776c9dd14322664360867d0d062b1c32986570afe0b4c59e8e68915301a44a588a89dd71f9c26b8b4510722202774c6931dcf17ac30d4ec5888a0b8c732c19300492d165968a8d156621c45688b39158a2d14730ca17132e276c3d787d7159614e438f87191cd62064365861b0d0e2d7a5a2cb2d151a135c5678ab30baa0a444ee8a1910d619f4360866303e62b1c5a283491cca39847624b39965a2a3426b8acf1566175414889dd142e265c50c8e8310d61ebc3f687f10ef21e043bf833b15921f5c59c8dd7159629dc74c835b07ce3b9c2268393047a23844a588a90cea01a2773c4df03fa077c772c6450c5d3b4640785991029135e20e8ed109ae20c2771ce7b09c13b4e0f184e689af3b4426b8ac515661d2c3a2874d15922b2c56685391da6314c5694ed39dae2b443bc88630f5e3352768c4d7158a21d45698cff10ea2b4c26b8ac5156621fc5668b2d151a10743d787b115961d1436c872f0e62096c13e8db914ee3b845228ed31da13b861ad81191db70f941e24ed3943226642348b3b086a208a768c6d910fe2b342ea89dd1432266476886d90a92140c052876d03fa1ddc26f8e7b86761fca26bc41d09ae39ec5598ed309ae107476b8ad11cee3b6c5644edf8a5e18b276dc5d51da93b5e235884489af3b4c20e8ab3165a2a3443f887b159a2b442ea8ed714ee3b6c31d8827148a0f9476f8acb13ba28644cc8055165a2a3453b835b09ae113426a82cb1d2308a41c944d793ba28644cc80551566175459684d706761fc226bc2c91d1e137c13e8821167a135c2a5872f0c6a078c7484edf956617544ee8a1913321c3c76d863b104e01543f887ed06761ddc3bc82c905962b24369821517ba093c59f828f167a0cd458a4edd88b219cc0344edb9daa2b2476cc74b10693b5e43d8ad110fe2b3420e8dd715923b563bc87ec9da7107450c89990f5e3b4c76a8acd0e9a0d5440784e1102a11a4233859900f93b563d7886315a61ec46038aca9da71ebc4ee899910ea21fc5698acd0f622b2c3a286d90e5e152c768cb3d1045380e70183c49d9f13dc38c4ecd8d8a2b22765c89b110f221c0084ec98cfa18d2745ce8b068225b447b4ec7878a1c7c087852f0c653a2e3c08e8a9d8b0b8419c4e5f8f5e397a599c34100d22ccc47b4c6f98de110a761c0690a32229448fc969123d3b066d88ac713ba28644cc87771d82300432982d30cad3b062218b3116793afe1f08b2d151a103c53b835b0522285c4cb887115a21de472f87af107a1fbc3f6845b08b2174c03488a312da23dc1a08ebd862e0c541e04e5f9cbe21aa75dc44d1d73036c1ca4eb792da247275acad108d6210a759c52f0c453ac606781bd02193abe10b82589d5b07cc26f4eab843e08742214ea98da61c1a753c52f0e5d3a9608c8a449d4719f4750c7d710d53a7e3d7886a9d3b0cb42254e9b84b60f1274cc26b0d9a1c6a74bc7770e193a563d987b5122b024448a84989d270b8c2214e918b860292747c4451cfe137a746c36f08853a2e45188dd16fe08f407283969d130b840524dd784a230da26bc1df09ae375a6eac37d1ba93a1e33e862c9d0b1a8c4354e838d463a063318ac69cff07740dd82009cfb07cc3604e6b9cd61c6273dcacd1cf31d344184e778e9620c273ac44d107939ce3bc883c9cdb151c3164b2d9cda2cb45624e718af6141a596c9dd08060dd4465813713322cb2737c5eb158d39b6201837507ae09fc565825b1196043c55985390e3a39ae40c86209cd3112c22181bf1675399e193832d09be11a459d4e6587c20f9c53b8e6388ca137a730ca5f04fa2b2c196833504b6398456987b11cc5398652f827d15960cb419a831304b6285c4cb89db1cc61ecc7308ac50a721c742b088191036188466c83c103ae013c0488e291131398619a83331cc221aa731c7ed0e361ddc361876e9cc31ebc4ee8a190d5a1aac052833310c6))) (q (q (ReplayFast.packedGroup 6 0x42447c88f0021222e445801096e31b845b84b7d806e2df274ac7b11d292d7e01e8b5e963b00fc58e4e478092391a654c0491951228636988a09b6b086c6da43cd86ee0f3272ac3771ca938fe2028e3e983f0dbc60f4cad8dba32b2667c3e1199d2fb61f38bec96e701245b94123807a048a1a1c0ad06852db636c8b6c868b02b41a241f9815607e2077c02b01dd03c601580f0868302b41a0423f805a08fa11dc02d047508f6016823c824b00f40924121807a0482138c03f04e109be01f826e84eb00fc13a4541808215022a2c0410a89150e02085428a3300bc28c451b805e146a5b7c6dd16dd01460148050809f00a402745d7815e175a029c02900a503b601580ec9d5f0bfc7574ec1882630da6ebc40f1bad2e3643d8b8c9c7702dc71d4d698c7635a2474c73b11d1318e0248c629a1f1d146874cb5808a32d22efc0b70bbd153e024854e8aa701242a9455180921542294c0370a51015e02180568bc302dc2f045db816e176a2eec0b70bb9041e0198106821700cc085410980660422086c03302190d5e05a835680ab010c02a4201816608025b5c04916d504ee022813a827b011409e4141808a050209fc045027d0a36023828c8513011c1444143808a050a292c0370a490a3e023828e8517011c1454527806e149a296c0370a59096601a825884af00d412b4255806a095273fc0b31cfd3ac60198eb08a5700dc2954ebf86ea396275ac6d30f2e1c1a74dc57d0ca539e62a687389cc3107473c4e5f83fe13a22dac5c30b6a20522dbc80f0b6e205a726c48710a138a612d83c0965f15f436c87d90ed90ab615684a315a6277450c849f09420294243899910a230c442987af158a1a0c563857d182610fc0cc8b2e98b70f945a84b7f84b614bc39a4b63849e0b2a596c41d1ced24763b1865a91cf093c38348af8376138a456c9650f7d22863cb876d0b261c1226bc1e908890b4e2f58ac4855b0b4c47382ad159a0d5426b8acf156622bc20d8a45081e29dc5968a8d07c22284456491581ba055a450c8a11599239e76b8ad091471e443c9807c855b2acc457841b081e29dc5968a8d07c20b4c14882ad1145221616d8442855b2acc45788ad05a61ebc3d88acb0db2221456888e7057e0ab439848e788d613940f985d51dd9221645688af081e29dc5968a8d142e265c4ed87b70f72245474588851d7d22be26b8acf115a0b4c5968a8d1566285c4cb89db143226644578acd06aa1384273844d08ca11ac234846703e629dc568807d06b60f9c48e8393107a160c17c8e8b0cea214461f88e6916338a404848af965a2a3426b8acf156622b41698a17132e276c2ea88af14ee0d6c1f388b10fda1fc419d8ebd09c2139c23581f315a21b04346891491632cb45468ab30baa22b41698a17132e276c3d787b90f621edc56586d911620cec3f987771d6a245674586751cbd22c627381f31dd922be45682d313ba28644cc846509c2138c19d8349069e1fc43f98b230f5e1ec43bb81dd03762b2c052807d0db215c43b648ad95662b4c456841b148a103c53b8b2d151a0f84169835b1aba277450c899900aa10941488a1713b6228c5668355115e2b1408c83c3078a0c7c12d8915116211341c98229058a1d0c5658b398a7239aa458c4e503e621940ad867d0aae188a457c8651c721aac5b148a386b6291450b89970baa1fb43f8877705ea3af41a088f712da228c75a8e8316fd22b616988b10eee22b4566835509ce07cc3e38867102619f42e386c0915b2acc26b8acf165a2a3416988ad08d62b444588777115e29dc1ad83e7089a0e4c114846714322664234807d16721de45628ac91cc21b4c3b685930e1522c655982d3116230ac56648b18baa33e43f6833b0f5e139c43381f318b522be1698ab308ca22b627084e306760d540f98acd0baa1fc436087af0cfa219a169cb2d151a135c5678ab311622b341aa887710fa2b4c56882d307c2106c2078a4514ee2286450867506b63a2c50b899713b622bc428884f09261a3445648af86b63a2c566891d115e16942d585611076053c1ca48af86b63a3c33a8a17132e276c456c091115e25b44518eea91433a2c50b899713b63afc450896b115a3934428884f09261a340484e4d932e285c75f88a112d622b41ad8e8b13b61ebc48e8e8f0d7e02443dd85ab159615843a186d902963a6c39842d3965a2a3426b8acf11622b3443e8ad110ee2b4c50b899713b60b4c56286890cea39347608a7706b60f9c7774ec191622b3443b8ad3165a2a3443e8ad115660b4c5628c310926285c4ed86890cea393467f8e8b132e11945ff8dd703e62b2461f86c11d8202442e7883d116a01a44a582f712ca2e043df42d3965a2a3426b8acf11622b3443b8ad310fa2b447458a17132e276c7638851109e124c3468091115e25b445182d314ee0d6c1f386751ddf3afc775c673107601a476ec2f907253b1e5968a8d09ae2b3c4588acd10ee2b4c43e8ad115663a2c1aa8a17132e276c1698a7706b60f9c7478675123a07cc26f844d107a0e541c986730d7e0be403488a1114e25ac4b188ad11ae02440fc85ab029e158248ec67506b60f9c74787af1d160a4450b899713b630fc04888af115a25b44b588a3123a226475f87771d822b243a488110b8e1b04426867310763b141e183950292013a762c5610ac613b428d4ec18f06) (ReplayFast.packedGroup 6 0x26cc56f8a6d161617ac11b8fcc9a27344c7e5c99d1f95344e7e08d131fab3f547e74fd78922123c59b4fd586ba3f4e2f5881e9fa320841ec4d139ede3e946898fcf934228847ca4d139a263eea7e6c61b0c3e3ebc4294d1390a6121c11b881906ba17dc7e68f95016602d451884e507e2344a7e6c853004e3f327c8c845108226c45188f909f9b186c7d7861e9dc73b8c4ce8adf1f9728747ca4ee39dc63e6a7e4c0ef111e22fa7dcc74110613b8e77184871f7231c47d24fc78c7a10344194ee39dc63f167e08a849f87043c1ec4fc1941226247ca4fbf83022caa771cee31f7b29b47ddc9851f6f28147ca4ee39dc63edc7dccc3116153ede6188fa49f6b18f463e4fb3940226047ca4ee386ba17ac771881e9f6322f44524faf83ae3e9c020848f109e16ac45388b1117e3ea61ae86650cc2331422783991c3a02ec1f780ee9dc708dc1ae86c50d8e1b247d489f7146626cc5858afd091a2a6c2038833106218f43a08ac114a62c0c2ea83ef1c3a0e5c226844f01ba3b8c44184511f57163c6624fa99f4a08dc7d48cf3080e20cc31e8f95108a26042268faa9f5b17542b04fab87de38727d4c48d131a28347ca4b9f8082123c42785ab173e150a7d3c0af01561b027d2c9b914723e527d1ca21003a006400d894c9f4338747cfc44d10893e761ae881e9f333e6432f8f9b934228847ca8aea9ef73dec0c14f9995a23e5e4cc8a191f2b21047c9c8451f2311fc5934f8f891e387a7c6c8c51b4d3e2e1bb828a9f132d9c283859b10810a6e0e6817f030207e414d81209f0f07e444a88d69f0b1ddc4204f8386ba207c1cb8e1d0d8e1b2407580e3089e220c3368cc49f031b1440f4f7f94f619fc53c4f7d8cbe2a927bdc14d162d3de652f865f14c53dde61f866d166d3dd67ba83eb07e229c27baca5707ce29627b9c65f15213dbe7b78f718d061a2456a4f6f95c219fc5764f6d86c60f027b5c2d50ee13da63318ae89ecf1aac356801c9ecb0b8c7344f638ba6173459b4f61820a3d7e23c83aa9ebb3d7452c83f5147d3d761f683eb14753d6e1fa804d05493d663318aec9eaf025c04986b49eab078c1004f538f4601f4291870a9ea30cc419a82269e9f0a0c39c4f4d95322ab46cb8b089e970b8c451876e9e93228c3b64f478c8618227a2c0a30b763d0e3ba830305c93d062df85bb0a0d3cfe02480450c6105060f681409e7b07a40cd4f3b8a42181279cc09f0d6938f601a8e3c9e6f175479ac04d0ac13cce57b8a6f15fe35fc54e4f318d5e170c35a809f03da1f9439386309e5f170c3f28f2d813e1ada795c03500660eb2794c6e10d670dc441146af8d6602843574f278d6a1544792c1ed0c613c8e04e80990d6d3c863fc88030ed93c7e36f88229e3b07b409e4f1b8db61cba78cc3ab07620dc412b40578162015a700c8230c0a38941bc85211c0201f278bc6d30a4215fc306876d0606196c3cb8b0c9e2b004c00a837e9e271de4788c66315c53c3e00f832d05ca01b400c4f0d949204645484f0b8cc62b52784c023044616043ba4f078dbe1b840124f039e0627624eec6d30eda16ec4ee4f05826e0f62781c83d08a63c063318a7a9dff0d5c1848efd85fa1dba77dc66312993be627f851d1d8d27e600f837313f13bde3ab87309deb0dfc022804707b93bce32d8ec700f2066a778c03500660ec2777c049008e1ce2776c81f0e3a3bae30b83c49d8f1db418187ac9d5f2a644df821d07ad277636989dd1b9f1dbc616c70b13c3085c4f049fd846e2e1a4fcc0fd13eb0eb41d5830b04ad27c62bf857713db149c30249e98da614844f2c57f0a0d0c0e3b683030ee9278617f825493bb2c5436985231b9d27663318aa493ab08d45c04025935a00924e6c99d139927264cc89c8938b26344e249c1936a27024dfc9b1137d25c64dc897092db26544b6496b931225aa4b4c98112d1258e4d4896292ab26944aa4951930a25424a7c991129d25364d0894c93a3127461640a592fa02924a5c97d129525064bd8940808700c4021403992e600e248cc027123125d601a8eae80af00c402b405580620152028c0a900a1013e054804e80a702a4029405180760142027c03b009d014e01d8052814b25d4052401d803a029200dc01b0149006600c80a4804b27c401249cd93c200924e4c9dd004927164e88024938327e401249bf93ea00924b8c9fd004925b64ec802492d727340124969938a00924b1c9ed004925564f4802492a32724012494f93aa00924a6c9e50049252e4e08024928326fc012409b8136009204cc099004901260248024808f011c01240438086009201cc039004924664b88024813b02740124045808a0092034c91900d1004648c801091ff246447f409192960242449c94b112523664a588d8913f252c44f48a792c6229a44ac9631129223e4b1888e91f7258c47d493d92d224f2455c9691155222e4b4888a91bf25a446f48c592d2231245ec969117922764b4889c8d9f25b436748b592da22d249fc96d12a924b64b6892c91df25b447748dd92da237245dc96d117522ce4b588b2922325ac48848ed92d623b2471c96b11c523064b588c08d9f2534367493d929e1b3a49dc9510d9d17d64a085f4916b24f42fa48b3927617d2455c93f0be9024645a8090914f22cc0484069915601a2452c8a500d1225645380688023225400848939126)) (q (ReplayFast.packedGroup 6 0x2b042978149209d40de3d78adf15a21b4c411837706f240dc4e08afd0afe1ec43b6878d160522d645a881e852b1ebc5368b0707e226cc51989f70452412454d83c11d1e096c1338295162e2bf459a86d10e722b04297904f8b9e1582826c04d0545412e56f8b2115362b448098a53146627dc428848f162e29b458383f113660d74323904b072e0374369882306ee0de44e084eb0afe3f7c44388b50a96207c3668afca0972c8454d822920931b4c411837706f22704290857f1fbe1c24385854b208f1e343aa50218d122b7c346868f0cfa29b458383f1204e26cc51989f706ba2bd411b903108a240843d7884d1dc62bf436c8823206e2a6c1e08e8f04b6024477b89650fce1efa81bcac120260ddc1bc8a53138201342a58c850541408656f89b3146627dc4288b21091e2a6c58b88b1166a23d48098fcf0686294c7ad8ac09cf72b445368b07204239ec57a50058e121c1410a90049cf72b4453683f110a6123c248884f204e191c51989f706ba411473d8393072a08ac0db86d3208e2c5c00287b715fa40dc5815047829a23bc1678431017a061273dc853091e124422684511cf541163d78229072e036c36989e10ede410e381860c9cf7214c243884f1cf600143db8afd1606410636890378f1a40da73dc9b3146627dc3238b1711622cd446886d3207a1c2c3bb878d128e2c0c0f985d31cf6139281fc6d30f321c2a81ec509128e2b040fc85cf207701342b150398da240de39d8706a0432c1c1f88d971536213c3d78853090e409c4d9835d084a08dc8188397089a114406d902115fa1b64411837706f227042bf876d06061dd43bb82e50de60c94143850909c21ce430584050a96190a7cbc79515ed394e7298f969f9f1dec2e987ec9dc708dc3628d530f7a3f3a729ce531dc640d61f88f90a0671e545124ee39ca62114226884120621e547128ee2a06308dc70e4ff98eee3fbe28486f29f6f08dc3794e539c4a3eda715cd131c562b445368b0b1ca619f43448adf0c6e2de408788331ff20d742038fe51535394e7298fef15e940be58187b115f9394e5688a6d1ca63fe61f183ef15363f1c5294e5394da2b447fc8adf19062a6c7da8a53080e2b040268c31090e08dc729844d1c39394e270833b0549251e4d98a330d82161c03489470cf538ae2128e2b14722d9c5694e2b9c563e5a728c8451ca22102715c35d084a21145b3902f1c552d9e420879516cd38ae50e8cf318612d9e4228841061e38947298e2b038a01f45b3865b019e3cf2715c30f1c4a18342cd852700fa13fc715502f889a18dc71a8833205b036c1f08394a0571b2c3668b1a9f331e543854d139a263e62814c6710cda2cd2813c3f11fff0d747ff5025872e17f640c85fd0de1406e3308b34a02b1ec45904fcd845608cc66f4fbd8c6218bc2a585470d6a027c1454fa98bce17a44414c7d8c7631f27cdc747149d344e6898fc49e4f1ddc67c4d638be6222a689d0151e4e344c7de901b1f9a3e6c11b83f106ba214c6cb84870922123c6b18aeb1f523eca811c2370d8a354c0028fcf8de22c5c2c68b349f5328cc4fb83f106ba0e4c2268bb70bee18e45298ac1009a3d6c19d84e503e630fc3608b1711623ea27d9c39701b618226b1c23707e20e4c22683970c22358c31c8fa71f9e3ecc0268f5b01ba0a8419d803f09ca07cc61f815b1b4e23140924d63872e036c30585091ac61bca810c2370d8a354c3d886f10b1a3e9c80fc78900d2256a80dcfcd20363e6e3418f9aa037406c5838ff98c6e3fe4419501b9f2208dc1ae8637203620ca80ec4ed0a89406e1f09019872e036c71a5017944e27ac59b50159f4a2c2a6aac6f11aaa0e5a809c639201b04c43174f279e4e40343418fe915d540462f8881ea01f09941308b1a9e4f3c9c806cfe916153f0631c86049e4f3f046898fe9150a27dc5198a6d160e0fc48068afd1b2e2a6c42980050922123c4588b17136628cc57586e30bee2b048078a530c7204c4318862f1e7616fc793500f92360fc40268ffb1f53173c7d4500d95d617dc80686d1146a365c4278a9b0f5e1cbc3988ac10a5e15342a5825b050e0a1465789c106f2006471f8a53009a158415185d506762054581500d936628cc4fb86e30e762c0c56085d50cca1b046d888530f721edc24888b111a2246c0fc804d1ff5402e0f984e4a01308a438350078e121c14802c30d04a932be65785daa0071014800c13107b13ffe227823307253ea645d86650d7e2cd40ad82331f513ff615282a3040a09d27fdc6611d893f06689863710663f045758b0b0d063fe66cb840715353f0631b882f0c0a1bf44204d139a263f047f48ff795a23fd632f8aea9fe7365c2b58a709fe3197c5664fc19a263dbc7e08fe916163fbe7f6856b1b2e2a6a7f6c7470e7a3fae5818d6f15f93fa63ca88409fcf107c41b4fe5891a0f0a7f1c5c10a9d3f8668e8a969fab1e7c4204fcf932a28547ca4fcb8da21cf43974fc18bee344c3718f6f1f822bac5428b0715be29b458585eb06ba1c4440f4fc19f823e947e58fbb1ede3f3c7ea4fdf8a42141a7e7c6e31f223f3c2fb871187e22edc429848f0922213c40c861b0c3e3e9c02084f90e2216ac7d78da7045624f27eec6d10e093f6e2d985da9a27344c7e6cfcd15e93f6619e87f09f9b2694771ca251f29344e7cc85f71ede3b8c6898aeb150a) (q (ReplayFast.packedGroup 6 0x1a3c84a4f9ba0fe0a54248848d091e3e6c52f8a59218e29ac203856b106618dc53089c71406432458b86752199433e10382eb059d43364c18a0308a620f433990cd1669432634490c9109d43363c0878514d21d1c53250c98f6e1eec534874114cd431e323891507c20fcc246848f0922121c52f90b994b228ec8568453107a19cc85c884ea17718e485d50b98eee19d452c8a3b215a271c4c28983140a280c3d790b914c2421c59a82e70f021e145348a650da61db43b7857713c201f438381ff02021cec533805714ba367e6cf8e4ea18716ac090c6230c36031409050ad8cfa1a248098a60922b271c4c18a03091e12441ae8453215a19d441e8e1d072a19cc17c80dd122a2cd444a8cc51152213c58b88cf11da25643db81850f0e10c411882cea15b271c4c18a0308a619d441e8e1d0ce60be48594f9ba0fe0a5484f90c3218e12341f783e11f363ed451f4f9ba15a2ecc418863d216a1a244bf89ff091e12442298675107a19cc86487850f023e6c52550c7a13e0fbc5228c7d218e2b12865c0bb0bde187a859cb3521662c5a863c689091a2a3450b8997215a123c24884530cea20f433990c721932cd484350c78f0a1e045648acd218b1d1c2b550c3852a41fc84f83f1159e0fbc1f0908aa18308cc1cc50bf91a62c5c0fc90bd8b921b0285dc13107b2325c1ee837706f2181427e8046a173404c09886a50d420f641ee882106ee1dbc1968e7aa117123454c8a51216e28bc4f98a31135e123c24884870c8e0d7422984250cea421c41e884f211619cc3bb87af166a0bbc3c2843115e605ec0c286d31e2e195c32d80b90ede16ec4df821d05be0f74096801aa16f19f4344901315b942d631b863d148d42ce3468273216319cc7c386c0a15f00ac014800102b141de2c885da922b123c246849106ba1a3434486bb114e2c5c46488cf118e2cd41778431030a41dc48a50ad93b63ed44e150ab98fa2b12854ca8d148a420c56250a786ba2ed484250a5826205d284fd09f21470d742298a17015202bc1ca80db0c1a1424850c5631425427e1ae8bb50c8e42163398675091e12441ae84531c3a3ffc84a822b115242142185097891e124484b509d808200f4311509b9c3a3ffc1158b2aa13317bc060861ea12f3ffc59a8b170d1a421a84ac35d1ffe0e5444a80bd2127233c0c250919ffe2cd2847c6391d721822846c00b001e17d2843c8d3210e2c5a845c8cf10d2229c46890898d1a421e13981f90d81421647982cea10718ec806508186ba344c1ca80e3030941fe337829498531a6c614507d8b56186a7e2c78316550a5614a8fc4a0f72a043d88a7ea06b1b145c148899eee207c378836911113dde36486c7110d24ee3448e2a87171b4c81a4295852a24ec5368b0b07163ddc52950798bce17a4443507781820492839c7470e7a40ce5818bc515f93dde07483ef136628cc4fb835d084a3e0c6898fff072a0e5c57a844d20be40cc2438491091e1ebc4268fa11eee00143db81f315fa2c0c27286d106a60d343c6873b0ede1cc47f6c21d05c90e2e536907307c60fc4583838b15360d7463e856b15be1a242f18ac11fda2bd411b839901d6038c83b4f8f89223e3a83bc515136628cc4fb881f0de61b2436286c70cda2bf44458741114a1df4581438b94da41cc1f88b0707c62a6c1c58c7d0ad62b7c34485e315823fb46518af4a0e741cc53650758786214c5f2c10f17c941ce4d98a331ffe27dc0a2906d20d6123c2488d1319e541b67ff8d1320da417a49dc29512763e9281ac7950e0d3eee2f18ae099430ddc1bc897092773eec49d8ca1206941c683782850c6a1a8473d506f850a153473d50698d72156a82ec8971b4e24a4462812101c6150c651c5150c0124ee1ae8fbb12762ed46898fff072e03a4834905d194641ac836c491091e33ce67981f91eed41ae1ae8fff176a2144429868f0d1a418c7d0506986ba2ed48338f83007600fc1505067815202b4152506588560b343b7506386320c8414e5061863a2cda49dc35d005a08dc11582331a264174651903320be2134248848f1eee33cc0fc80e91f4200143368fcd115213ce40f860109e624ea651c973137a328c4f3505f90a61a3434788511a2608cc1158237005a0d7433690291f9a22a458b881f0f7a0c7449d84f308560e3c300505d92f6029c6518a22a0b313cc40f5033909e2144347868d091e3e868148b169f070d7411b90251f053e4e1ae839501c627cc5178f8d87863a3c7c6812299e740a44694ca19f763e841f183ef194233cc3448d6920962c9c4204cf399e63eec819884120b23e4a6b4ca0d140235a450e505b8baa2ae282cc77719421bcc28a8995164d3e867dd90331f4133ce6798852a0af1b643b750558a2a1bca819c23710823e4e82490331f25414e20f8407147d414664f896ca09f1b4c385504b933a31f44c050498f2a269281bc7ef0fda0cf47b14e538dc20b643b74e2b8bc6187a689c35d08a203ac1ca42959a2638ac7298295161515763d78f5b009a0c641508b1704b62cd439c85130b9e1572810c1e309c939ee00e8019008d0a5673d81a995a229b458390210d121a34347867d07e2409c1ae904b109a0a542288395035210b214ac7af15be29b458383f1136628cc4fb8ad1052a0e5c81b8a9b07860f0474780bb04b6099c58b8afd11762cd4368873901de) (ReplayFast.packedGroup 6 0x1a34347867d06ba2e5c1f7911115a2265c50b89db159e409c32b817b199a21f4566911710a210cc5e287af0f720b345658b170db223bc59a876f059e162c3ca822b04221bc45645117909a43ec3f6858f166944461f786bb01d24444054815ca2230fbc346868f20be2c1c4d789f32222214443e8b0122271ee47c9cf93162d444682f89f3135e0fbc346906ba1f63e4e7ff9028972f1a24346868f0cfa0d742128f931432266450b89db159e291456283f1204e194c32b817b1d6241ac546848d16423db4747843304be2e5a835c131222218d27c9c6b90d1219f41ae906b1f2602a45178a0b14360fc424683c3021e445a886c52f0ac13e4e344868d0d1e443458389af13e62a6424683e316423e4c227902910fa2c5c3dc8b00a21b1a341ae83f1204e2edc814910d091a273c87d506b8d721a2433e911320d602a44ff8a1b0262445e31a91158a5e15845095113884a26c45188a5115ba04c432986570c6a3ac4888c5030b72015c2a88131080a05bc2678bd8a21f28c44d88425090e10145ec506b8d121a3433e83f1204e2edc814910f1fe60104835510f890e43ec4b989c313be1014098865307b218d41bb83790a06012282fc68d0d1e441c247905ea21b3fcc01e803f0792273a7f9c3f1176e3fca884c22b072d33361ae84511999417e07483ef0d1a1a3c1ae9107010e417c1cb510781d20fbc8138bb71f4200f401d8158a20317543dc88b11132013c2b0506d8d12298433e81310c6a14bc4c28a05084a121c426840517b20f7461a8a6697b304c41ec83dd1caa0de41438ef520e2152c5ec506b87e22edc7f9803b13ee275c43e8fad13dd3fce1f8906d20d53c061f88d129d73294c43e8a4e852b0a5475c8ff31e0143f622a883d05de10aa7ecc7b91fb143ee248848f162d3fce75c8295150e19bc53b90fd140e272c4c386730cea441c6cb8853109e3fcc53884870922123c7e3840721f620cc53e86372212440441e510b84e616ac2b05101940e272c4c387850ef24402884c44d08aa138c59a8e7f162e195c2cf81e30d6d441e33e86890d7629e431b8b791c6a20cc08780db07c205840ab8a3ca20b1e144ea4fe586c63f92880cb3515022c5c3a0800514fd43fe25290f6a1fb3ae45418295084a2a1c3378a77140e272c4c38a5721fa43fc6cb88530cea29c4248848f0ce64404543884f0f5e214c24388390b3e30fc00285ab0f6e07cc53f8a810db24414226883d0eee1dbc1808485038a06fc32b91070d6e027c0f68e5505c9441e36c86a521ee0a1c39c86250c11441636c8a09131213941a6835321ee441453c8623021e3954172876f16da228c2bf818b013203ec0e351058d4a04e432986571caa15fc0ca8098a1ff295c3238a071396261c347868d0ce619d4881885121fe2c5c0a68b3508aa20f4177842b085e0dac0c250ff87ea43fa881ca071396261c2479101962e2cd422a883d05ea0be47ad8a74a1ff0c6419082a3009a29d287eca3d150619bc53b8a07139628244c389890ce619d46e88d9710a6213c53884870922123c3d78405217629e48438b3505ce115441e87770f0a1e0453e8a810da61dbc4f087071ea61cec0ff810100ae29d46cfcd9f14fd374633e868914f218e48098a711eea0d8c2468dd0a1f715ac3a3873d20f543de5048019003a006c4b54eb9852a3ae487b8f58a1f317043f250f79d720a5487a90f307de0f8c75c829520fe43dc3318a911f8e292287bd0f307e20a5475c8f689f7b04c41ee83d906ee0de47de8ef4a1e73ae414a90f321eb198c53150f39d720a548788663218f267c50f90c6a1e3198c842ca1f133e4212870c66f158d435e56587b1159941fe3378e809d7341fc75c8a6f15a6435c1f183f107de2a745848fc714a9435e75c8a6f0c8e0a5487090d6a1df074c0608184a1af114c33a8a37136e19cc7ff88a911e63874115835d085a10ac86b9094a1db114c1ae83951ffe19d451b89b70ce6229445e842d1586425405e81d3039603bc026815aa1c33ae414a8a6f0c8e114c33a867321c143ae18b82a2a1d3172429a8560a1cf075c0e7815aa1cb076c3438b16a1c328dc4db835d1c3a3ffc11588a911e63e6c21881d5212942ae33a867308a62b4c1ae8a3713f626dc70e8fff072a08ac45288a901b622f4479860d0a122b0c85580ef213601342af84f909ee207a855c0bd08623e6e18d82ce9d7341fc14a8f9b1d72297c85590e110a5438e00d8950a1c30f843448a6121a62fec53550d39eea0fcc8568a3aa157214c346868f0cea271c4c18a0320c3114c41e867306ba3874215885105f2418275cd0ab1d720f841f183f107de434c42950df803626fa869c689216e42d441950b7953242dc5284eb9a156191c8518853176b0d74229868921a62ed486a8a1b1d7238d286ac67506ba433401e83c3139d434e35d86890cfa434c86a80a91436404c5bc90dd93fe436e087815aa1ab1a3c2298fff0ce619d41ae90cd112a001c46781850859428e86a86472146431c4d790d997da262a86ac6472146435442950d781160b3a86ac67d0d121aec86390d39192266c809897ea157432486883ef215543464ed8a17132e19d442990cd8d1a1a3c3398fff166a2c5c428835d08a60c7421550ab986242aa7d8cfb101dd42ae8558a44a193285c4cb8647159e0fc4863c35d08a619d421688530ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x2edc81387ab9f4e1eaa88cc9c3139e404c84349a187e2214c247884f052a409c5db8ccd1f4e26845109107009a442c33091189f1f0a041eb4a2190fa2b9a4d0c3f1199a2edc813884f10a61edc8908fa721f62cd4330858b0b06163c4d08a211f6e2ee445acf9315c522b61f8885306ba109471286530cae22d40a29027176e333445691250c1a13fc2c98f8f224214247d3848f09223d8c81d8527224f28545dc8f929f1f44746cb8853221e05147d383f1199a2edc813884f1f1e190a892c1bd019e041a840c87d15b53e3e883804d2102442c7eb48b59f4e0fc445a90871f1e2edc81387aaa10f42744ef47ab909e1edc429848f09221eaa7c7c3f110a6123c248884f172e42748138bb7220e3de484b90871f1e173c46888b10b1616ac2ad4f8f966a07e42e786c0916b0fc4429848f0922213c1ae84250c222e5c3db8bb7204e22b431c8fa713861eae4538f7911ae3e3a0d4c0890cfa1a0c0d48b0715d226c451886530cae15dc2bf8bb9108e3e4c5938527063b06f430641a98d0602242fb831d03522baa18ec7ab07e633345db868d0d1e1a0c33e835d052a22d450189c714c6195c0bd8a5d224a2144219842d05da0c742268b170122211c59a88fd0eee21f42e783410fe629a2892c9c714061a34347848f109a024447e887d14d2448e2ea91178fda1fc417a8340916b1eac1f98ccd176e1a24346868f0d06022414a9027222e214445a89e3143e21f457387b10f723d8c6d38927156e446e026901d8ac240742b148b587e633345db867d06ba195c0bd8433085a113442388b5015602a40ae838f20cd22d618e867d0ca6195c71286890d1a1a3c45a89df143a2c5c47782cf0afe2c9c101818f139922d618e86890d1a1a3c34185f72236448458b88ef059e002c00782111169446e883911b223b21f44f7511b809a0fcc344868d0d1e19f458b8da701221e3c59a892711fa173c84083430ac2158c54b82a309da099c2a25117a04e0fcc6668bb70d121a3434786830bee0a54246911d2236278c87d887d166a2b9c2e99116a2370fcc6668bb7223544761f980ab00ba02a40ae815b0cf603744a188c10249446e712884d0d121a3488d89df143a43ec43e8b3515b6160c2e98bb919ca1fb288dc84d091e1234346868f2236448487d8f63206e447459a858d20762a2a890c0410076447e7d689d6a23b19f432b8e25109a1a3434790fb206e2cd43bb85832102211c50a8bb8a23719f432b848f091a1a34883804d221e420488ccb3511ee43ec1a1803f0545443e43e8a96a20f21f455e5081828a01342e785610ac614bc28486350c1a04dc0de8106a0bf1234679c2671ed922b671286090cae036c0de80cf03360e54049905e8f571a24346868f0cfa02241ae82950f5627dc5198a6d1102294c56f83f10fce404c54d848d16423a3c1e0809104ce22b23d5c6890d1a1a3c341867d06ba0a543d58f6f13c6287c5318a49202618e41f88a910c12123459080db1f1a0f0c1e083971d1e002c00680c504ce08dc367cb170d9e207a3d5c6890cfa0d7421286570ca605ec84083f119e627fc50d90130c72282c30286091cae164c06d8b0d089a0e5c42382370f56288a840c67d0cae05ec7128689140a298451d90130c7229643048e570202417e2268b27108d33ce344867d06ba0fc467983f11ef22edc813867d0cae05ec35c86890d1a1a3c2fb835d20be2144219831d162e22ec47782cf001608ac0778396a0bf19f488b8b97891a21f45cb4f7986ba443a679c03d007e270c4ef83c52026273a5cbceb909e72a5c8098ada81130a542798b971ef2214c4278cf307de02245688997142e276c5678ac710fa409c56687b7199a3fce80d90fa8113197c57486710cda0222679c853109e33cc5688997142e276c5678ac710fa2b343db90fb204e199480d4cf390a6197c338866d133e278c50f8ae907e2425a5cbc6830d1a267c4f18a1f14c62b1c574905f204e3fcc81490fa89e70d7414a8647172e214c4278491091e13cc5368a031306271c5358a5f0ce221f453487b7162e0534814908107e633ca840c84f0f62299c6cb8a591406214c2478491138e1edc45388d7130a28142438425147607e42028bd914c2178c836c84f0f62214c248906d103d33ce227835d1c3a4204175843089e7214c2478491109e33cc1f784f315a228644cc8997142e276c567902710fa2b343db8ccd162e2cd42c1858f0b162ee47c98fb715913e4e3ca884689e70fbc429848f0922213c338866d01122c1c4d789f3145e21f458087b71f25022607483ef10a6123c248835d204e2edc1cb8fa7046e08ac88388a9011200147e684f299e7214c2478491109e0d746798ad1132e285c4ed8acf07e221f456687b7114e235c8138f8f221f11447324f8f83f23d8c3604cf3909e214c24784911b2e0d743388cf3160e26bc4f98a2f1532294443e8b010f6e1ec458b8afb2052443c227823315ba178c1cc80e31f1e187a836c61b0d8213e42ea8b9e99e7214c2478491090e213c6cb842507e2409c5db8fa719e625cc4de89f7139e42744e189df10fa10144f78bd90f6227aa5cbc35d0cfa1a3c3468b971406260c4e38a6b14be195c0bd906d14760fcc0748395089e40a487d9118a0db271c4c18a030d1a1a3c836911990a24446219842d05da0c747d0506d891a41b452c4b978d72) (ReplayFast.packedGroup 6 0x124424787b7114e235c56089b52079359e098863b1acd418683c881ea08b13e42a1503d8baa1b042c281f8a04740ec2b08d558a1615125dbc5d50fe20cfc81449b587de213c3db906a8f5702246aa9023052a2bac81e8a53083e21fc5818683136626d451989f70bee10946cb88531536121c5db87ab15bd40f643f8b030d0626cc51989f710a6213c3db90fb0cc240c61f78ccd21213bce0fa8b369aab022414a8ef3204626cc51989f706ba214c6188851085219f43478adf0c6e40c4529901315360f8c7ff887f083e2c0c41a87b920e62c5c57a88ef046e35541cb86c91eee0b3c05e8432a06330c456f863710a619f4316903110fe2c0a818c52f1e6e2b02811c08910f60a52779c0891de60a5280dc67d0d12406a7fdc35d089e4302779c48d084a3fec779867d0d1221ec54d8a532037420c56f4ffb891a1094779867d0d12051443d8adf1f7b38d489286569de7213c3d7887f10f62c0c54d87b115fa1b64411837906ee270475ccf170afe3bcc510ca210ca5245643d8a9a8113022448a8fbd122a022475c8f689fe71e343824eb9922a02245358eb907c60fbc1f090b72116214a75cceb91f7b19bc5674eb994d63ae47b44b9f910e43ea48ac089122a0fc45cf8f478cde297a5cfc91507e2022487a83f121a60fcc1f383e110a6123c2488487217124560448b9f21ea271c4c18a030c8e245442984290d1e19d48304b9f811219bc5cf8f470cc643245634f47a0fe19bc84f4b9f81122e7c3418eb9210a431a75cc5f7213e428a5cfc5f710a6427c8784b618e16251e4f087728e2b175402b863f0e2a1b02460c37910451c462ea903a8b0b17540d986c08abb0ddc5b043cb87e240c47db844d19c906a62c2864e811302242fb8295084a06a4429884f090e1ebc2ae8a6b160e26bc4d88a3113e628bc7a6887d16021ec457d83cb14a210143888ae9176e2b743d5c66510a6213c3db90fb11760d747f9844f04660e6486580ee8e231b645ec8eb910460de41bb8b9f1ddd0f2e2128f4d109e0a54429887d16021ec457d89b114d61ebc24383cb1d722ba41f78ccd1ffe214c4f98a2f109e2c043db90fb135e406a1e5c6d910fa1c44357882306f20ddc1e58eee8e231b64411837906ee1eac777455d8352365c04485f70e2227dc51989b314da2a6c2ae8a53080a251c8098adf212e23024a3ca531b2e2a6c53689b510a6121c2128fbd14a6365c54d89b510a6121c2fb8647118242ec56f48c187e228cc4fb8853091e12444278d97204e3de44a381f911a2230486188b09d731b64411837906ee3bbc456c57f0ca515763888a6d03520a5444088ad15d60fc46669027136628cc4fb88530aba2bf40028ff28abb0fc46669027136628cc4fb884f0f5e214c24886d91d722bd411b8ac1009a442c2ae4eb98db21e3439d87050e5e2b04284852f13bb01342af48ad8e2229b41f88ccd204e06a46cb8a9b052a22044d98a3313ee213c429848f092202242fb835d0c8e22b44ee89b50f5e1b64411837906ee3bbc2bf854b1e423c6a456c6470e2229b41f88ccd204e05140d48d9715360a5444089b3146627dc429848f0922213c04485f706ba22b44eecafd000a408c87d88a715ea2cd446b878d0da640f4822870a915b1b64411837906ee27042bf8f47224a196a388c1a9109e1ebc429848f0922121c6cb808906ba0a5421287111406271c52c887d14d21edc3d888a714ce235c36c88ad1476101475c901313ba298453185eb10a61244836866503f13ae64c28eb91f7b2edc3574eb98db226145028bd910460de41bb8951173f3d142bf86b7144307a432d48ad852a214c43e8a69109e1ec453386d91b2e29643d784870bee0d7421288ad13ba298c42787b114ce1b646cb8a59138e260c50187af10460de41bb895109d62884530854b0c6a0f4439c4a2190a6213c3db90fb1d6e1ec424885eb20da207c30d861f173e044c0a586bf1eee3fea4eec6530cae208c2bf80d706ee2542456c6d910fa22b4357882306f20ddc4a883cb9e8a152c35a872f0e72027c0f183cb1dfe137c3ab883f13b922b636c882306f20ddc4a887ab8afe3c5c3ba830305ca0a1c77b4711811206a414a8711115a1eac5104bb78c723ef23d5c3f1204e2edc42984871b2e38943d589c3139e421c20290ba94430a5404481a90e2222b442984871b2e109475c910f14421abc31c8e31080a3ef284bc3f110a63de43309096a2330ddc883c6e110452886429911d07e2123c2488d97176e3de47d390971442229c46b81f92103161c3604a21a21e213c2cf85ab187e07e446888c102424204352912a915b0fc44299027176e33347d388ad223a44645108ff3109e441c896c04d221544666cb8853221e3e9c1f88ccd176e409c42791190d4a1a8489590fb166a441c2e7858b207544ae3d7800510fa28b457c86d910460de41bb80250a960074894c2870e7144661f88853109e0d7484091190b5630fc3118147072a0e5c2268237108e1e3c893cf9315e144667d383f1199a2edc813814521f62cd488386430b9e3ebe3028b978a1240ea4d0c44d1f2522b61f88bb7204e213c42987b7224238947d38ccd091e124487d8f63166a160c2c5858f20763edc8938ab88e230fc40d48853011217dc1ae8295115a268488c8b97144217ac40f8711176e186c30f82371f5d44666cb83f12232)) (q (ReplayFast.packedGroup 6 0x19cc33787af14ee43c451e90b3080a0b9c22a90bb107a29e43bb878514fa1b4c3b789e10e0e3d4c39d810103fe367a878c6750ce6213c248912d2205434615182a105e20d0a7c1c9670f7d3b7e0a582a28e230f2c14a8a8510f60f2c5428a87052a1c448688a8314ee295c50389cb130e109443e8a811f0619f4341868f0d1a1a2453d8a791dbe28f461a885121e21ec47ba8a7f17b304c45ec854d0c6943c643e8a81147a29e450389cb130e10945e28a7f0ca615f45ec8a71219b0d8c1e18f8d018244425ecca09131210145ec84a721fd30d633e8a0913121094243848d109a29c4202813117b218d41ee8a7f0a5e30d276fc5d5028a01343228edf0ac13e0e2ea866d10a6213c3388f830f6e3f5c19f8f5b05f21fca6e8c6cd04c21c6a388c3cb1506295c38890d1052a21f454087570baa37442ea8a87028a013481d85610a1214bc878867d0d064332878c84f0f5e1ec463c8a7ea1db181486ac4ff21a7164c29350d1879629d2388c3cb1506295c14a871107ea21f45408a750baa37461e58a3d13962a1c6e88f82a19b29ec864c657218f4494306471187962a0c54389cb14ae0a543888a3d14ea374443e8a810baa3e0a6e8c3cb1ba22a1a7c1c853109e1b04248848f0f6e06cc83947118dc617dc5438a07139629d4026887d150217542b0903b09da14242c5851b1d6e183406d815d0d76214c427912d21f50f2e14a808914de0f2c2298f83161221fc58287111ce62bda860cad321571454561471194de3e0c58487110cde2b4c1f083ef14aa18f441a83e3153a181429086f71ff7328441147118e223f363378ad28e2329bc7c18b0910fe2c147c18b0908a60d741ca80db0c1218f4306871114a93e0e1f8866f0cc642ac87643cb81120a54585887b079520fe29c855a8e2b227445243cb811229bc51b89fb136e2c241f883cb15a61c547c18af68e2b022458583cb0e2a2c2441f8ad29e031754561483f961629bc780879507e228e451b89fb136e26e41ae86d31f2611345dc8393072a160c11480e31f9a426c385881f09f214248348ac28e2b022414a887d15a628e44dc84250e2a197c7c98aed107e11f45dc86d30aee1dcc3b686530cb60cc40f486a100360b9238acb0514de2b4c7fd8a5515c238ac0878f9309a21c545614ffb86ba26847fd50b98a6223221e5c089161229bc58590b907953f268658fc8a173022453783f1147226e41ae8f93089a2ee4856c3950a46425a1e5caf707e20d7411b839701b60f2a854c44d21470e5484bc0db0c19414e05d81228e2314243888ac28797339c1e54f478c72182275cc58b1f6d1eae0eb80ca8423084416744f38efe1fb2044c7ab09e602247a349b5a07a1cba044c4f301120a544da8eb910fe29a275cc9c714060d744298c310852214433e868f14c21ee43d886370c5a2de46d38a670a96043c2d786d9104603544a8820306ee09c41e48a58936b022427987ab052a123452c840710fe3ae451d90ad13693ae62798089052a21fc3d581451d7219f4341868914c63ef45304eb9891a296420389b5891a29642438839084a198c5318a69130a213c3d787b114ce1b64411837906ee3ae477a44f38f56022414a84f3136a19bc82988530d1219f485483e321a141b6292870aa0a7214c33783ef176a19d44cb89db21993fee1f78cb8936b123443f89b50cfa1a247fd866f21513fee5da8ffb0d1a19cc337899721453fee33789da976b19bc50b49b58cea114c41e86730cde265c50b89db159a1e046128fd6919317b430d44f381121eac229835d052a21fc4da867d0d0613cc7b78ae70c6e232452490130c122a4406d83e3072923263418a1f13c6267c34683ef0cea425c86644f38d0621fc4648ffb09e6414c1f18bb4a0a7414c34490b50cfa430485c868d0d1e19cc33a885108a61ee43d88b17106a20f43c0877920da2cd2279c6890cfa26ac5158a4f15b613cc80983e321a93fee34490b50cfa123482990c11ff5430e19f87810fdd43064e189cf2026277a7fdc48d090e1a2433a867d21721a347fd90faa17327fc50590a7a026286a279c4f3149d232634183ef11922ed284fc0ad0fe123261f781450d121a3433e86730d76232484f90a31f7a277a851d03121f5427e7de8a1aa123173c2ad49b58f5626d48459091109e1edc42987ab136a425e21286751e0619cc3318781133e287c7eb5091852a02243d589b510fe3802845c66313c538063318ae6936b022414a87ab136a3802843c0af1ec542164ac87869c0321fc7009083808200ec88f89ee9ff738c433986092106036c7fd8b34a107262c4cd90bb12fd38066cb905310fe380442787b710a6123c24884530cea20f43f490739f4e3664360506d93461cf44d34e019b2e2a5c527863d106a214c2478491157a293c51589ab08a619d485f8673107a2cd417387850c12181457881010a461bdc700506b88a619d441e86730f0a33124dac7ab0c8e214c1f78fa7214d1eae04482950f5621ec53647ab81120a543d5887b136a2b4281ec52f2047178c30d501b8baa2ede3d887ec936b21fc58189b3146627dc4da868f0d1a2edc529901b15360f8c8898b20976f1a24346868f10fe2c0c51989f7176e21443dc87b1112e24a456085d5009a408a5dbc68d10fe2c0c4d98a3313ee213487d8bb7158126d643f8b03136628cc4fb8853109e) (q (ReplayFast.packedGroup 6 0xcc01890f3129e0dd424f898d051202941e08267078626a408787cf02ea1ce42a6863ea42f005c00a801306b220844bd8973006e009c01a88050e16269411b8393072e113407180eb0bfa210c4e09199103e465c3638883242b19dc6624e3d802a004c00b920912d60d644108e3d134a48344a8823707260e5c22680e91302485419d829d04b6005c00a801312a2212c4b5882121e6253c1ba898d04ce018c4d45215802e0054009920d12a2212c904896b06b2208427084e9090e07f4879894f06ea127c4c680a505120f0413389a90f9e1cc2906c031006a4832909c2370ddd48460f781e9088d483e0f5816ea41b0d54165520b934a1e343855209802e00540098ef108f6480e4e091f19c4a47c28fbce2b1339470e00b8015002641b44df835902320fb41e1506da0da26248fb8ef1238646e44cc8017002a004c23d91d6a4033ea446d823aa3ef41b42098988a27f08dc4bd8973004e44fc8fb8b82a3e71b1c3648882a0db004c00a801723e6270443d8013002a005c8e191b9133220848368e3d105e20c44d2863b07c225a40749201083a2612900c3591ba541b60098015002e47cc4e091c32372208403a803520da26540098015002e47cc4e091c32372266430885152096480c1f79200a40f17a42f38b28a40b19f46ca89b8a40726548e191b91332184482580e90a2a004c00a801723e627041ac8397046e48064c2874512c61b148ffcf850dd947f600b801500261d043a689631aa225427cfcf9f072947ee2108832a14b00cc01890a4a3f3206430051f78d8e1b2459551f5883e20d28f9d1c3237247c63378998a3df14544b651ed8e5e47ae39a87db051147a62f18d1ca3cf1e3c3b6506d934a1e5483651e5890e347a8f1c26712a147863ee80a49c1f128c70751df883a0b1a8eec71d022e403a8edc7d523b312ac43151c3802e00540098e251332470c8ebc66f138147563bc8024a3a7145c8e8c5111655473e3bb87790e1626928e5c7df0149470e8e1887b2381470e712887b1766190420391c306ea38944cc80150026005c4be807300e201d48e38b0f2396195c32f894ca39b1f647a151cb8d5e1adc8e4c5bb0cb5471e019803103fa04b40b751c39c4a21b48e18d95080e12a45d988630b8619048e2812d02ca029419584e6a38b00cc01883dd02de0cd40fe80a4a38721b48e0d1bd108946fe1b7894ea37b0054009847b08d60dfa8ddc7df10c546e631b8e30a36f1f5c4d451b58f321e5c03e51b384ce1b2c1e2811d111546c608183aaa35f14e466c51ad8a7a14fc58d44818902120c03e51ab8322196a8d4c6871c95469e2228301089546960eb8e94a347094438351a18dde467e40d8392a33b12cc221519b84a21e643cb83a9075a071403e4b2984622ca264ac6d91929466622c87851079465e364835f103d465620083d6a31b01048c651938f62213c3bc86b90fd9464647b8340a31f18dc316518d966a46128c5c81f07860f043658111022a2c728c4c411186d461e0f2813aa30b16a48c1c1db162d46061e1831f078945fe2f685310c4145f613f840b058d45ee06e83610729431643f90c496f73d845bd4f4390423d0a8bcc01b003a01125cfc5310a6a2e7a8bbc6310b7e318a8bac5c118c545ce28486049b43148c6d050a1815e02a485051718d262b5a8b7cfd721f6162c83c8600a2db0334083516b86a6204a8b4c2371f65459e105823ca2cb03a40ac5163860e0d5a8b0c58f210b22a4842515f8cd219ac7eb515d89fa149a8add157162d45662f180e9194522260888888a2af3ddc40f51558a0616e42a75153889e0e528a8c03b007e279c11b82a0a13f02bc84f4c0d891e44da3d4c7a91819453e833823714454536369914b806a00dc7cc51498bca0d7407181810195451e020803d0c41451644c8050a2870a948a0c2a1062a0d0a89fc5170ef63eda895c44d09c50a5614a8bd910fe44aa89ec53922771c6489cc8190c3544d63a08834a2571c441e58a87140e272c4c38a8122561a3c3469135226644de3dc8850a26b1a343478a071396261c2479133916244727c7c3771f1d44ae1e58a872256214a779c5d50ce61b0433a8ef2a2570f2c543912b109d44c648f88a4a2570f2c543871122562a02897c33f0fe544ae24784911396281c3db88b1223f261c88ecd9f21e9444e33990ff8cea3f5a87ac6750ce633126cfc455186b1e0441e4bd98e2220e41e58a87140e272c4c38a57052a2a0c44087e7186a367c33e868f0d1a1a2453c8a7510a22f645388f7506c60f0c7b68e8f21fa043c12f8b17116223d487a862f0c6a14bc87f8a3d219a18e453b50ff91ba01347ad81110abe08fc286888697b31a2453c868314f61a34347867d140e272c5ec87bd116223d487a90ff147a404c888c66f14ed43fe1fa804d05461c5c35c856097b30ecc50389cb084a29fc87f8bd9147943fe1fa804d21fe0c6419082a2a1ff22c46d388f50b5e43d47fe4d9f90a630d63f38a83140e272c4c38a57092212342478d9f0cfa1a0c3468689109a29ec87d88b11b4e29e446e88f50b5e30d451e83f514ea013487a8f5b1ffa0a8c6e890ff0d8a08fc22a910385f220f287fc04d0e3214bc2998635201e043c1b58159017e207a87ac34305ea43c622a883c9b3f1234538848f0922121c5418a07139628244c3898914ae29d402b8675109e) (ReplayFast.packedGroup 6 0x2652073c0eb01ce482a0d7c5d512d9069e8b791cb035e069c00b801500260d641ca8989085a46fa8a5ce311042452a8e5d1531c62121c8e58df7137147264bd8973162e22c48e451cb802e00540098493091a12544a7836f239625aa8e4c017002a004c0b285ff004a0d644bd8973004e47247bb877d0ef6207c662907901d608c41cb51cb9c620ecc8de8017002a004c2ff802512f625cc712884713321ddc8e591c9162e473e3db868d109d472e90c8e30a39305941ac8973004e472a8a9ce310766005400b8013237a19f42ff802522a626e40b2835912f625cc0138e251332211c7c98777134a4724249848d092a253c1b7896b109e1edc58b91cb9eee207c377823120f1472633e915310a626e28e0c43505c945be1d98e31002e0054009906d137e0f841f38989237a3bc28a9d15307664704718515390e238c600b80150026480a6f2c69b18491b3e13e83490671059600b80150026480c00b801500261b3c4e2836d02ca21c46ca8f150cfa38c4431899d0b8617bc30f810f0226260420291c482cb004c00b80150d9e27140b285ff004a0db44b583751322002c1ac897b12e6009c4dc80891bca258c5e287b1109e1a34712899901c6344c8a9916e9bcb004c00b80150d9e271420185ff004a0dd44108073006200d413f82c106760d244ca82e50baa1fcc6f287f09c63004c00b80150d9e27142ff802506da25ac1ba8991104219f471889b90112213c42984030f5e1ec424389a904fe1ce431583dc9c63004c00b80150d9e27141b688711e2a1ab435591cb10c50f463f180a4879f114c41e416592fa01c403980750026005c00a86cf138a0dd41f0906d137e0db44b583f31302471c58783f1130a00cc018803502ca05bc087813107a20f3c4ce82c10bde187c1a4867d0cfe1a24052894d137219742de886a82cb38c41f08015002e004c36789c520da26fc1b6896b07e626048e383f1130a00dc019816521e602947e2897d00e201cc03a8013002e005436789c506ea0f8483689bf06da25ac1f98981238e2c3c32f894d2293472432b50f384f612941ee4e3192fa01c403980750026005c00a86cf138a0dd41f0906d137e0db44b583f31302471c587899106b200dc01980310c1605d48528999021e26742f480e30196452484c8cc7998e2532367c017002a004c83689bf07661b3c1f083e713123bc422691bd1382473c41e46cf802e005400986cf023a04444e6898121e6272431c8e30a1e7005c00a80130d9e02ec0628821006e00d4300866f1382265428a8f9913491b3e00b801500260d6487983c323021b3c4b68017002a004c71289990bd21454300866f01c627045ca89888d9f005c00a80130bfe009401b8033132a17547e28821006e00d44d2870b0eee121c00b80150026003400585ff004a0d644bd89730bd21fb43d78863137212543db87b10d9d43ce712899921e626e400b8015002619bc43889c0a42f2cd40ec8b16a39f005c00a80130bfe00944108037006a473a879c017002a004c01b80331f8a41b41d9884b0bfe22048de85e9242e180487992199f26269290bc0e301be482e4c489812387104477850f3802e005400991eea0a31d8c22345ff802e005400985ff23e221f44e04e83962e38f62498e8f10a1337e170876e8fef1e3c4e045ff802e005400985ff13721fdc66f836d082226344b487c710c2218c0f784870956470c05286ab1399337e2ff8e3d137117fe3fb83e10fce005c00a801306b2208401b80351c4a266461089c121e61c2c4d285ff130a103c20d896b12d23a0c33b90508bff26941f0835919be207c90585ff1079482e33c86770d921b1c1f0835912f625cc013883b0f0a1b9c3728cc507261804441898901be10444c04cdf903225ec4b980270cee19e42fc86ed0de21e141168cdea1e71f9c879878d134943ce00b8015002627041f08777107a06e433b835920a217fc4a8505187c225ec4b98017002a009c009840f083625ac4b4919901d233141cb82311f52207c374c6e90c0117fe0dc867706b225ec01385ff13120dbc1b68991131a11546cb848d16422cd42d68f6d1d1e257c13387be8bff3edc11b85ff072d1fde00b8015002600dc01987f71f8b18344e44e3d9e2a30aa3fbd2091c7a26e47e28f1510c621943ea87d30fee3b4c0524f15894612a478a4fc5908241444108037006a1c2c4d28e3d137200540098017241225ac83689bf00e601c44e08fc507e20f9c4c289c506aa0dd4254848509c13f1600b801500260d644bd89730062009c01a8393072a08dc118823901c603ac4c28355241a1d0c160899512c6096c28a86c50e3a1bb42998fc4a0a338f44dc80150026005c904896b089a210c4e08453129e128c71c886310ca138c3e981e3014938f600b8015002641b44df920912d620840398031006a38f41f883e7130a27141aa920d0e860dd41608749132a258c12d827b134a1454362871b05ca37943764e3d802a004c00b882100e600c401a8e3d20a21d241aa8743134a0b044ca896304b61454362871b0dda1ebc3bb876f065a0b941ba828ea0a300540098017241225ac1ac8821006e00d44a89051089a0e4c11b920aa0a300540098017241225ac71e8951242e13a40f990f312d203a482850f3802a004c00b920912d641b471e8951242e138427481e1090e212c2fb83591042)))) (q (q (ReplayFast.packedGroup 6 0x9c30081b90b1606be2318895121901d600b80150026106c7e9802512fa11ac4c683e706b620940398071006600c401a8f1502de07cc0fe80750676132c1a484dd088a02945d5819d0afa06bc163874f0db21f644ca8f270ed906be19d8017002a004c14786d90fb21db43bb81af0fe501d600b801500263f4c012897d08d626340398071006201d401a82c10596096c1e08487088a110c0ce832d014a0a3c2be87d90e5626542f08c5d0b893f4e4be846b0062005401a8355241a32441608743093e0a3a648c87d19213c5620d898d07ce0d6c4128031006a043c1e2825b058e0b041aa807317ba208c36c874e92fb26340e9899123e225f478a89811372005c00a8013137e2704708896b07ce3f4c246897b12e6009c6188e8910a210a48664fd3802a004c00b8e1112d60f9c4dc848d06c600cc01889c90112106c1e1810f02ea18e4618899c9e2b005c00a8013212a26e40098015002e27044df83ed1c2225ac2468363006e00d407483c11e2a3f4c4d2879f20721c344b1874923c53c5600b8015002626fc4b589b9091a00dc01a8025178a3c5414a89a9134a1cfc6524fd3872e096c4bd89730062005c00a8027002600d41028239046e26141aa82c50e8626544b185150d8a18043768d131f573ea47d54f1581d20fb4246836312f625cc01383971b2e214421483c3078208140ec8e8f02222c5c7bb906092fb004c00a801723e227040e989b9131a38444b5897d1e2a0f948e289cd0cbe46e44e44f158026005400b91f1138225f443d89811fa618f432f899892fb26340098015002e47c44e08e1112d621ec4c8836312fa25345b389991e2a0f941f1904b130a178c6038963103e2cb436289a49e2b004c00a801723e2270443d898d03a626e44be894d16ce2664708896b1322123478a80e91862412a8e2c991238712348dec36316a13f4e01980310026107c63e8f9f82f205d40fe81429e2b21ec00a8013002e38444b583631f3d342612f82ce998f0eb425f83ae83a7004c00a801703a6480a261c0330062130c25f816e83a726340e98cc7002a004c00b8e1112d60d6c43880731046218c36184ab095a029435586a7133a3f4c4a641d3998e263443080150026005c78a896b10ea26fc68481d310d546de08f861ea2df19bc84ace251391074e00b8015002621c44e0835b12f600c40138035090e128c26484cd07820f0c4c8825b08a619d4160842d0ce6198c4a881d321293c560398033006a0eb41d78f15097e219a22ec895121a117278ac073006600d41d684d1075d331e00b801500263c542568cc7139a1ab4432887113821f5c77d80a1002e195c0f2906d8aa218d2663c98d198e41b28a5c6a910c944063548652a0db1ebc8db897b004e265489e85390d0e188438c871f0d962d7a663c98d0f5e3c540e48cc7095a027c0398017002a004c4328877004a1f5c4b1828f20da2f744d24cc7802e005400986a90d5a331a836c81d103225cc00b8015004e004c4388875138226fc3bc8d41130a41b44b583e70fda19d48cc87ef1d7a421a836c073006600c401a840f074e13541604f158fbe4782718c46b088538460398033006a3842684c07307c20f9c7958988998f25342f5899c961f119422145ff802e005400986531df5039e195835680e734240098017002a039c4e2837513220db44b585ff004a41b44df882112f625cc66383f1130a2c3c8b789b91d1201cc3d887b7135209fc39c852f22022652039c013002e005407389c506da331c587916f137230040394b0f9a12260466383e10026005c00a80e7138a471c1b6896b20da26fc1f889851c4a26643d780730cfa170c8a990f3014901ce4be807100e601d40098017002a039c4e283751a1226041f091c7161e38c46ca8657137236c44a64cc79a12260471289990026005c00a80e7138a0db47188cc71372452c8a991bd080a365478a85c3238946f60098017002a039c4e2836d22df38c44388f1510c5454e087813123ed452e66389b9002a004c00b80e7138a38c4778c67d1b29331e68489811c4a266400b80150026039c4e2836d06ea26444be807300e201d442582950812471c5878ef11b62331c4274ef18026005c00a80e7138a0dd44c88e890bfe0094606836d12d61edc8e4914b134934267128999002e0054009906d137e039c4e2836d12d60dd44c88e3106b20fcc0748ccd072e0e5422682f7108e211443889b91a123a262488e889a13004c00b801501ce27141ba89910bfe0094606877706da25ac7188973004e421c3f687b7239241220b2c3f31971039e1ac8017002a004c8b791cb078625f47189153021e3bc44e686351a1226e40b281cd0a5e039c1e085ff004a2eb48de814b1f5a2652684c871195105961ac8017002a004c8b791cb078617fc01291c3132a2eb42ea8d0902c9470e0a2915306b2005c00a801320da45bc8e583c3021e3bc44e6862f1c4a19120b2c359002e0054009916f23960f0c77881650bfe00944bd897302463e344638995114e17548dfcebd0fe146f64c0897b12e600cc01881f31b3205bc131841b13093bc68a98e31076646f41ac916f23960f0c08c898123863bc461889b89de338c44388f1510c9039e0dc80e6834f01344b640e79c620ecc00a8017002646f41ac916f034e38944cc80e7072a2624778840f082225444b4815d009a) (ReplayFast.packedGroup 6 0x1bb47c289c08aab16cc2a843a7846e374c40d8b82806b00d44d88013002a005c9289202806b26548a689a5006e01cc0188017002a004c01a83a7130a0b1c13d827f241a096c4b180251786312c362921d137214e438d83d9139a1ebc09c80a50d5621aa1d3c073006600d49238995074e13048a689a5002e0054009823724ae496428a8513139215545c086ef135249748cc87f724b515568a689a5046e0e043bb8013002e00548a689a5132a14544e48291006e01cc92d896313220f5c12d8c4b0aaa0a824c8c825006e12742548bd91321496e4ca8037002e1f1436c8c950e62096c14e82a106760134723925b130149768a689a5006e25ec4b98017002a009c009881910361b243628393072e26a40da8c95198a14bc44180dd0176260431089cd24b718e48525259a29a269411b8fb70de224c43bb86c313521f1464a87310a5e096c2ad829d0b8e0cec40843a7802e00540098025074e425292bc50d0d8e1bc24c4c1b907350e9e8a689a500e600cc00b8015002600d428a92571f6e262470883a71cea270292bd14d134a145400b801500261de43be89c11c2225ac11b8b831032180407180eb227d31ce0878c72a4ab1a4c30f524d9132013a917c5330abd475e3498852a38f17ac33f861e8983005c00a801309824252795d14d134a005c00a801310f621d44e091931371130600a8013002e0f8426089b1241225ac01b80731e5626e4254887507b2471c4b483ef130a475c0f68864a38f00dc1f0807309520f5c43a91c723ae218c1e8c01507a248ba8ebc03707c201cc25483d710ea09ec43288630b860292795d24d002a004c00b84c1136200dc24e899123ae212c00a8013002e0f84904896b10f620c479583caa49b212c00a8013002e0f8426089b1241225ac9268089129e19bc4e0925390f63b5a926c037098226c41f08073229a269400b8015002639647958963249a00948c989c124a321ec418524d87c2483290ec031006a0b1c12d914d134a00dc00b8015002600945e1921c9e5745344d280170026005492589630d8a0f84039897b12e6009c3a68025132a14545c186ed05f21dec795896b04620e34670524b806e00c401a917d8e8a45f2260d24d130213041f080150026005c01a807300660e9c4b583f1130a45344d2803712f625cc01384c31cb249444b1881b06c20d7c1c18b810de2163c288866f0ce2222c4e088a519221df401244c3806e471c0388017002a004c24384a9093a12944dc819b014a214c6188683139a304c4a644c1a49a26041f08017002a004c925896b07e2261433789c108d626441ae9251006e00c401a84c109860f4c1605251a29a269401b8073002e00540098e5907b2258c09886c5133a493e2f1881e985726b443b8c2aa497005c00a80132495493600b801500260fcc4c4924b9c22475a924c5e30c41491e1d68988a48b113473952438d961b3444552418ca648fe2e1876ca47b1f74353886aa477073c0e88852a4731f5c39c51b985160cd48dc523790d61fe44325235880a48ce09888caa4630ccc145522f866a0a2a916c8751ced48ae1728774a4531014100522784b60f7a912c28b07bd488e43b921ea44311342358e1d1321453600b801500264534901521f8952218a90ec4a913713e663698f98a4370d9c2f4881ea43314548fc8b18a41711c41d751f78db21cca8f8c5d50fe1478e31c860aa3c310a47c651cb914a472646f823ca38b16a438c43d18fc20f428dcc32d0edd46362d78270a2df0b843ba50cd85c212d422550918d3614d430d50618d8e222a824c67d10c13f4e3a288349f8b0b84225497d8cfe347201bc97d0026005400b91f1138211ac01b8391136126360748dd28b97099c77041d38e9a483201bc97d00e600cc01a8037131211941d7407585121cc201bc98d03a626e44be8017002a004c03a89511f8a26947e989c107ce0d6c4bd8973006e005c00a8027002600d4825904913523294368873b0e1626540128777186a20f422d85cb0f6e3a3c58b8b350cee4252824c3e706b625ec01b8017002a009c009803504ce0f0424986d30e161ddc3c6883d004a116c22c87b10fda213c38f858723193f4e00b8015002625447e289a5209200dc01a904e9f8b109400b801500263f144e0846b1fa6250c48488d1046e0f9c1ad8397072606d4231806705e60bec15292131f6e1b1c82590611eb614542ac81f90d821a0c33d50619236226402880e90a313f4e0098015002e08dc1f3835b12e6009c1cb83931fa6484c36486c71106038c84a4fd3836a004c00a8017138225ec013877705f6118c48788a90ef626b443e88429f8b08dc1f3835b084a25ec0139199072e0e4c22d9039166a331445288f710d2247c8258fd301d203740c18fc51032484c378877909e214647ad8ebd0685412e24a83c303b2214a81cc7831d713f4e1f3823706b60e4c22d8397233225ec4b980271076484c7db86c90d8e162c44180bb230242ca03ac017002a004c8b780749f8b0d6c4b98027103e465c3638883022203740654c3588b230d2793c4951e2b04541e14c5d8a2642422e5c97b12e6009c42788510fda076c24985cb0ba22cda03ac98d12fa005c00a8013138201d462e89689a6b21f469a4c5d8026005400b8425006e00cc7e283e706b625ec01380e919720e5c17b86710cda06ba265c0e912f6)) (q (ReplayFast.packedGroup 6 0x466e05a80b1058a20b41605183889a121c05a80b108d612fc2548a11141a38dc70e83c1045208dc12d82c11409232627688c896f71f5c397401380262dea240c013090145e600991788f53004c3d450bb802646d2852c013233539460098e50a0e3004c85d506f802641ba73dc0131cf53e5600990709ea7004c7a94f6580263e527a5c0131e953d260098f648137004c04d4f2380263c8a79fc0131e9102660098098808b004c0224ef580263bd204ec0130139011e00980469ddf004c79f404980260122761c0131ddd1e8e00987a29cd3004c73448a38026228a720c0131c811e9e00987a69773004c5dc4b7780262dda59fc013167d01f6009807c9677004c59d4b2780262c9a0b6c50309fa008404980971042152c358865b1be610dc220843d02da28d442288590ee905b61b780b5016601ac3378a190c1a1814083816d09bd389e3068fb5020d3786410923889b3207c33a84f10ce619bc76143a18026378442290a5230647f43068047009220841d0873512c625543bb8043170208a4713810512d6354c4a882c509b20b1a713c013214a252c5934de1802642948c191fd0c1a252c71343a1a382460c8528de10c7a209c8fe83a11089389e0e28b269bc347bc4229183214a1ddc4a58e271bc10e8630681c5074147f62cd85269c4f1e9471391529bc3004c4b68821008e01246f08024a3df004c8c190a50eee20840238049100600944b68de18e9e17546f08738a3834294302859b0a4e460e3ca90a4a2a7149c306514d8d26213a1d0c3a1020d42a600990a8a14b21048528846a27f164c2c0513186024702854c6371e7d4296009847b098a13442358ef4a12b1ebc39c4f2b85fe0b92594c01316513b8e23d89b1108d38960e084e49c230f9c1ad83929beb103c6fa4c2b8b46460a4d8c0130f2a252c59384830f1e00943ce8777108a21c44d84b298f5e1ec47778962936326c44b849b986de12f24d8c013008e01144d889c506da0fec1ed49b18026011c02489b1129e2c843d787b1167a258a4d8c48306de26c42078257075e06f442284c9183d26c61b78955186e3d8411489c923de1bca4d6c4331353083413849a58a2e1444594499da152211a399c6d90f8a1cca4ccc6210b52187a4c8c26520c61c6a4c2c235045a2caa4bdc403093a3afa4b9c23106be0e5a3f5c4a90997100c1ee44c181d20e9a1e8c13907b1069e3a6883682eb1b643ed8cde814b21bc431407383ca04f2038c7431119004e00989a900e62d0a01bc539006317ac33f861a804f1a9431740178a2a277200ac04d245d004e8a689a50d8a1c3c01884c1006e01c400b801500260fec201896b12a2484c01389cd02ea02940d3894f093a0f440ce89d11df627021e8c03700e6005404f81392449069e26189b8814b005c00a8013006200dc1fd896b080a25a48a689a50806254411b86c50982484c4c880a51c4a26640748397073620741ae84ca814b004c00b8015098200c401b83fb12d6100c4a8914d134a1b14909817513721ddc3879193135a0f440d380370026005c00a803107f625ac2018951229a269426089fd129e127401389cd0e1e01cc14580a50bff04e41ef41a7806e100c203914d0f960d343a9880e814b00dc0098017002a00c41fd896b080625448a689a5098227f44a7849d0d8a484c0ba89b9080a25a43878073051602941ef859f021e261491d81a702b50f4601b8013002e005401883fb12d6100c4a8914d134a13044fe894f093a009c4e6807309a2110c22282e1032e0294350857d0bfd05d601b84a9229a269400b8015002605d44e08779185505d64388174804f45344d28017002a004c01880370d8a0fec4b584c1080625449098237080a25a4308899d13720f44013894c87a300dc254914d134a005c00a801307a21aa46ca8865138221dc8ea43d1806e12a400b8015002625448a689a50d8a01cc09e83df04b60f4438d829d10c61fac43b89ac804f00dc254914d134a1b142f59197103e0d8433f861f022e1c3c01b807312f625cc00a80270c3e186c08791ad07be0c4c145499da29a269400b8015002600c401b83fb12d610144b4840312a208dc36284c1242600d44ce89310b1a25ec01389851322045c91d8e4f0c4638ac0ab853d0a320394898499d802e00540098031006e0fec2608403080a25a434d869d130b45344d28017002a004c362896b12a2484c11b8037076625ec4b984c31322261438d8851132b099461e49858f6226124c8c017002a004c17d839b01d242524c2c97b12e61ef458b893f229a269411b89310b1a009c77187891303116c072839a8987212c14a4175a29a269411b8d530eee488442140358d360012019d193004900c601b80330062005c00a8013132a00d471289990986267431f89850cde26044e08175021e454c49d9204898726547128999002e00540098037098642944b48985a29a269428a897b12e6005c00a8027002619bc4e08e1112d603a490c86010b1e19c440c92071705130e7128035006e01cc26183d902621912261c4c30c89202e27184df101622020e9c5eb24a900d601a89950982005c00a801303a642523fbc4a70279074e00a8013002e48244b581d312a245344d28515002e005400991fd074e3edc01280eb01c61df489f41d3a29a269428a80150026005c92581d312c600943628f2b1bd6) (q (ReplayFast.packedGroup 6 0x1212298c0b50162096c1338a05083a1d34164425d86b60d746b68a0c84133aac1444171816602c40498b9e829302d4058827f08120b22061ca1501861a2485c40c382921cdc0878209145214c439f8a05190e181c39d8a2d142a26f405980b1014e02540498979012e030c06d80bb02e2280408b804d0d12309449e85af1982222c87b825d01ca03a44588ffd14320cfc3078cc50a12174481d493d8d1226d2061c68902921cdc0878209145214c439f8a05190e181c37189bd012a024c4bc8097136a330487b8d25111624f42f780c3103d33066608a0c84bb0cf412e82a29a4b0d7c88449b58e6e043c1048a29029214c439f8a05136a321e05980b11a4926d650a820914520524298873b145a3094303873f140a1cdc4de80a7136a045c0268da70f720cf442a831f054526d6506810f016602c469c8a008c0f082451481490a621cec516873f140a1cdc0878a15137a02cc05880a712f2046408f811d140205dc0b880db0c0e1a2485c8c25136a2c6a303c3eb0c0d26d624987b910a9181e04a8093012e0d94208910921ed14c639b810f016602c404a8093012e289434488530a62207430383b7023228040bb81710822106c06d8d8921ed181e39b85310c2e17b42f7881d103208245148149144a1a2450a8c871432214c427832303ae02540498097141a373487b89b50b4a1edc2ad8a2d0a121d0c3038a0501b6374a4dac9bd014e25e458b8da7110e231411881210de20fcc284897301b6181a298c2091452289434489b5142a1cdc429884f06461ebc0eb89bd014e02540498979012e424430d8b171b4e14bc2989157141a373439c90f704fe465c502888b07e208dc05d8361072d455e4de8979023a0eec8ab4dcd8d121cdc660c853090e043c5f14c87821e02cc05885e30a2a18046e680db141205c4500811918ce28324dac2091a9105261048a290db228541048a290e6e043c6608611012e26d451286890292286442787af0e5e321c2a74149821e26f405980b1014e25e42f185150c361804297853101b606dc8658171140204640a48a0d0ac6161c39a825b04fe28144c282a0936b08245148689109e1ebc95689b514314ab679d8611012e153c39752a58a121c126e6c0b30162178c30080db01d23732950c25b0e69330605980b125411cde39b893b14312e7e0bc8177019a050a39bd2a5041228a430886890c3e188c40c85ef0a5e213c3d78cc10e6e096c7758a0d04fe1cbc50286d1173d1cde3d7873699833c6c66052ab91d228b2952d2a51276181450c52a78f2a28d2952d2a50d12187a952c689041228a495285e31432148437e873f0da2285442787af0ede182450280db254e2804954c3f5009a0562953c84b020603dc14a894b05c62842952c06f144a1a2442787af0c3e38ac40c8a190c0a14242938d4716292e7e3448853173e18126e9c3f11ba52e7e50a8a25137a029c4bc806f0a12149c3788501046e08b45048b9f1b722842692c3e107ea3492660c0b5016602c404a8093012e0f846608a0102ee05e406681430206252c14290f705920fc450252a187c205dc6608a0084131a241048a151b3726f405b80b5014e25e429c8cbf0c4644ec40c85ef0bda1ebc3d887bb10a61c7451681d70f1a403c6cd881084131a24512809701261b1405980b1012a082450092a10c12036c08190f7254e043c0bb83e112e64a92953cd1b0c454a9668d89bd014e25e430d86230e3a44ec2f785ed06421eec618888b161b075c6d34209944a212c3088093012e1adc950860922e6051436289bd014e02540498979012e1bb4378877705f208247d18b0d146a33fc8c986750f0600d461887bd00d22cd449c8b1703ae48ec72792a38bae1b02586c06d00de211c32b8b0d08e24492104c6c5137a029c4bc85eb23ae074c6d8881f0c360c8c08b8113041246b2950ca190bc6346c30d529f8206182294ec27905894a6e378881b072d4a6651a919314594a5e04888eb04dd4a5668d8c4a9cc702d40598e62a527127494881bd16454a461fd83aaa51f0a9c26f528d86aa203a90ec73f24394a2e23f8b26a5131d3420588309d1b11c47464eeb903a3baa869cb1521a54a1e1ed923107b14a160108108a5070b8c3b9527b875a0ea40e2927aa5030dbc1d4927f88da11bc03e527d86e21b5c1d683a90e0e1c240e2859b24f70c3c03e527986461a2449d85e303ae186c2d58cb692cf225c4b352778d12213c30d85ab0a8549d61bd837d138944de18b9136a4e71d145e551dda276186c31187bb103217b42f791dc8f0f0be41c38069103e256c3738786a4e31b5c385526f8da61b645499193152949b6352926b832a195a934c6370c09358e2f88d62a4cf0dbc8d84f7b8c9e07540d68f7aa4cb2c9c2418844a4c71d0c930c27d0e61497e3c18ceca4bb114c22c84971222331292dc6ad24b312b4432525590e2492e3f191d8a48f19d43398d9f166548e6506801b003200744e2522f90fa0d5440b522586e20dcc854522186e61b641b88ec306da0dbc7a1859509fe140c3978739051236bc90ec7430f594836017802d0de54826373919e990b123459083c10f5e3212903c0fd020a0672902ca010036007400c8968a4070d6c7c051ef838a041a8e0cad919e62a8a8dac25b0e9628943a28a29236a209c3a2809510c612a4147821f220d46d636287af0e35) (ReplayFast.packedGroup 6 0x485e5ca8a08a2af1ee458b505d80a605726a4c5e30c36187c4de80a712f21b1427c884f10a61ee43db81d7162e3ddc8ab811320b92c4639f8b109a731ce439782b30ead269625f8de88f0f0b8c4a544bf9a92269451c86d3144a12fc5188787146a025404980971a6621c44208845172a1d646ec90f6934b26943c38a351a7228b48ffc87d184132e61d680cd1c8131ae1f98cb901d231aa8e8c11503ea056a62ec65f1f45269633e8c5d0e1e025c69089a50c5934862828550934b31743878d21097e025c32286e10dbe26944a54c5d8da628946908a190d8626f40538979143a178c5d38a1517062c6428a8539197e0be430087190e3a188462e81b70642485a7fec87d17293486369806f184a34827abc3df05660f62690cd210f0e28d4369860d144a181437086df129603dc50084bf1462025c04a809301fa43dc1f980cd0c864abc7ab8871108221143ac8dd9a306218a690c787146a183437086df129603dc50084bf1462025c04a809301fa43dc1f980cf0cb61d7c4ce884706ba33c268dc19908911e1e36987868feb02d405980b1012a0f840b78129141a0a3c1f583e7140a37d450447878fea02540498097144a1b6437086df129602e46ec83e11a4243dc68d8a190cee1e1c50e89a5140203a43338fa316aa28441ae845307292696095906c8f0f46647fe80eb0bc626f405389790f0e26948ff478781d61b0c05389790dda1bc43bc87869ffb178c4de80a712f225cc30086790cee474268dc097012a024c69090f70dc23ff436c8a290dbe252c3fa86c30c1a033c06686571f464abc50e85eb103e0d7468d8a10a55f1b7c36c906c9a37208436185eb103e0d6c5068d1b0e3a186c12d869307be12cc51c4ffd80de3092690c6df0dc2252c0378ffd1a421b7c370894b144a3ff46ec87f5104202dc05a8095012601b404b8a19081e095c1d7844d0cce3e8c329875f0eca134441e8813255b1de451651ff8d8647fa6ecca250dbe1b844a588210d8637647fe83ad04521bc4284860d143247fe5c18a149ffb1fd404a8093012e033c07e86571432199c7d14dd9944a12fc51886d914521b7c370894b01721fd441086c3012a024c036809721ee09646ec87830f0a3ff4502828b07e227f411b86f11322142495691ff09da144438e8a1904ce183450680cd07b547fe4bc80a7114a26f48ff826111154ab622d81b7073547fe4de80a712f22294662888b11da0d7c884c2d104253ff6514894b0d8602d40588095012e0b0412d828f142a154438e8539143a37ae09b86349bb31b6451486df0dc2252c05c87f50d8626f405a80b1014e02540498979012e1bbc3768d53047208c4284858b140a0b0412d871d09da220c66286790cd628647d18cc38c1a033c32b47f58db212fc3fa8a391bb21b4c512867d104202dc05a8093012e28a48c98a2d109e214c00287af090e1b8436f894b1bd6204435b8f570c4e1d4c6fc8a0d1b2e330c5084df99042100c1ec4deb890e208436189bd014e25e43bb8761107a1bb4377844d03720bdc2c584431fae28426eccdeb145a285425f8a310fea28e40618a1d0cfa1b0c05b80b50162025404b884f10a61ebc2438df90c0a28643698a2516322e0c3bb82291026204436c86e10dbe15443a9894b0c6204dc0958a0d051e365c1608a1109a237626fcc0b7016a01bc61286f70df620426f5c7f5147219f469c4dcd8bd632fa688c0f70c851fd63fa8d109b171f1c43b88129b1324dc2eb4d119a22181469fc66f1431344668884bf0c7e190c30680f71b15344604a8093012e1a8c49ec6631f451fd6280806f0da6149a25fc93d097e208436180950126025c03786e31b1228b436c8a290fea18dc6908a1d142a036c29c86e10dbe252c07e80cd21ee34fc688882d0e9a28149438237170a283269fc097012a024c3fa806f097e1b8c69086e10dbe252c07e90f70db2285431b8d3f1439344605b80b51a2220423faca191b1228b46e684bf104e02dc05a87f51bd6204a3facd89145a373425f88270fea21046434dcd9b1228b405b80b51b9a20446f5c78f190d37366c48a2d016e02d43ac8e169b131b8c0378d89141230946e68a190c1a03f46c54dcd990e36245c68a089b131b8c25f86c3016a02c403683810db21b846c48a2904b218dc6658a1514321bb43788deb0eee08dc51a8a05108220ac41382ca9b13287451486c3137a029c4bc86e10dbe252c05c8a151a7e360c51a877924be30cc37682390462143444586751149360e43d88409a7f28a429c86e100da0e043718259097e1b0c3bb8d53140a466c12d871c9a43309430644bf8db21b4c5128d3f145a12fc51488751472464c6904d3f90fe12fa69ccdf9109d348643d8a34998706646fd865a9983066432d44bf8da633045168cc3146a21043bb84bf147237e468cccd51429330e25f8a39198228b451291931a9133060378c250c0a28646108c878cde28d225fc82f0d8601bc25f8a2d0e8e289450a8c250c0a286428a866f23fe28d25cfc0b7016a360a25fc6d3106612fc690472181b6057225fca250e4212fc51a883307c22e7c69f4c258a02149a5cfc9fd142226d605a80b319851c8625f8a35106620bc04a8093012e346443187210da628a45128779082643dc20e8d53140924f63698a24897f211441988410eb212fc43147378a0247f2303c4e70946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d47e44d77816a02c467a82c11452096c94a4d3b9a1e025c04a80930a6243dc0b88a31016a02cc058835b1a6208a411b8a050582096c1e083c5090e043c26f816f089a4b82698c35b016a02cc0588e11072e113406d84df1b2205ba687c8890c72287434481711462285485c85f7028a025c04a80930a6243dc4de80a712f2106c2028a05141a08dc1ad8e11072e06d486580ef117222ec441825f0782124c24a90be9113025c04a80930a6243dc0b88a31016602c40618a1d1a7634c4506835b1112106c8b48a04911302d405980b102ee05e408792e11aee0f0a298c4bf0a6235cc50645318a6228d44448a2d0ef2343c3d78d438fda1ae442748899a1e1ebc4448851164228142438a11081e398a687c093012a025c2988a350cc63e8c25f806b1a1e1dd432d92e9004236e40cd4d2b8a121bb2687c531146a024c04a80970cc63e8c4dcc4bf257122263d787c51a8628a232ac0950126025c33192fd1f4514c623d88470a622864059847b016a195426f83e107f628342078a0509ca21f451689b9140226f4053806b12f2222468782351afa0ebc08480cf088a28445908e891a5535f64de80a712f20d641b78f2714222c84695cc0d0f6e3e82687c7770a62286482a8a1491131ddc2988a19016611ec05a865509be0f84272887d145a0fec506840f1372280437189bd014e01b44bc8229073a095c37782171032206c2218e8b14222c842468c0d0f6e0f0c4448b168cab212c25f8655104526e62988a1908f6212c05a80b30822137c32a83ab01b6339490c8a148cab0254049836d137114c623d884b016a02cc04a80930a6210448d8926709be0db425e453188f6212c29885091a1d14c6425853108f6339437686f310361b141148a290caa343e25f8db71a1e3ca44a54d0f816a02cc04a80931e3e18341b6836f073e269625e84de8cab11ec25f860307620ebc1f083fb06de33745068a1109fa3212298c6e302e228c40618a1d0c0a01bc29384fd01264b54318836d196905c62988a190dc601ac03786551a1e27b4304930310f634ac51a810725ee35f43088097012a024c87b884b083e20d40b88745079626945084d7d812e025404990f700de1b8c4f680b3016201ac50e8e3524d2041c2848d3b1afa3edc5024d2b942a21fc51685d50caa21ec51a92f70a62286468784131ae220d45008745140a34ac50e8b97972e49a2695c413016a02cc6958c7109bd34ae43d8e751469343e2988a190c6e287468784131f0a02d40598d2a9f0b14c450c8637143a19546878b8d146a02540498097258a153c67f87af25da24f2687c531143218dc50e86890c7a280432a84bf016a02cc04a8093012e43dc7c2852f258a301c50283ef1a1e283408c835b078a096c39a882d18c2139a962c531143218dc50e84bf104e1cbc7d6c7af19fd3e162988a190c6e287432a84bf012a024c04b8f8510f6209c51a8cff0cc61ebc7d1872f25da153a7c2c531143218f45008655142a301c502804d1f0a3eb45164f85816e02d43a092c48cab14c450c86e3097e01bc51486c51f0a4c1432a80210a4e1834980c0d1104519569808a1d0caa02d405984131a5731c427346558c7a4c04049813d143a280442580970d6e02d4059809500da01ac03790f7020e1834293802309fe096469584071196139c0cd825d0caa207c2f58fa29a5728a404a8a0d051e3b848cd8d2a98b70d6c62d53058dc614c450c8f8526022874425809701261adc36280b501660254035806f176628344f693050a4e13fc3298fa30bd6480c40f8a0906c6104c508846509d14c1630793039f6a30e408349ed804227b2980c06b00de38d431b926918fa30e429392998042041a7c2c87b10fe4a62298cc870a6228a443d8c07140a025c04a8093171a43dc42580b501663e14274846b052a2842977c3ef1ad13e161f08407083e2834500835b131914c62988a2d0cde28d443d92ef142a3e1466a4531812e0254049866f146a2e3487b887b25de1b1442580b5016614c427384e908d612f49448a05142a08dc5c14531880e283429892faa5df4bbc64351358c7a44d297fc0950126025c33e86831f464bf432b50bd8d1a42f297ec57f25d14bee362871aa5f30db48ca52f78ef228b43a08dcaa5eb08a41d452f3842a095a978c77d19894bbe3d88a2d10f23452976c4bf00d600842bf86530eea196c7098f3ca5d70b2c164821504b14ba6049806b25d2007c171819aa5d30254036894b03320b92973c5030aa1364e3dc87f09afb02d4058809500da01bc93486371c6a149c01184fd0c6235f46c9883504b21d14972c28f05814b8e3bb8b5c9bdf12fc2908deea5c3036c1ca810314114b7e2f58693197d19a6335866916693be62908ef8a5bb26f40538c3ca5b70b9496cc7e50edd4b5e00f819aa5ab12fc41152d38eee39d2968c853259f075c30f52cd816602c4035817902ee03340864f8b87b23e2c1ee52cb8e0a1c2c15d8754a5931ddc3b652c78f1a2892962c7c51029352e05b80b50f9a352a961c73d106135b63a08c949a1f212c05a80b31a1e101c14a8d6d09cd4b063dc849310a14afe2018e58a0fb16b483e52bd84960eba644c50919111e1e25f884f0f5e1dbc2bf8786a57712fc32992b98afe377a95bc6570ca615fc95ac8232567035c6f992b186f6252a957c109075d168e2d185ad0fd9) (ReplayFast.packedGroup 6 0x28e22fec5fd14622d060b88e148bfb096c0b88a39028a12fc04a809300d6025c2fe8b4119920d641b6889106f243dc083898d143218343eb84fd0e7133265a08097012a024c12d8171147212a41eb83fb21ee08dc14885fd104a05145ec8a1119921134268846b233e301451a92ad0ddd33260b88a3909520f7c37184bf012601ac4da919d088a375443b819d027a1d5c35186530ed21cc25ecc23702e228e44fe8e1d146a11345a64b4184b61b8c05a80b100da28145a0836d06ee096420182c09683281412d8171147226b62548caa8bfb0f841fa83f3140a2824254836d1cb114c61f483ed140a30245184171812e0254049853121ee05c451880a712f217f450083f3135a281411b8b411032207490986f107260e5c6a282fb0b1a13c422680e500d222a4672892111fa28d428c8779009a45047ad4b41812e0254049853121ee26b45028237137a029c4bc8b41146a19d48cc9039232e22945ec83611116495c50a4bd992f2029c0b88a31012e0254049853121ee17f450083f3168228d48cc8675135a281481c88a5232e08dc4de8397103e03748304b4182e228c404b8095012614c487b884b135a0f2c5088a05046e17f450083f308d62d041cb8d4501b628644238ff90c192d0604b8095012614c487b884b135a0f2c508846b140a206c6729212961b11ac42349ad812e0254049853121ee26f40538979161a10947448b41135a2f645068cc9146a41ac6a488b09993100c38780b501663324429884f090e1ec46df84e699930254049806b012e19f43448683143a3e8c32b8653033604dc973863497b305c45188b0d012e0254049853121ee0d744d686c5103e2d042fe8a0107e6333474489bd014e12346cb8b2107863db43418e8f19922c5c278814d11de1bc487790cf086526b60b88a31161a2d042fe8a01012e0254049853121ee0fcc6668e8906ba0a444de80a714522f64506848d1b2e2c841e18f6d0d063a3c58b8da7029a16bc87789ac97b305c45188b0d16823a2404b8095012614c487b835d0bfa28041f986e3137a02d405880a700da25e42018cb319ea1d0c1148259142a28b41cb92570406303406e8b1a968302d4058868d000a365c4278a29141a1edc659874314592c3604b8095012614c487b85fd140212fc05a80b3014e25e45088b0d146a19d48cc8bd9011a023c3468429187e001442784870ce628a43d787b7115228b448b8743092e372c41e844d09be1cc450a825b2216052c5a04bd982e228c404b8095012614c487b85fd14020fcc5868a35233219d414889bd014e25e45ec8d150f0601a44548b35127223ac6878a0d080612741ba88891cb2113451492091a922c5c0fa868f0d82214c2eb8d77a1ce15642ab86f10e3a08c41374d498f7a214418f92fa9a1f0fcc4de80a71a1d345633a83f3137a029c4bc883d089a19cc4448b35141a343e1ad8f271d052f660b88a31012e0254049853121ee0fcc51a91990cea212c4de80b50166029c4bc87e70ef2220441e8673089a2cd444484e5141a097479392c1162d2c361488097012a024c29890f702e228c42fe8a0107e61b8c05a80b308d62224506835b1e4e2c345ec84e510fa28b468a80db01d2037450c8ce519e235243f78d0f1aeb08e417983929a93025c04a80930a6243dc1ad8171146217f450083f31e4e26f405389791d1e2c5c3068f771a55345604b8095012614c487b835b02e228c42fe8a0107e63c9c4de80a712f20e5c1ca823919ca33c468787ef0fe63a3c0dc8f629a1f26f40538ebd1cb933c62e687b70fd92f662648844961b025c04a809321ee11ac4448a0d06b602d405980b100da01bc26f84870782096c160822904b20e5c6a2802301b6454c50c4889816a02cc201849d09bd17f604b8095012614c487b8889161a28746788a19028a05c451889bd014e25e45ec8a0d07ce3a2c687841b140a08dc1cb80eb01c617f440f8f771186234c09181f9230230fc58b4d0f82e228c404b8095012614c487b83e711122c3450e8cf1016a02cc0588d31045208dc50282c104b60f041e28487021e137c75d816e97b32c3450e8a190a6205c442586e3016a02cc058806d00d61014098816f11960434508801f01a22f6412c83d919ea0b2c243866f0e9e214451a887d1a2933c61ac825d06b6400c5064b0d9432025c04a80930a6243dc34485e31c5630c44278c29161a0eec0eb832306ba4b72586c5e30d12025c04a80930a6243dc4de80a71862213c40f86c51a9249e2444c097012a024c29890f702e228c437180b5016201b44448639143a285434490b9161a343c1f083e707e228345028d7519e2080c364825919ea0b04514825b19ed35d603685ef2196426465f80cb1452043c13f8cf507b634ee10c825899e305c45188097012a024c29890f71a1e0fc41f088890c7228743448a15217205144de89791106221c44c804f21d234ec51a8c31137a02d405980a7090e43ec67884de9a77025c04a80930a6243dc0538979233243d2687c097012a024c29890f7111218e450e8689142a42e458685f7028a343c69d8d7514192c3634489bd014e25e440e836106be30c44278c290c3e222c1918b0c9aeb1a2404b8095012614c487b884b0dc602d40598d7d1aee28141e5823714220e4c24e8d749afb025c04a809321ee26f40368979045209641c983970406)) (q (ReplayFast.packedGroup 6 0x98c5008607083632f45024607816a02cc036806b0c0e13a265ecb9f02e228e44fe8cf510792e4e5c98a1497b309dc1eb4b93946205c451c8841108a1ddc2268b93140a36440b88a39199e08dc8d04b9382e228e45188bd910821ddc51685d5012a024c04b8cbd21ee333c5c987ec997b32f450c8171147221043bb8263140202cc0588415020605e40b78639021e287467482290dde2064362861f14521f5c8244cbd97b228b44208777242e14542ea85630a2a098c4de897916323edc90c86c90d8e013c0718eca973f05c451c8779173e28b247fc7791aa5098e6ac8a3511fe28b40b88a39012a024c04b8877173e098c6e590f684c7098c51486c511fe28b40b88a3910ee2e7c37685091996398c75d8a31197a3a0a75dc7c7097e024c035809724d20b5c6db86b11e7a26e432d4e839ab228d40b88a3911fe28b443b8e631422098c5148b9f016a02cc41e844d09d213941de83fb090e28146798a0c9cc711944da4e5d8a7e46a270ac7c710ee377625188629b970f3c41e8a11089a21dc4da4d5991fe2f645164ccb91fe28b40b88a391ab227b25ecc1711ab228e24f6cd3f146923fe4f68171147221d41318a290d8a23fc51a87790dda14240a280950126025c337866314323e8c302860d0c8612fc03586a310464aec068810693db098c51486c511fe28d43bc86ed0a1205c451c80950126025c4f68a3117b232f4337866314323e8c30680db01fa332c35192ba999705140498a1d027a309c506811902ae1aec35f8d1d0c461fb438b8eea97b3025c04a809321ee23fc51a8263145219d43bc8d5323321b143768ccb0b162f6267aca11089a26d25ecc8ff146a098c51483f30cea466436287790dda029c4bc806912422f646e5871909da14625ecc8ff146a1de41318a291aa60fcc33a8979014e466459a889b00a601a44908cc511c630cc11886c50dda26f43da87b311622f640fa851902b613b408a826f0e39332e3bc86c5014e25e492f85d519f22cd43f688f70f6a0d024f6c26314521b1447f8a350ef21bb42848c330452051425f8095012601ac04b8cf521ee354c50289ed1bba20cc6658641104618340688e2699eb23fc51a8779016a02cc67a48ff82e228e447f8a3110da21046be877704c628a4362814502e228e404a8093012e43dc6a98b810dda28141148ce113da37762058ddc93db1b8c035806f2336285428a8a190c1227b40834ddd84c612fc04a828f1bb3087c4114ce1816a02c44188833236a0b02298c01f0a6123fe0b88a391a6605c451c8d7d012e025404990f711fe2e4e3d78171147221c46ec884491ff33842fb826314521b1497d87191f9e2e4c6a98b810dda1fb43f7823909da175418a8519124223fc1a04dcb84c628a497d86c516321fb43f785cd062a2f62670c171147233846c8ca091afb11ec5a64b9382e22e4c51c4ce19432098c51486c5137a029c4bc80e912e6285458c85150ef61df46704bd984c628a407489bd014e25e46a98b81047240a47d0889b03ea4172131c263142914c610a8e4085d30d6c1e2426384c628c40b88a3917b2128c2988a1125ee0ba451a4bd982e228e42e7c8751a3d14c61318a310b9e28140b88a391b0e28342988875016a02cc2518a1105d228d45ec8a0919eb104c3f5ce7509d1173e0b88c0914710ba60b88a3904c628c46c38a0d0a6202540498097171a302487b8bd91409098e1748a2d0baa098c0b88a390b9e34cc43887eb0fda1ebc43184870952128c5068f6d14211fae04b8095012605c451c8871172a43dc69987771092460c68f45cf8dc6209417485cf0eae28b451a87790baa05140b88a390fd628343f687f3063233d23f5c7d7097e024c13f84a90fd61ce495f886b01aa18ac09e4cf585d228b43bc85d504c61c3c0b88a390a6233d42b085ab23a23642687c11502b533d651c85310baa1c3c6878ddd0789173e1748a2d146a1de4371806d00de1eb42ea8171147212fc04b87ed0f5e35f439742e982e228e443b817114720ba451887cd097e02dc05a8095102a1d0c50285cf0e7233d41448d4b843e2d0a67ac171147233262548d1e8b9f01341fa82630b9e28341508237141217f61b68b428b9f14bc02683f504c60a842b082371b96282450e854b19ba2d0a174c8731a95098e0b88a390bfa28342988a1504b612fc66487390e6214bc67a87430e822814518825f04c601342b0855f0b92173c2868e1505d2056a70ac9bd014e25e408a811116350ba60268171137a029c4bc81f503ee2c5c0488b35110e245c11a811106ce3d6c0ac83c305e60ba405e84310931372e08c8e4b0d7a056a67ac25b097e05c451c8cc90e72025c0378cf50eee35f63b6876f0a06153c2c086a325d2195a67ac1711472285451685d504b612fc66487390a5e17f4506853119ea156c289850d0dc61cc43ab82910e1e26f405389790fda1fcc1908d7d03ea07dc6c891a9143a152c6df827111ca2cd444382f3017245ec4a58f29141136fe36482050ddd36464de80a712cd35f60b8870f142a17f45068a2d0baa096c25f8a3919921ce429785310ac21fb41908d0f0ab6144c05389790d82055c33e85a3036e218443587c310e2128c4af8a35142243c459a4d0f937a029c08a814b0d82168c4b3c9670f8533d65168a150baa096c25f8cc90e7214bc39887451e6a2812664c1710fae) (q (ReplayFast.packedGroup 6 0x2543a584bf016a02c44118def11120a3c20e82c8911305c451280b50162091410f82c4873f0974518820911120e7c25f806b2602041a444c171144a1fd63a58d18873f05c4512874b016a02c4668425d812a024c035809711d243dc3fa86631f460974083912501a220f41e7844d14222d54222867d090e128c4298a3884bb0e7c3fa8a01012e025404988e921ee052451483f30cea082405a80b3014e25e441e83cf0ce6113422c8a11166a137c444848704ba128c50683c3147204544dc8850873f082420187f5029228a404b8095012623a487b8a010cc63e8c30688250c12190c631839f0412283445b813b177a28e46e58d85107a284422c8d1516df1a3400248b78126025404b87f5140223a487b83f306b6024c04a80970cc63e8c41e83cf089a28441be88b7021e375424383c28feb082420d8171144a0e7c1048b6f048a252c0a480f70fea08a404b8095012623a487b80b3016205bc0948d3114192dbe04b8095012623a487b839f029228a41048171144a26f405a80b1014e2dbc06d80f71296106c16582c10e92096c13b8a2d142a28342ea835b07ce1fb41ca83c50782114c8d24b6f8412106c0a48a29041205c451280b5016602c40bc82cb0c721d2450e8a15145a14e42ea8ce70ab523a61cf84bf1bbd0e7e0a4820902e2289425f80b50162025403580210046148447486050c1a18e40838251104635cc1cf92e4927b040c32148e982e228940a480950126025c2a989e9127905261048171144a23a401085211b5e2dbc6678a31012e02540498171144a36bc87b84bf0e7e1c2411486050c1a190c06d81491a7a2832667c06b0c0a183431c810696df49a45b748e98412333c0b88a250e7e12fc5bd82090a5e36044a58a1511d228b42ea855b0a1218340688b429b0305c4512873f016a02c4122929c999f082404a8093012e4b546c890f7199e05c451292d5012e025404982091b2243dc6e585210042360421b843d041202d4059806b09be183420d81069b0305c451292d5012e025404982091b2243dc6e58521004201ac33186050c1a3e8c08386570c7236026e5c3cf14220df49584d9182e2289466e85211b5d33461288cd09b0b08240b88a25107a0f3c2268a091ae309446acc40f075134f61f38bea96df05c451280971a7a1834290894b0a9e2dba69ec171144a01ac69e863d0c0636bc0834d3d82e2289439f806b17ea2f2c21081069a3318f4210883499e30df441149b9937a029c3de87bb162d20be17b82f30539082641789b9012a024c04b883d0cc63e8c25f88230412308e0b88a25097e01b41be837b06de252c12a85210e16411c3844b93879e43da4dcc9b91726308c96a4b93812a024c04b893c93732e4c51c87d7012a12fc0b88a251046332c1ac882f1462281450683eb0e621ce439d852f145a28544dc85d519f2158414b83c503ae0f02665c21f051126e641e84bf1046332c50280a70cea26f44bc90370f5e11345c98a39097e024c04a80970cc63e8c411816d041328446f984530cb626e4504416d812a128c1be837b041221ac4a5816d1bc1332e6cf8c3514220dbc5044b93905e28145068839137a02d405980a712f2212c745883d0ce619d422688e9145a220467892c1162e2cd419f87f30d7234f2474c17111d22892417ca0502e2289425f8095105e332c514873d172614bc39a8d191bb20a2268cc171144a1cf425f872f0f5e34648628a2c972728144178ccb145205c451292ab140a28545c98f371401332e50a8b93140235646658a2c9ab305c45128a150c6e287429c80b7016a1d1c43f90c5102a28343d78d3b84ce1c7a417c171144a28144178bf5145234ec516874710fe20da69dca1517262804665c5d519f21fb419e833f0f5e26f405389790f621ecc51c8ef310ea4122417ca05172628040b88a25142a26f40538979105e1d1c39e8829145a28a42ea8cf90fda0cf419f87af0f621ecc7799049147120be6658875105d332e04a8413080e332c51684bf14720a545088d3b09a2132468c87af0f6228a410487309a7705c45128baf17f228a450e8cf58f6233fa665c1711c3228925c9c171144a18f45c98a2d0e8e2ede43f8fe6972718f40b88a25142a17545a0841f147220d439e8bb714512d0643a8fb482e305c496a426389520f5a0b8cccb02e228e45c9826314022d0443a8c7a9683332c5a080db04c628045c98d71143218ec50e8a150bc6328a674c5031e852d061318a011726332c20c8373168202cc058809302de05e4670c63b0285332e0b88a391726098c50086e3012a024c036809721ee332c43688410eee3ed420f8a19142a14547db8a051a763382665cb9302e228e443a8b9304c628040b88a39083e181a5a0cb411725308e4488ded18452e7e10b8256972705c451c8b9310e22e4c1318a0102e228e437184bf012a024c04b8a35173e1f9c3bc8ccb21ee33a41f084c9083610142688a0513fa28446a9820914521f5c77b4ce9973e28d43bc8171147202d40598ce9094639d426f4ce9812e02540498ccb21ee2e7c51a8779199f0f3c5084ccb973e28d43bc8263140205c451c80950126025c208883d0cc611347d18d8525752e7e5c98171173e28e265ec2e30edd2e7e43b8a2c972728c41318a01016a02cc5c98a35173e32f420887ea997b05c451c8097012a024c87b8ccf146a) (ReplayFast.packedGroup 6 0x95420e84de8293008c0378171144a029c05884bf012a01b404b8149162a1f9439e88310e0e104c6038254829305c451280b7016a36ca037c0a7016212fc037802309fe208c43a8149073a12fc3b94149812a01b41729131136901be0538171144a21d459680b100d601bc292814925aa34b412e86fd1722181c416860901a24c0a12ec171144a12fc1ce8706829321d40b88a25082630e466e88310c061c041d640a7816205c451284bf014e28240a485211bbd05264f68149073a28e40538a090162097442787af097e2c546ef425d812a024c04b867d0d060f2a061c47b1f25029e1c080a7146a05241ce825d018628b212eca3502e2289405b80b510fa205c3a48711142205b62358baa818728d40a48a39073a12fc04a806d01861ebc3d8876f1452211c2358a1105ca360438840c3946a05241ce8a3514721f9c423846b14222c843888a0d109e22240614149873a2e42053ca31016e02d40a4877704ba029c6c58a2c814f05243bb80b10a1212fc04b806f0baa156c29780a70f5e1dbc3b68b150b024ba40b68a290a722efc50e416d82e2289425f809500da2d0c59e872f044644c44488fed0e7e05b2053c5d5016214240a4855b0ac61e043bf80a712f220ec33a866f21ea22a444a8b350fe2238447e88bf11361e1c1a083f120760a641c9839b06c203ba3c3c52f02e2289425f833d062a281402783f30f0e28a439f8b7a8f0f05c44de89790a661c6c40d86cd047a220c32ac0dd072d09760a489bd014e25e451c867504ba28b42ea877f0f02473c6678cc50d1e22c4146d1371b2509765188a3902921ddc1c080b102e2289425f80b7016a02cc04a8093012e09740448a1111d21ebc3c38851109e36c440b8e05090e19f47d1866f0e02139432b8a191bd22d943298655033214841468227129523a61c08a39011228440a48777016205c451280b7016a01bc408873b162a14946118bdc8f0f05243bb80b102e2289425f80950126025c3d787f910a2213c6d884870cfa3e8c329865709fe4bfc9598443089a1c1c6f482291c22283212eca3902921ddc0588171144a12fc05b80b5012a024c04b874910221ebc4278db10cfa3e8c329865709fe4ad2061c4bf012a025c51c87e50ede4bfc3b640b1816205c451284bf073a1c12058c171144a12fc0588a1d018628c439e8a290a7209741ce870b0f0e186c2f18a190c1a0e8c4114787812a024c04b867d0cfe0f2e95d8fa284bb030c5188171144a12fc1e58171144a1d2c47440c3816228740b88a25097e0254049806d012e209412e873f12c21bfc5008a390d12030c31f8643167e43dc12a8089003e284494187871b692cfe081860c940305c451284bf012a01b43eb876f13c2085c6e182e492c305c451284bf079509760b88a25097e09741e5c70b073b05c459f8a2484bb0f2c4128755145202c450e8171144a094415582bb12c209741ce8a3884bb025c04a809321ee0f9c50680b5016601b40358d33095226e412e49618162287451483cb012e02540498171144a20943aa825121ee0aec1558229140228e44b08a0d137228445c38cbb146926e61ba84b307ad258604b8095012643dc05a80b31c2211344b08a35170e284425184de92c305c47c98a24879702c450e8a290a7205c451284bf0fce1d241e58a05137228341f58a010e1608a413389bd12f21c7438f881910361b3483e90630f8246cc4b049b9879605c45128749097e33844dc4a0182e228941cec6891b3504363448622816305c451284bf021a28b43a387490e7628c450283cb01620f841f883f507d628245008a0d06da04c468a870b042a4a1a058c10d145a0f2c0b88a250e7628a43a48a05097e02545c68a090e16092c1458ce71a2a28341338171144a02c408783c506b22f72058c171144a12fc1e5870b016602c441183a3073a05ba68ac36d02620ffc1ed4ce782e2289425f83cb0e1608a4500804d0542099c5068ce1897e35ca5c6c10d145a0f2c0b88a250e922e32643c131080a3e2a5c6c38102e2289425f89b98e1623a669692d4820f007c08343cb82e24b1a086c61102e2289404a8093012e23a4518874b24d2281450c8b8d21ee26e41e58097012a024c87b835b076605c4512810d167f1ddc0a492a6821b025c04a809321ee28640b88a25097e01b459f870b003e08a46a28a01083e04321e5c61107952e369348a19171a321a668c36d1c8232e400f92868797281404b8095012643dc4dc8a0d1ad203a40268159021e361c20388cb079628424dcc3e325dd23a64dc877711d228d43c0877f0baa23a451a87e702e2289425f80b501660254036870b19a228e4670876f042e0b942518bdd086a0dbc26f82bb13c1338625f8171144a1c2c1148825016a02cc04a809300da01ac04b87d70eaa4b2c12890f70c0e216c26f844d090a38446f48a0c99a312fc04a8093012e333c33e8683256e3e8a667d1cf137a029c4bc86750d82213c59a923b22ad23a63f38171144a025404b883917223e4c474847b08d61f94508873f0e2126e62ea81490fda28d43d788e982e2289425f809500da1e543b78f930e16085c23582e48293052469f48b78e8e2e92444c171144a02d4058873f19650e7e07483e50729097624284de821b01ac08680b30162024c9668ce102dd0826290860c829305c4512825d14620e7c10481490c1a)))) (q (q (ReplayFast.packedGroup 6 0x122955c13925554c862ff83df1c2e4aac95b9319008917fe25d85fe96231b44588531f8dba1ce43e787d100354c7609c84a707bd4c0e2a684a7094a4c0a98dc04d1d894c662a58738a62f100c93c5315893a1112989c27f08061d0c9875311826e4ada987cb3d257d4c360e08200a617006400e8970a61307b497f53078b8607bc19b801aa6034c041ed5305894e02cc1b683fb094a32ec1ed530380364b9a980c73925ff1f6c3ec8cbaa5fb1f3c3e88cbaa5ef237c45252ef8f9a21dc43352ed8afe3be2974c36d07fa3962973c54b0a9a006402452e5850a1b7400d87e11cf14b8600e80190036273296ec36d07fa49e296ad06102921c8c31a52cd850e41bc31a52cb8ada17142cb8506a58f11e410052c58d564aee3ee886aa5730db41fe8c22a56f1b7436d80449c833904084807704ad4ad61fa804d05414ace1828356a56316cc2a752ad84960eb2955c7e10fc632ea953cf670c694a76259886aa52b2a845468acb12f6297a945c37306e225c2941c32706ad08963b8876d044a0b92940c405119549fe2568862a4fb38e443187d3197549ee07f83aaa4f309fc1ed526788f211dc03e52659c6a49a40e2859b00f9498e32b8653032249762bb807ca42f0c0c3034b2b88e62212217c433085e0da41b5845708aa2caa8afc24307513f8e3988fe30e6919a6334915f0d2f1edc34b884ea2bf367c8af4669981a367c42984290d3219a458b51d18fbe006a16fc2df003546ee4388f64a36b1ac443551ad890e2f9a8d2c49f003546763318adea33711a4233807ca30f11d4239807ca30b12cc4dc886b07be102478e518385c6089a8bcc49d07ad32de4288429196d45a65938846a2af10fc73d51538f921f2c00c406b80d64a2a8a0c06b24f544c60359280a1e701ac93250e380d649f2009c06b002512060358480a1bf01ac8bc47a980d61ea285dc06b2175429603590a49ca301ac728506f80d641ba7cac06b1f292d9e0358b669ea701ac7a94f6580d63d927a5c06b1e953d260358f489e7f01ac79f401b80d6006a00cc06b00310076035801c9ecf01ac7b347a380d61e8a734c06b1cd1228e03588a28f4f01ac3d34ca980d632a25dcc06b17712df60358b7c96e701ac5b94b7780d62dda02ac06b00a92dae0358b6a80fb01ac03e4b3b80d62cea593c06b164d42fe2f385e9163941ae11c8b8105f60e4a830c06b0162006400e801b009247da82ec30b04b1412603580550581411e2049000a02f01ac00e90dea01f03741ca4e2f80d61a9c3548e2e9ff3166c3064fed80d609448d187090b3649ea7f3cce310360f127efc06b24fd3f26187830d07613e1607f84111e313d8e36d86dd12a13d460358b270edd3d3e035801d21c52cf603583db0e6a2cf43984f45819a04ea26bc1ef09ad3cd629b85c90ac13cae41087351e360cd41444f09881e095a782c7df23b13be63b9876d06620b92765c06b0036006400e894e9d071db474187709d7b22ec4614ebb80d61f1c79f877110c63a0e3708e7b865e0b9206fc0df08222922731c06b10f63d920d3c41d10fe069a70cc5b90a0616020bec7450e61038659a888701c205f40654e17826e0f7a702c2451ea137ce1be837b12d537be04f80a30a9e37b6010813c9bc31f8c4354ce183ca33826efc6c51631375619b832f0edd372e39d87309b6b14542ad4db3832211222ccc5910b321db26d0c3ed14e117362e687ec9b37099c135823a9b331744289855a9b271f4c4304d918a5e1e1a6c5c5bb0ed904d609a80988b6316c483b4d87891a0d8c1e44d85852a29ca6c0d193150135a60f783d89a7f09ec6554d3d8afe153a699ca7306c629c2698caab154e296c47f8aa89a5b2a9c11b8a5a99cf2aac3bc8aa699c3034c0cd4cdd9576333e28a8dba997701ac00c9178990b1b143764c438b821db22eec6530b6216442ee4c2b8a56194a611c27b07ad2efe25c91ba97571aac60c4b8d8bc632fa5bdc06b0036007400c89c0967b07ac5b54a39845230ca51ac335016301ac0584a3180d61ab47b3801b003248e4023804507bd28b61b18c8494530e045084a258522130a4c6c3ef131902261c08088943b0de47824a1980d606f403e4a1588b64972508c291052926160168984941b01048d64a0987020a52044c84b0111281601f900e940302ac6cc49ed8a023be24dec8211e1126d64d39016934b1e846d049798b863d124b0c7d124c5252e0578c2a91d301048c248918dba3d3a444c6e125051e1e3eb8b3c8e6f100c879471186ea4672108c2ef04211bee36a8fde8c0f0cb47f644bf8b724b9a21dc6fb0e6d0f2e1119130873b085c795426381a6461a12ec06b0036006400e896280e7034c0394171895221c468f414980d6006400e801b1d8502de535827f15f502d607b80d8816701ac62140b1803639ea053cad1161624ec56f4097a12e0e5a035c06b142902561b183c481270db41fd826280df12347b6406d803e092c720406b873a029c0b88a25016e02d403587471c2d01ae058806f097e0254036809700d61f9496a876f0446252c1be82e480d702c40378171144a029c25f873d0e0e208c6c180b501660254049806d00d63374448821904aa252c20e837d090a2692058c06f02e2289405380b1097e02d4059809500da025c01184ff073a052496a887f162a1dcc3f282e522621cf41b7843b0e0e) (ReplayFast.packedGroup 6 0x217491b544590ee218aa21ce530131510686a852700f201ec43b8ebaa87f2b7c57e8e37997e2b02699ce371a650a061ec83d7008a0a0465d543d891a2a32a1dc1e9276550e614383dea86f2abc2468a9aa86b0d8c2468e5716423f9482590fd0852115c747803d166d50ce11b8a84a8630d34409542f8032066aa16c4130755508e8c794230c6150ae3a38526a7d3140427f87731baa2c5421f865d03de4fa2a14ca9307ce29f2a13c2db0ee550963a48526a8471a8465d542190460df41bd8eeea83f1bdc41153a5953a2a1c1ad93a4a83b098c31953e390421b849f1541b8f8e1dbaa0cc6a30c594fbe1b793eea82f0a54a0aca8914b629cc5548aa30b9629029e9d3d315c1504e2e187e4a823010c160540f852a3b2aa06c8751871502e6088018a8131bdc597873f16861f5c9dd8ccb0e71501e1f58b4ea80b208c79483730131500e43d8fe8a8030a5455853ff95a2178c56f53fd95422b4c0448a76968f02845a353fb87fa4f229fccaa3023229029fbd26726c94e5e1b69396a7eb089c04d53f390e23fa29f8c3ff27914fa62e1801ca7870db49e153e381b20262983d2670755434e13f8738968f028c25e485f90f631f242ec487260e21749f186f71baa434c29093ad10be4fa49f2809d1b75217e9f4885f168e1dba9f4c657087a2f72869d3f103de21749f186f71baa434c983848727b64fa29f8d3db0ca54fbe7ef83aea7c7434c42e93ed27c64c1c9d6848721aa4fa661285c3003a36ea9f1c85d066e435461253b9a6fe2c12869c4a310b930963b8843f0cb5217661290d30a424c1c9d686f71baa1424380852327c625e4243885d1b7700649f3485da1a64eb461286f71baa4c1c28487010a42148c9f18979003225b402480b310ba217c35187870ede27349dc825d05ca14e417e88131b7600929f1cdd5090e195c3298f6b02f6066c2be894f00ee06fc73d88470ede27049f484bd27c631dc87b53e99ed625b402280470092194c2be8bbd0f0e1f1c4e6825d1b7a0092869cc250dee375498390d303de25e400e8e82a1a7309437b9307115a3a0a7b5ce9b00313a0e9ed93e90a4930967b593ad27da309401080190b863a0a612d307275a435432d819b00f201dc6128ef89d07434c7418526a7db43543294f6b866e434c7b553b195e62c2458393b115f54fae3788aa71526365c57b4e8380f63a0a9f4c07b1df13dae19b8f6b1d054f9e5f98970a7cb00642dd8cc09ab7499c1b98d5aa7c70db41fd801307514f8631a862d0c76098a9efc5e10b894f765568b09144a29aa9ecd3d9155d4f6e2c984ff0a4940ce8198b0aa7b3289453651c1951e470453053d7a4ce0eba9eac31100f94f4e551808914f142be857897ea7a34e4c5518d1d14814f3e33789c8a79b4a7c3048f4501fa4f2e9918630a7930db41d653c79a5a29ca9e2ca9d07ce2a1a9e1c3fb13e94f0643f8bb2a77f1a8400e80191ddd4ef665d81370a8e01229ddc4fd0a9d4ee62cb85daa76f006401253b586da32629d9c0cf273d4ec68c98b00a757091c1885307a60e4eb49d5801aa75f18942a753ad83de079c32b53ab8dc2375216ec2dd044d4ea625a84b700354e9e429885126fa1ec49c053a594de2c2454383f114de2bfc5a78a9ca60f1b842be876d260e194a9d0d3a127470a5455753a1852a2ac45538aa923262aaa9cfc1bd033548fe2dd923e99ef2b8457f8cf7158531de1ae8c76a73b2be455e8b9b15b537666ec8738a7372b342f18adaa7332ee44235397a4ce4e561fd83a8a7272a8c2f18aa0a72319bc564538f882246c29c6cfcd16154e2e3378acaa713105c8af538795ea2bf45368d5115094e16585868915bd4e0e3448ad6a7031a2456c537f94de2bdc57f88ff150d4df6582868915b54dee57c853915794de63448adca6ef0d3c18853758dba208a9b9c59311112ca659487b10db2258a8c5c36f224940ae8c5881f092640aa9b8cb1d078100ce0198954a6df01f42bb8f3e9b673f7c6d9536d83d60794225414383ca034c0a1536b80f201ec24253698a5e14e46b68afea6cf12242458b16a6cb094420783b09a431b44318862f0b7e3482985c01b26154d8e3bc86eea6c30d543a182c8a453138491484e4a4170dbc905527b80fa499c93d535f832e195a9aec36b103d4d6e411837106e601229acc82107594d5e368872f0e721cfc14453558da21cfc9a9c24516e94d461b9837126454d3e3f68c899912156a9a6c639253d4d2e12683b0a69318b4317854d025e32ea9a3c89b009d4d1608191e2a6871ce48fb86d10ead3efe368873f0e6105fe0bf8fbea6830ccc144533d8d5a4cf299fc12b01b14cf635580b08f1701a44ad878aa6770de41bb83a0a67319d461a9036a643230404c52e594a63cdc58150dfa1be1ab43558cc910ba21649558a3110420522955c6ad0d564aac14392e510420ddc9918738a5cb0a1c1ef93210c562242955c37900320a1c70b50dfa556437c64d52ab803e37ac95584b909764b9a955cdeb06f221ac3968e16a1bf437c43592ab1caa4c8c31a50df897212ec42d92e525ce437c04e86db26560f4c39c50dfa1be4b5299bc37701314cd6098840507b902963ea80a4a66712e425d801c9ecf04c480984091ece4cc613d83dca65f18340b18604a65b1024994532b803a151c953532989764c9e09683dca64b15fc3b653238a96)) (q (ReplayFast.packedGroup 6 0x2ac45558a890baa4ce48618675258240ec3bf90b2a043027ca218eff2042195a9ead44303161da49ea5247a7b63a0ca53876d28a2039c44084e503c6077432c42bf97364b6c0728df90dee21742848755291e0a4429192410aa251cc44082bf10460d64a6686570cfa1adca68837301aa006464b83130692080427081a507c2191c92387af0ede2f848509485059a2ac45858a8708a65172a68c67d052253141bf945500361ebc1899246a99f2c8454c5247909e28dc4db8ab1160a2c2c56185d5248e1fc2a66c1bb1be10afe40582bf09c9531679494c5251551ce920809f28e61f9444086570ede208c0f1822305ca0d3c27254cb82021822920c57d2481532616a83470621515e1b183eb28ad53164a789c5091a4f9a9fac2df27e94b6e0728b9b1bf21bdc42e94c50eaa523c20185231102202c2708349069e01f445781fb22924b6aa63c045008e132aa62cb9b1bf21bdc39f8d29194153063448aa2a97351cc9d9500f86da0ff41d440e5973637e437b8509089a52e4072873f165e403c2919267052a4e8c9ee898f13a6283c54f8a5b14e62ac45558a890baa384441e82330cea40ec74592c10b1e42ca807d3db1442529a7a6c30709090396a5c8b9b1bf21c0437b85090eaa523c29194c10cfa3d3433e9267089a191c85094c90c1203943b782cd060201f40d2900f290a26dc9e2945ca97f365c54b545d9a662ac45828b0b150e2a74a2e94bf017a0e52807d4c71a66213c5f094c515622c145858a9d28ba02f4a5f40e58cfa34cc32387af1e5e170ca5e86390fca28d402a831306920b041f0884f17c253145588b0516162a1c54e8a55223a03945c3900f11da433ca5f54c99a66113406d81c5090a0c043b787af298a531e42793c4a98b213c1ca8a86a983194c32b857d28e6530441154c3909e2bfc570913d1585523e9ed85251d061db43b9948d00f2007ca4780a10fc953060df8df0a97b0284a3994bb8d4a195aa5ccb9b1bf21bdc42e94b90e7e3284933836d07f6164c1eb87290ed932866508822a97337e437b885d0eaa208ca5bc3772979328665094ad86ee0de44a7808912d54fd63b78a3527ea1f92a35ca3507b9511e218939d8856447e0ea8184a2032b6468e8a4c973737e49f98b9a9f371fc417a87ec97db10c47cd842c978319bc5504b9b97da1aa432b81950132062c880859300fa21746fc944728861da43d781e502f63a8405087010dee1b8c284882310ca501499b87550aa22ef4148835904060b9ca35834f00960c442268b9b273a2f049ce909f298220fc218842d06360b3c47888ed11be08f4708911ea88f1aa4a234f0f8032063ca37807c9beb00944e6896d1b7a258a5f6d4b7295a2c946fc85230e021bdc42e85090c8e208c1ac94b929761a8c42c93bb28aa1db43b794650ca20b343aa94bd1bea02e4068837300323c3c304946f064a190c03e841b034a07fc16081c7009611349ce8bed17372bf456f8b9b15812fb65f68bc197822afa5f6d0a1107e5304a5f8bed130d53065e08a9ea97f367c41e84310856163c2458895212520fe5458a8f0baa20fa6fac0470136010c1bf82e5069e37d2a5ecd7306f2100c77a54bb964a195c4358ea12766035c51a87df0eaa006c65d93f709960dfaa5ccd1f10ca218c33e86a30f5e1f7c00c801b25c2097489e896ca96f1f1c42e9444915f06fc45754b58562137a41fca8b107e2a52a59c01b29634f3c5bd4e25838a3892a57c077031e026c17254ad9bf21bdc59294a6a95703a430054a98cde2b12a53d3db1d06523400d54a589c2139420d8e7ea9474bdc11d54a1836e1802a4fc363153152760a488911d85526e08e8a0ca9334354a25549795c22b4c54e91e914a94f469e88a88a92b03340225493a8ca1adaa48c40f0759523e0cd82df0b861962a27d48d0aee51543b782d5289d52363b683310ee5522e1f383f3147d5226553946796422a4a6fccdf928ce1d3a9f1c09f00fa0b9407d93e30edd521e1118822a90b520c3d88a971b2e2aaaa41caa91b2e2a52019c01916f6097400d803326154b6e00d92daa9031dc4a3fc0a305c951f61e78a82a8f72a5c54083e7072951e600c8b7b04ba006c4aa802528ef1de46424c1795be2b445428c1714a551d61208226a8e7027c3f29442a8e3027c3f2546f8fbe0b543b7546d832a0262a35c34f0446090410f831109a20b0299bc379266d51a63bc83cea8cf2cbc36c90d50a4e4fb43b6865b00f21f6c0f4942ea8cb3a8436c8b2f1a3e1aa442c87870ede0cb40a454638fc609f439c5461849a0ea2a2fca9323262a5aa20c37126e937e68ff8df921aa28829f5c10501fa499c03e93ab013137e6a20885d0a125124a12874306aa01e403d85930a524fb432d944b0cfa05ec79e80d30c12007c8a98ef90ee21b0c6fc82cd0c0e0b9405183130d6e18e402a93eb045200b416083e1081e34cc850945d10a650dca2f89d3154e29cc5548a892332001487a904b1161517e6cb843108a629c2a2ecab116162a1ca2dc4530861516631880cd1ddd417e304944b0afa5154a2782d505fe0064985825d1d9625444df8295272e4a7c4e28f5d20bd515e2468b4ea8ab1b8416f876ea8a70dcc06c54518dc20b643b9544383160654a21807ca89f01f417280fb013551363188823026e1b84022544b8ca650ec32d5449a1aa1d4c3e28d36a88f) (q (ReplayFast.packedGroup 6 0x498a15dc27707ae0aec11354318faa21dca185491808a011c1f083e707ba27129b5c0e510ba2cbc0ba936b06f60b8c00d819708955206072926308e6211a9b5d45126d6039436c90d527da33043b6867d28cb324c4b85451965e2174a3287d71d0a153a9b5c0e526d64fbe1bd8bdca6d703940ba86d91bd24dac39d93ef0cfa2f74a19c37d004a25c4a04cb29109d4fbe07281750db237a49b58b5524c60124022897105b61dbc3d7863519fe27329b5c85d0fae3a14a0442dd8b7e170c39c42838dba0b74141801aa30b50cc53648aba8a22b32295c52b01ca0dbc42e918526d622ac3018637104e20b486a852727da0eb44118cc1144201ec10d825712da026c4aa809d139a3c8c3a2825d10c64dce29c87af18a122ae072836f168614ac30480fd253e03948c2936b06de217486a93ed0cb64fbc45593731e4522ae35085511156098c31853ef8cfa182407e929f06de4f8c35388ab111225b44b18969139a27149e6c5391c954616072852b06de14248c28603279a43546608b4327dd51261b78465271d4fbe3a9836f111225544b186c50de208a4a4853cd8e02148c9f7518581ca46149b593cd0e8651229e6c52b0c122174072918526d603f49f690d514421d5c9748889009202749e69492a6d70dbca0f51858a56182407e8105253e03941b7885d290253449b585931442194c3a9867d26e625a48c294e39dde3c8a8c2c963013a026c4b6804727c61f1c9708e4f023246144e2537381ca14ac42e8609020a4dcc9b5c36f26d55346a40836f0dee1c042918f531fbe2212a40c74f06de148c9b5cfdf110a01f2295c52b0a514abe04d809d013251e28e8cd49166d22ae60a840111560a0216ec2dd003514ae38080e510ba14ac660852500f20dbc2329189255d3cf63e3936e9b071db4a4687e4994310e43b9452b86de164c2958fdf0e02110c6bc93ef05b62862072c0e51b063284072885d29a23cf43a0874521aa149c03c807b23a24daca6e88270c7a20b427084e306ae027c10051d1a1aa149c03c8df10e8a5374301882d26ea27d279ec0e529a232848e894812856435403c807b29ba18dc329865b14423cf435b801f01461f24a6f4f2d81463cb2a53c363294d520607294d11942474486a852700f201eca4054e182be137aa40d4dd0c6e194c32d8a211e5e3cf435b801f2901537e1728770a9bb512c30454db8136027404c8032a9b3464c55354d7850e0f5aa6ad495250d53466508528a9732abc57e8b03202a2a6aa47c089150229fc80a8a70a82f50049e98295153e296c5548aab151214e413392258f621c7a650d48f0a4603943a5873d0e8e1bdc8e89225194252e431e8637282d52e66508609248252e432b867d0aa25344a5e945928aa1ebc4279400a9a34904a5c865700ae1adc0f181ed282e05de20f8176a44b523c29180e50e961c048e884131ab64e5c93383b10752040c1ac928b244a0dc44a78951139a27144b4848d294f0fa45a84d7ba91a49046bd548f81ca1cf43a386f7291e474642e80e5294e4744a684d319a6229caa69c7651045534686a852727da01e432d86a90d4e512ca1786090fbe209c43154c386da10049e48823043627d28e8c0e5294e217437b87010a46208c43a886510c61aa435394d129862ecc30480d123a20dfaa68cc390826499c30183b0a98b0ddc1bc8024a987209c416886510c61aa435387df25b6006400d837ea94f14a4072885d0dee21d443286a90d4e529aa54d44f159551cea548adea8a319bc581544f8cde2bf26f8c65b144237c2a0cc7b5116150566ad93d706e226fa9f1d4191d0a17042a853d595fa2b7c5818dbd158137e60968cba81cb37e407288470dee4e6423e85931df24de6a438772a6774cec4115343940a1c7296dc0b119760f7282fc5bf0aa140861e78a7e9f772aac0448a8081a7034c0224e8397822aba455c1ed11552e6e9bc8b089157079432c480b9f762b4a15fd485109d03965cd8df90e021bdc28480e50e761d2415f852324823a0c40592db0ede5154810865724821adc308867d25b651543b785f70c8e417c31c882306b24d0c14a837f131e274c5078aad153e296c5548ab115123b2c52080b91eea213c7458313225a005481588ab1b4d4d0e6ad94c4a5b71f2c8a9923900360974765930b1e9e515c4df480b9d0637e437b82bf0a462e6c072873b0e921c0442e809f03924b6c3b794430cae078c35281ed104650141ac83cb04460a54405809927c6263c4e98a0f14b62abc5548ab1282a2a241f082e7028a2d3c24986750ce642ca96dca21248215443d787fd0ff24b6c32b867d0d4a530a96dc1e503ba4f54273926708460a5464b8ab1248f33fc5514e839bf21bdc15f92410a462e6c07287490e023a0c9cb8295248e3b2ca2a88c10135491e3e591531d963d3c51490f6a04352bc7a982d5285d3a0e6fc86f7266e208a15fcdf901ca1bdc9ed8e830eda1dcc3e48a2105bd03965cd8df90e021bdc42e80e525b60afc39f8b2f248e148c81088230e7e2cbca3993dd1eea53443b7945502920cb4a28944f2686195c9d78608a9a31f6c39392391d9628b498554739ab63ca4945935b293a253c4e2945d8f5e2c82a28d4af00fa5324a1750219bf21bdc5cd80e525b60afc39f8b2f10ba491c29185090392220481087af280a4e8c14a898f13a6283c54f8a5b14e6) (ReplayFast.packedGroup 6 0x23a647490eb852a2aa2474c8e9052a43aaa81c3f107ea28f2875c6d31b9e29cc52d8a9f141e274c1d9884f10a219f424390eb148204c431a84bf291a321a875c68d03b60fc40268c3d1453099487548e9945223a45544a298da6373c5908a59145229c2474cd331eea2f8436989d3141e296c5398a8904ce2d3c1e2849311d2373e3d78dce91d3213c38d8dd10e3e23a4365888701762d765ae839683a307440ad55019432195aa7fca5b07d62a22a7cc6fd01c9539e8cd93149b7724742244c01980242ec3cc87970322466c931865b0ec615f42bf942b08924844243849f06f636ea98ac37526295346560866f15654f969f28b5486731f541a68338a8cb1a9c6c95433958214e456f53e7887a15e432e504f813a026404d896b25b6534268dc37d1a3530063698c01209e48fc6c1857f27ce121c6ea81ef003636ea9f3d23f1b0615fc32885771b1a5194a19504f81ca300482786d316aa4f9c1249262a7cf03949b7809d01361f949d2c76f05b6498a9b7c57f0a0e1db42e08d82a6bf25aca6394d0980303943a48c011b861b4ca7994fd2616065c9b78d8d26bd4dbe24384b127494d7e3858eab93c2539c12a4c01a6be1b4c3a480e518020dbc385825304963aac26b846f1fbe4dbc2bb87fb0b393aae33e86d329fa53cc00e801927ce121c755819108de35e293dc41124f530063698c2d0ede1ebc60050178032405a9afcdc30da653f4a79874901ca53e4369870b13c22cc43b787af10a2121c9af89e104ba006c00c92e104aa25444b6853906161c7c221826724eb0dd493a54fd8f96337aa7cc74901ca1b4ca7c870aa9f718d40978644a9f353cc4f0876f0ee61ebc3e5857710a2121ca7a8197285553de25f8634a9eb007465d906ca9e715f43e4876c927b181449e860ca9e31ef445854ef916223d41a154ed84560d7c1308212a9d715e400e54e9985226d2a73c30b088d53969338310a9a700740cb865ca9271f1c58a548186a6466c18854798e7a14b2a28c7470a5950ae8cd8446a84b139441484dea8470cc41968738a7eb059c26f5377955e2b7c54d8ad106c6493a709ce1315094dae35086a500394b6631b94229c272b445368af5131a294a707c66f151935461b784650826335e221832509c132861aa840309bd0396072850109fe0a0a5b2ca8d19ae291242eca77046e297a2e4d4630ead14ae08c82e888e709ec19c428394424904a46801c844f21cc71c40e5844e039442e85c908e62d54329865724c652045b2819708720c2c14194d310d50a0e2c9942b0afa039429586e105064fd2295c593285615f404d936b0ede1bdc96c44738b92089c072885d29ca14ac23a8473108201f443688270b263304a71452b90ba0394a72852b0b92384c42e80e529ca35447078cc119424b6636c94da9c1f43546a8c85d01ca539411386f70e7a490496c8bdc8b93089c072885d1d2617244238d5116aa194c931809b013a0b6c6378e0f26d71f9439e90d49aa3172442e80e51d263544709d4510d46524c4b189cd1c260092957c4410ee5384e2848dbd12d935462e4885d01ca3a4c6a890d51982196ca6d86d91beb384c3b94d518b9221740728e93044e1bdc39e92411af64f6c328844506fa42a404c86b68b9321740728e930a57089c3a380e521aa33044aa874d12a21d044b185090a5635444b54227a6d6039442e850926ee089ca7285c91bea4abc6fd8cc10cb6288404d809d08721dc43f28859108251e2957c5091942164c8c394e528ca524c9574df5a6d6089c2e4885d01ca4ddca7285091bea37ec4238cc1255d37d69b582270b922174072937729ca14249208df51982360c3b6885910924aba6fad36b044e172442e80e526ee53942848651108e11141be92ae8b932174072937729ca19f42e48df5284a164c660865b08721dc43d787c7109e25c2a72c8890ca23632a68ce11138937ee41086511bf5172611393770cfa4dac072852b10ba14247498df5284a01e403d85830b2633045108847137e25ac02380451232250404d896312da27044aa809d29221b1437687851d5620841ef89c51e7a25c435192e10a72393c85c8c4b0ab617245af4f3d86b6250448c8039000a352482588b10cea3312755cf3d26de324c9854e9386f63a4a6fad36b0ea6089e9bb936b01ca217428486f70e0249047558749044e32842c98ca10ca236346fa9465994219446c692410cfa4b6422582db05c201f40e2946529a24f92a32c963004a35bc4b852d986fa10d404d92d8844f089ca198df58d46524c6fa54338cfa360c328943308893aae38086f726ee4dac072852b10ba539c7c994e528ca089e1bd82e31d56089aa32d24129d2154433e94650ca24f6c222837d06ea37cc4df8045007224644a0896312a225c44b689c1138a4f9c13384950926213c3dd88b11e46325c4b490f504664ad2a32ccc128ca1db2a74c67d0f8e1aa435194930eda51544e6896312a225b4328853900be27146718819197d539e37b937701ca2174a7294e7194219446c6867d17ba0df421a897119261dba650cca10cb5539e37b924101ca1f1c35494930ede515404d83cb17b953969b587549b1b0dec6c654d183da0362a49c6a906fa066486693e4a6ef4fb4072926305b61c04a68949326ed5346072926305b61bdc3b7870126d6534418887fd0ea95346072949388ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19d48a98dc514fa0f3c33990849b8b2a9c4f38a23134601ec1738673273e43fc6e25153857655026afc6df0afe141c6af8f3e85ab19f4a4082d501ca54b432b91532726033c30653938cae22b41a8807700f603940cd95472886079c0ee82410ff2139c20d91ef0c19454e329857d0cae22b41a8807700f64e7c3e587690c1a4faca174f6b931e274c507953d15510b5603b94810cfa0b549c286570ca63384a7b42d5aa5a22b403b94e528ea551c32b865302f633840ca84bf22a63dac16a876f0e6e1b0c699881f0c6a4e4c337938b142e265c7488a8d2a2650d2a3ac6e105b2394ca7987af0f96006c7418b211c1e4cdc13b9474a9cb22b4a96835100f60934aa48657032a3dac16a94e4aa934f3c23b8240aa8f02640cd86568483090416c8310aa8b1b7c2bf8302aa430dcca90553f8086011c20782c0a90319f4a40879324c5377e57e8ac11bbe2b42a40c67d057654eca408b550cae194ca9f8954aa8715dc4445541a7222bd2a40c67d2a7654b4a408b550cae194c4b1953f832e15f4a9b54818cfa498c16d807b290219f493182db05ce54eca9f84671a3554fe01c891912822704346868f2a2654f633a91d0aa771b7c2bf94f329fa534aa9cc1910cb936ce1b78db300f952061209480aa6f1b84a7e801aaa6b11b41a882db049a0c426ddc36f1fbe36ea992cf49137e1b7c992553383320df45aa8c1308961a9417080189e931b841bd8f489a0f01a459a89391a0d54c63dd853f0e31341e58b85d71a0d54be1b683fb07ad54b615d8752aa57542403e5529a46a29ca9cfc657115a30043069443273d549e00c8f4e8b43168438c55258902211aa91c0051fae214a49ac9350bad548606783aeaa3f3f7c1b7951d888a110c0c89516a0c7418c4288317063e0a724f2c6df13c9546e13287bd25f554662c786ecaa2f0b6c03e55138f06162c6425511808200fc38e55018aee1672a6ac069166a24e458b85d7299f48ec3604d478a12351c07254b785fe2e7aa42c5170f061bb290ac5a90c2613dc2a04ffb924214627afd30507b1300607e860c86170c2c7c942bba9f20aec3ca86d30e1630047af8245049e3abc77c4f5fa9f20aec3ca86d30e16030c3ca86d313c21dcc757c57727310c2e18587950da6092c24085771df123a61f0904f1eb91a6e5558b21152d0aeea7c8eaf290a1a6c60088e905762a1c7578b0b0da62ac4a7c83cf0eee4dbc7fd4eaf85762c2c6008ab129f252143698eaf04a2103c38590a50f2e4a2c9fb857f28953abe5848a87278a4b8a4cac67924290aeea7c89951ebe0aec34dc36d29a90aee34d8f5f15f653e44748b0718022ab458087b1132a2a0c20182bb15ba28bc4f989af10a200d487d83cf0da61ddc3c0877f0e162cd4122824f034a497477c42bb932a3d7c36983b30d362bec4748b010f623004428884f090e19f450e88ad296e3abc15d94c69ebf2654600869b155a022454183fb132a1a6c4748c01155a0224541836d0da653e48a0936f252e094c1258ef9137e15dc03e80f91ebd265634d8afb11d22c043d88c01299e2ab234dc69b132a0db4a7c948529ab0ff4852c2510da64294385548591d21d529afc12900894a5e1b6870b075a1b5436b94d4a2831bfc3cb9140a09f03fc1d8502f8d961c624cac69b180223a4a7c875504a240fc369870b0f2e40bc4ca9484a05f213c4cac67d2a024fda34dcc0111d21d549af951107660a4436994f92a26265434d89f714662bf45608b0315be1ec401a9296932b21444ca835d20f51a6ea7c8c0111d21d549af95112a260ecc36984870d36213c83d840306ba114c1e792e30eee0fcc9b7870b045209141558399209e0f7406d8129021e18345238e2b14891a6e24382910da619f442688ad0d36114c1e792e30eee0f8438586530cae08a4122824f0aee40bc827469b940e272c53f8a750d3629e2a89c6d310460d644ca8487296e15fc28386530c561cdc9b552e3879e4b8c5c355118da62aac55487b1109e19f4411837706f222b44a7535f91d21d5460094f926be544234dc69b252d4d7e69986d3132a121ca1b848d152e2a5453887b108a60f3c42787770cfa4dbc38586530cae08a4122824f0aee4d7c817c18f00f92656428907b205e114c1e78777132954466008d332a222a226d4c5391b522ce2a88c8e9180229cc1f38aa915561ec4427867d0da653e4a888aa12a261c2c81f87970cae545650c860caa2708a404b55119802543e3378aaeaa1b29d41f38a8a9d2329dc1f38a8c91d33004a7c86d30f1a23a4748870b04a6092c77c857f2516208a8b0c04d14a93a465858ab10e921e3436994f9150e0d74229870b161229bc54383f11d2123a63c686d3180253e4474870b04a6092c77c857f22c236dc4df5161a9f223a43c686d30e16094c600824b0e924584a85c6d31ae5458677c857f22c25414a8594571b6e2542a85cdb712c55426082860caa0f063c32b55059b6e27128b0cdb7129d23a6600874911d24f726f1c1b722c126562158851059a378a474cc010f1a1d24a7c88e883a307640e848e991d20a544ca52978a722144601871f091e124436692969b9f114c1ae842a932b1b4c4e98a0f153e2aa452d8aa32a0a0ecc6e780350a722ce4428884f0e3e07644ca5505806a14e453983f1141e274c4c78d3315122d3c8258ce30926369c8d9c6cd2365) (ReplayFast.packedGroup 6 0x228c6e2502586f611227b5c32f08893cf62f18a8c9aef409440f4bd9881e09341604169a3fe05a24acc40312a7238c50e94c68ff72a8c1ae8a7885ab1a2455a42418de216343c4416982d20b545568241160e0aec5798abf15f61b140028a2f13e626bc3fd885291c70ddc5ec47fba4be43fa16ac16905aa090415d884f10a61ebc24387fb03320df45aa95331e5a4f9488981ed016a190c30247fb9e924c944df88a30afe46aa0b4c2d504820aeca9686470ff6268c51189e715de2ae457a8675109e214c00286730f5e121c0b48aa71b2e43ec7eb8a93029a115441e877705f20bbc07288e315ae24f465f8e4f14fa2074877945a91c7100c553907112b2292c53e83f3170d05a615d87fb048254b416a8853090e213c3d7911302d23d2497647fb8ff6254c16a82412a5a213c429832311c63e9c6bb89eb134e2bf45548ad91d1219d48498673136a42cc2d590e9187e052c3114d779f4e214c24386c51a8e24f46bb80050d8a54445e488532a2643fc5398aa32332393c0eb8f6a9aef50dc56f85391c9e312c087825b0995238e3fd8241109e214c19184870f5e254c16a952d1f4e0d5447189eb134e2bf455494831d1219d484984030ce626d485985a50b5630fc885855b03e6054c0a7850909be25642268a7f06ba0e52471cfa710a6121c42787af0d8a2f24a8880051a8e25644718a85155e50dc1ae840320e2294c1f98ccd20d63f5c289951891c70014362951117923e9c42788530646121c148951321fe29cc8cc90f51ed6238c24a923b15121b04201907114820fcc6bb4959a69a1834082944b114615dc9cf92671eaa2ffa3fdc2d5048254b43fd8afd0d8a351c49f884f10a61ebc2438f49138254cc0b447fb8ff60b5412082bb2a5a213c42987af090e444c4ac816986aa529430286430836466c26f81690c19256642787af10a6121c7a495331e7a25644b14f3d90a6121ca99884f0f5e3d2436295132902181431c83551e7a52963c885770cb616743b884391012529279ed1991e92466ca8e83750c1a522c892865b0afe3cf44e2548192d624fe2bf91ab1abd1fee16a952d057624fc03c87910aee196c889893d144216749a682010ff61dc4612843917fd480605780a9143614e42b0511381ca43548d588a2927f53c449f495384822b044a98a9f1576284c4eb899321260014889885292a754b45608abb05aa09043f3895314ea544c8cc86751326284c4eb8005109e1ef4a6a4ddf86ea12746ddd19b2a39254e1b794f1127e1e442bb888919823c7c4b6493faa3e36cc03e843f2a1236ec07242d584820aeca9687e705aa54f44a995412a7a1b1449f89b313ee2b045688ddf155e2a145c182f9240124fea918005127e276c50b8997154229dc1ae84532a26424c42990fb1fae23bc0db81ad073208c45f6493f8d8a001428a8b83005a544c58c90a12a22214c3c2893f290229caa91c99313ae284c54f8ab32a26424c33c9522aa7b289c4d38abb15de2b2c57e8a7f233219e44278853064619dc662895d0f7e16ac2d28db492a7254c55c8ac9109e214c3d784871e922e3456b92edaa6625544acc6df0afe0c0c3ba82e126d6498a4a9c7e70d8a53444d989f714662b045688ddf150a14545c182390462163c3c4895312b23ea497654d18cde0ab249fc679046233147d4881f070f0e1c30042d584820aec3f382d529a227dc5198afd15ea2b045688ddf155e1b140028b8305f2214c87d893f0cda1e22a68c2bb272252a416a82410d8a0014a898bc92a22214c7d3866f154243fe84990fea90319e47eb42d585760b545608ad115ea377c57e86c517060be451989b30fce19b43c489590ce222a216ac2bb272252a4a9694d1055a1b141b78b83045211946ac424185aa2c1c33e952d2a7a2a0c1208aad2902195c45686530aee01f40c5818f137e3714a9dc777079d520657d82e729014cfe07b933ea903520455642418cfa498c3c983512a760902a9ed53d0cfa0aecaa3865327da15dca95554785aa54b433e9547155a2c1c57d82e7290319cc51789f3135e5202aa3d4f124c509062338240aa7b0b54a9acacf2a2b19bc58354f18f2654d2a40c68d0d1e19d487f8cc529e22142120c2db1a3609044df50f188da09341b783a8a1271e1487842d58cfa0aec16a88a321265454aa0509385aa228c3bb94810cfa0aeca9682912126545632b865329cb06f4a3ad0d50c19424e0d290931bbe4fae1e78e82a12748348498e83107a1154346868f0cde19cc56589db142e474216ad3eb29020b548a9867d0576195c329857700fa062c0c78dc512a94fae16a80e5290219f4a9682910fce50bc9f589b313ee2bf45608ad1155e1b145c18ddf05f2424c900c35d0462207c7d4858f12a61e22849cad115822bf43628b831bbe0be428a8aaf146627dc4d987e70c8e1a3434790930cda528480f5093903a17a49008205040e4bec42687bd086610ac45381ab212550be32b86530aee54529f5d48105aa454c33e93eb285e4f3c6e281c90d1a19d433786731596276c50b899714ee35244589435a33233129f5c2d5290219f4a9693eb285f195c329818f24b94fae8a9867d279e371432b865303ce07742bb926717fd371637094f31b8a006a976d4a11151454e01186df25d937163e5945485ab0394a40867d05761f9c17382d51346288c57a8aa70d1a)) (q (ReplayFast.packedGroup 6 0x12341f48cf2aad7008409d543da87a2a82ab4c62d2acb12fc329556187c62a0aaadc4ab10d55566256886aaa3312ac2569016a9f7094c385542f84a24fea0cdc0a1004215e40cd865ca82306fc03e450b8a1605a49f99558a7c715dc3b650e58b1654627abca7d0d8a29fa59cc2ff1661142e0b4955929f20aec3aa90e5052250443ef87dd0f5e4f8c2a989e5285e2b7c2858afd16f62b0454d8b3909764cdc0878f56a85f53e40b487dd0fbe0aec3aa90e527c6154c4f286d32ace1964385824524d749ac04c4659a1761d6c0c58658a7c705a4a7a8339115a1544a7d93e2a1cb556ca1748058d961b344438a0d21ca186a285cac115fa2b7c29c8b030baa28cc4fb89b315a2492408f8119023a4f542b088050a16013c3438b1d11321c743668882a8235564a7c816905765594ab0855313ca50443aa554b8da6552a787d4551e1e026aab3c01b2a9f00649e7541190c221ac25684ab099a1324aa780b30036006437f9410aac355840b455658da6028c2be955f0eea521c1725563941e1172ab0ce85067212aca7a555f8afa0c0aaaec4a910d5556e127903eaab30aec3a755579d96097400e801b25c2006491c89c912aa0d8c2f18f80aa6f15f476354f385e21fba8eac019003647544aa5431881e090c1d853a5823e334a983c40f260d45ae201933707ad2e7e25584ad16f50f561a784de86031f54255886685770aec0b483d522d619f435386a90d464e943c683012a6e2e7a9d2c1690e9253e4aa9516b857645ac1ea523796aa02628b5c1690da61f1c3c693a490131b4ca7943d582d248dc15d86a90d4e555c36987c70f1a20241ea876f28aa45aca1882e4aaa71a8c36987c70f1a554c3b7555790ee05a2aa9c93d185948de0b49237057653e4aa98168a383470453083eb151d555687b84531d95554e3e3878d2a9d554632b860d03ce4ecaaa7c6d31baa552e3b78e39873a1c2a180c301100638e2180c2e10faa12d4a7e83010ee1357e2be8d5e9b4b12b42559465202d0aee15d816910ee552c6d28e2f02d221dcaa6c7d510c5552e15d8169095a12ac80b887728c955262f7868b1639551e45194f29ddb0fac13383631dd954fe1b1881f0bda17bc5af8b1d0d16393aa9ec3f113f948065139201142553de00d801d12a9476658e871c972712e443143398d4607ac0f394f70cb90aee0b487c705760ce4401878f1c2a05a4612877710c21a9c8ec8b9316f554b620d84e697272e4c7655521896a3d2404d546fa7da3d3e32b93b30c19394e5398e1115110ce60b487c70ea60ce443b8355102620241eac3d50d4e176a404c07900f6394a402cafd171a2b42141c6df0afe0a0a19cce1502d10c066fd9236857705a43e383010672200c45187930f22542415d843b21aa149c3ba802328dd0ce60b483010f8e03943a9950910ee309419c88091ca50ce62079509049a11dc1de83b102060802180c1690f8e0c04401880511461e4c3c88ebb184a11e419c840f077a13840e084ab0762090c43094650cfa2e7e00c801d2a410ce6a9687c7184a3d3c979825704362e7c3ba857d003612ac19c4f4f88f23094911886328ca23a424384ab00323d3c765825d19e648e2a96c4a32a3d5486970825d13922e344b6546f9cf6218a75dc6a310c10c060b487c710ee1d4c1aa8813060201e459285da86031f1c43b8c251c2a394c23b830104020ef2729cebb00f9309625686a910cd0c063e38e53049a0d44a9094f30ede1db4a3783010afe3094a9f5521882a1b7c9ac80f52a7d3096a9080190d52195a404c0e50f8e01f42bb9501184a20244315523896e4ea400e80191391535609580449d7715dc75d54a58f6a4bec18a87eea9031dec6628973072e3ea43758600a7cb512c30653ab889e0bc470e539f8aee512a9c9c5e31f394d7653983f314814cfe196821d051d4c960cc809c9b6711ec1d483b106e211ec423879b164e1e7415d80f9289615fc77142bb832224746d94169857605a43a74d5f8606498a6a3c19906fa4cfa26cc83d070a136267bca1d11c6536a669c3e719a5330e0e081c3075524fe566919315a11ff656d919315bd05a68ff87fd0cfa0aec0b48af715fe1b1458489fb136e28dc3238b0b2a5a2b0c6a3866f15a624fc558867519862a1c1ae9199103e43d443488ed1abe2b8467b8e4f217217bc8778883041a516a6afca870c8e1a84352930b0626357c1f093c507e612948388a549abf0d742298b87072a08c486780bf17da447c6e74cc395ee1b1430681051146330a49fcaf715fe1b145858ac30cde2b4c33e89fb136e28dc6af8a87127e2b8467b8cbf1c9e42e42f7825b021e466487a888304d62a74201849d07b924fe57b86c50d421a94985849f127e1f2ca998f4912e1357e362840f06de30dc6008f610486357a885c0bf01dd330e49e860d18021a940828cc29abf357c4b85077902641dc3b84cc39abe37144b8484990fa212427481ff0f4d1ff68ff82bb02d22bdc57f86c51616442c55893252a5a351c3fe8a87079e1ddca178cc327251ff615d816915ee2bfc3628d47264a442c30681050ffa11dca1747fd91461ff2992c16927194bb67d4935d1105444e2978c4aa21705a45aa910b115a466c4b887912a851ff632985770cae22b4072939f0ffa1da43068c0114324eac4b8510b96aa22b44b882e306f63a4c22481e70322) (q (ReplayFast.packedGroup 6 0x56762678b94a0df0a1c8374f4b8dc23d2a180c87706014ed61fd93b4a75f16fc9d752ad86e24ab24d2c6d1134953360ee94cc9be70dbc6f9513f89fe44faacdcb35198a2c5c44182698f6a09a438d55918f662c5aac4c4fb0c361a1c2b448098f1a2022ab9c0bd17d90ce67318338a2031b4c3ca870519ef33dc383430b8da61e5418587069fc34e6c56d8a4f26fa3f82752d101152916de40b85b70bb5304e7528ac486730ce420393e12ae50ce6ab983391826542c9f0557984a2403c26a82caa95b438c128906d85960b1c1a4828e982755cc19c801310622fa441a863b00aa1b4c456882316ea0864609837f2af23bd426682c92959304e06b80d5182641b2ac1ca35059155ce009957308262fa4ac19585002655ccac1866f08262fa4ac48ad2ab170944807558995962b343d88cff158933ae2f78ceaa1c7092c871558380262e94ab9c339002655cc862856b10ea560cac2ce1315f9560e00983392ae615ac43a956f00261b4c46088ad16ea09149e75573ab062bf4ab98b032b0a2c2c9c28d6eab072f04a3995832aef55dc7e65565aaca2b4aab9c33900264082ab2cc831519408681089478da61e34382870727b6251aaa5c421106d52f63d787f0a82f1b4c3c687050e0e4f6c129824b1df14086369878d0e0a37ae38393db049e091477c4d318e0a33de9ed850ba91a142a654c6d50e091776456940489830fbc2604339867256142ee8ca907c2104c20e8d310cde2b2453b89fd14bd32a619c887519ed17765c78339867232a42ee4cf7802620c2654c413083a4e822eed4a9067237ac9d08ca9155e2bd45859595150a1b14ac88ad106722abc7138b031582335461585dd0eee22b4329950119ee15f4a5e84a516f5389e9c98ade9bd70ce46f58ca91c272c2c9c29595109d37ae9f0836d1bd532a619c9564927f24fc5644339867232a420e8407083e34cc9fe866f1c2532a60098ba28213033c0de810893f329bc7f28a588a170e743b9433980262e920cdc137250d004e0098e630a15004e28589f91952004ca7c941680270ce457e801315f22aa45778779204227e40cd8ca98a160ce45548aff19521d2c7139297811229fa713cca929f255cc4fc4ca993f2142c713929713f352a419cc50b067227e4a7c8ca9282f21d4aa88864a48f0f8c1f78a3e9953142c4fc9585067232a44fcc50b248e27e4aa552478a160ce43a592470026505ca56d4010da622b4a568822aa97491c28583390e9655ba19cc50b0672491c713c65728de28840c5819521aa18144138e268673552c19c958aaa97552c009850b27c25622aa5c8ad0026552cac48deb915a194c41184bf0dc218d46f58044ab135624ab2d5651f9956667dd8b04ab2f0ccc147559596061ec4585556795e21ec457b5471814251c2aa5c37706f2536a923c50b248e552ca7c95672b2940fe129903eab2b491caa594f92ae754240099572ab271b5c3595573a9f242ec9b755678c0a55444138864aa97491caa5819ba7da3ca419c95091802066c04c8f4eaa97491c94bd3ed0a1627e400995090336300494b419b93ca066c2a95489a9122bda94bcf2929b51bd637c86f5252d46561b6809f094e0a2c8ca52478a16491cac292472ae632a628594f910ea32a4432886113ca12b425587dd2acd4ede00d93b6a48f142cab9950b248e1b4cab488ad280a208c31d935b2a0b32d431a406d86e201b2923d5730026142ca7c936f0dfe42ec3cb950b248e202c5708ac3153a104c93391af076203fc52a5247aa1656343d892470f62542c36988ad1e522c84a82536f8da61c2c9b7825304963be42be954b1b6e026aaa5c7e52a955636555957f95b6320c54b5573ab1655ccabf801316060ce458587b1155e5634ac8cb2115350ce62859569104e2194430833917560cdca7a558fa92a27d2ac6c50b1e52004c1b688230dbe536c6f58137097e15445c5865d01420aac9d993faa9b35364558558b802655ccac4caf515a2561e560851527a9561643a886510c21f745cf5573aae6142cac18fcca9ef0064a7b558390ea219443084ab095a1f74ac0c019003600749e7557f80261d42abec875193555ce0099564a9b353645555565a72219bc49f40138a161d1c3a68b8f00262aa457f956513f24e0414a956d29055596a5480138a162e3c3a6874700262b0cab289f915c214e4a00956d1e6555962858b8f271a004e2858b8f0e9a1d1c0098aaf2aca27e456f82952ada55c66418a9aaacb004c285874715ea1b145578b8f0e9a0a5428587470e9a5594ab993768027142cab889f9171e1d343a3887f00262a9c5328ad7052a55b47da8a931496529e24694a68027142cab889f9171e1d343a38013153e2ad414a956d19062a2a4fcc6372ad1004e362850b10fe55c43a68013131e283c5518a5b13a614e4abd8a411f8e27e2abdc6890a7247724fccce31511004e285887f2ae22e3c3a68747052a104cab68fb5002629845478cf3148d004e4fc801319062962009c5390d8a338c456865728de194c4e28e7f03ce15dc1b8801309c555e610a8046aae3142c5c7874d1d060a5428595711d0655cca3995779906383aabacc8314c155ce3a687472ad90a061b69305050155b6200956caae3142c3a38b8f0e9a5594ab7c2951d055596209956d27c355949f08656aadb3ca41b694c310464a1c36f949499e7) (ReplayFast.packedGroup 6 0x28746f482211e3e2f026a8c131081a354480055d1869609ec164503595fa40d457a55cf8e9a553a7b5cf6b089145be36f857f26d61f2c8b755cd86b62632ae5c12b0c61572609c8cbaab7b0d2c164510786f6441aac3c25920d937d6369954d0f1a4f6c6fa865a900339dc3a6954f00aa1b4caa6878d17ba4f6ca7e837b0eda0a3c40082c8aa9f10845ce55198e96105ca5654038d421a9400d929298470dd42578c2296d30c3c5b44c8d826232329f4c59b0a59354605983da9783011402383da844f1b4c6bd95cb0cb5049e4128bc1024e089c25195bc995f139c27081c30401089e093822723fe51ca113c127044e1ff656b8ae115b2398c3fe4227824e500ca3941279aa247fc43f88251782049c11395b128ca54643378b7a824f35448ff94a91aa24fa40938825178232bc1568ac914be2a343628ab32a8714e46714caf9aa247fc3378cae9cc321fc73053e9904a2f041ba849d1b761e44aa1840707b2568c43f928917663c7c145809b0252190291bd58715e935464128bc11cc648dc0938e63127e19bc093893f195f2bf49c28b8d1581049e4128bc1280632bc760954f218a21fc6a8825304962024aa6878d27d2572433789c9024e56b2ae4c9c1024e2dea657d54f0e8e1b4c404878d128e21fc3a38355195e205aaa7d403104a2f04ae4923790ea128c8669519247a48dc5bd801d2a9d5726ae48acb159a33d456955c9a8065724a5455cb832242eaae4c66f2806384aa8fc46921754fa628f93e92a3d4ea625988e2824f06641b7812727520e9426b9262a753066406c814116a9049e07a812701b148de866801b275248da49fc93f15952da65b487acab8f15fc6bd55c5865a0b0a660c07704a62dda4b8ccc112e1570e36987970aee35eaae0c36f1fbe44c41d5825301fe01f2adfc70b01ca1c1aaded0cd247a48dc97055b79192150a70dc0b1003a32ec91c92751c3556d61148ea8ab470dd41eb502f8a7a40ba028c899198a014411982a49e6f14e479b55778a12157aaa6c7471fe5546635484b710c9452e2848ff2844f089c43994652a32452cad6554789da1bc2a90c4b7246d4336a90837d0332433291bc1971b1a027c35492372a7315fca6955218fbe0b84a9086df2a4715fc3ba5519896a548aa8ac853109e121c3d78f48a93715f4a9c9546a8bf1ff456b5417a8be2a6a713c11f293524fe49f8ad297832f047138b0917362b3c57d866f160e47fc6b78b009c4f2f047138a83159e35f4a8a5377a37654d26d2c8771b4a519471795192a99369643b8da510c93fce3698ff29783398ca548e272b464ddc73183390cfa1b14ada8bc115ea4e4cadd4bc19c4e568cada94172b7a55dc5e054179c4e4ddcad195b50d8a1b0c19c887f2b6e505c862836d25122ecc3208ebb1c7e551c35b55b7916e2a9aa0bce2726ee568cada86c5116e2b5c5498c8315ed4e4e3a39416a6ef4e4cad18e631d06398cada9377067219f4adb95bb2b7b19bc7318ad32a1624faadbce632b6a55dc56f8b0b286e30c2abbce6328e656d4abb537790fe56f473193770cde21fcada95b72b7b4314944956cab6f2b4c19c867d287a214aadace6306721a9c35495b4ab47398cab2ca77274f19bc5425331a1de395a91fc37101353abea85956c9c4f389c57d8acf274e4cc436186c515e65594a8a879523fe48fc7578d82aacb2bcc9f99514a663389cad1502188124cc2713d3a71c4e398ca548e632b6e1b1481095650cfa19bcaddcb0b1ade2c0a810d1ff070255043a390209da721fc20e83550b6a1adc0f78ed2ab730e743b755b78d4e1aa473195b590ea3c14ad9c01929670074a5955a5902a38ee71d880e9c4f389c9c9cacb1cc6513a713d3a71c4e38de7318e829c4f38dc731866f1c4d38de71b93932acb19f45668d6f15a538de35386a92aca21d433e8e371e0a4b8271bce630bc619bc71b556590ea3c14ad65393a3fe3a0c1c091ff2aca4e4c20f887f2b660a541aa874d0b6a1adc0f795a4ab671a9c35495b12b5955961c091ff2b6655949c9d39328e5559643f8ac52aca4a2414a55b38cfa1a9c35495b125c24814ad691e92472101c25492daab6312acad855ad80320074ad655b190e65532ad7c019003a006c4b655ad80362722ad5c307102556a6010802306fd569e2f6881ea74f0ce45678afb0026569c36293a72a29569e19c95a3959e568c55655a583fa139aad1d39315b956863be823917014efe58393a7a2022bca26cc02d09b1201640c8804a557212c9d3419b803e066a37ac6f70de94a4e35293be9f0b12e49554ebb88f23e1270bc3791c2d11be2379292988f1f5c75d86d91a3e311c43086ad01661ce40a4832f0eea37542ca8e18a6e30f0c08f811d26e152063be94809a0f3e9c68340e1a0f2038281bd09f206d396e9068e5aaaf30fecabc559f87de35120cdc37903351bd636886f485030fec1405563931e558aa77c0ad29dd335e24f8cd68067007401952ab8fc64aaa6ecc6dd1bb14b5665d92d494631aac5184fe784ce3f9a7c2c0771f0928961c08a2484d31b3413451d5803a47528b5c4a722d5354624f8d5091d323a47ba535580464d52795c0231e553e561438f94aa431f7ca904bd9869e2f62a76c6cd29d952be0c894aea8b70d74a2d538986e24e22932c30f24c9341636e8d049c0b1b5c7024d2587e23492949c36d2525)))) (q (q (ReplayFast.packedGroup 6 0x2d0443a94652b62398400d95271976007400c95af240a012496c89cd1e4609744b5874712aa57a436295e6abd312a42038f8a92d721d42b58ba5138a172c4b54f238e823c8aaf3c53919c62712af2c8750d524962930c7db24c154de3ec9536abbf153cab654e396ea401c12a807b0a494c3e13f840b261d51e6a9985032ad94186093947901c9390672089f496e31f6c3ba44b7824e01d45b886a9096e3a82791c7cd20c12dc603a812716e21a8c35395b31e46538aad9c0230036153c3f18890a9c701d45b881270d4e433400e940b8162469602487869e47433400c4c2b803a1b64aea4b7180ea049c25a8f2316e2579c093873d0db23c8c0938075096a30ac3eb81489857049c04e8c2b163d3c8e0938075096a0664a0544b5896a37825b8cf2300362dc40934f2380ea049c36c95d516d257646f0801c96d31f842a4872e80eb049c36c8074844f21fc2b54075a34a089c0938b690e821a9476981ef032e027c6f487c51b1a01d2113c127234a2da43a095e3044e0cc6656801a844f049c5b4874110fe4694af1956d0d6e189441b8407175e089c2a595d9174a577c19894e296d346945b481ef032e3634352882306fa346c7914b699cc6469409395e50e7a2da4ad995e796e2006aad9c127234a398caf2873d16d256cc731873d16d21d1416e8de905115796af1956d0d6e152c312942098b32a3c79e861a86630cc462c55e38b7e170c39754798b3651e268dc57f14412da60ba87db05c21dd4328857f16d2346aaf0c6b7264655b2aefc6b725ce55b2195c32b064e1cc2198c32d06621cc262dca7d15ae2a4c62d8a4aabbb08dc52e4b6596ca2b12aedc2db0f261dba9f3c37b26e9469609386d9234a049c9f38b718afa1f645b855c38b7a16e468253e7ab864f9c8d255838a92141a9f3ccf110464f9c04e51a5824e1b64ae1958309424692ac1c1271cc6195c0cb8199115a2004ac155d9aada02cc5b58730abab011c0248734ab87049c5aa95d92b865754050854d0c5a18d431d8de902755756ae18b55024e575432988ad0eb63d244004b1f8a922c7aaebc87b180d570e09395d92b86575aaecc6d9024d575e32b819724a62d5409388ad2b0557565aa894702ea574e00e801b100153ae05180a129d6194aae3ca7d06b62a4aae1cb550fb222b47a4809cab07153ca4e87db2b6555b639a8a350e5d54ce2de85b90e5d548639885c10e69536e83b8a529a373dac68d837b013531661be8c58a9630c3412c545f8046401aa28caa715522ac45559193155d505e369926708ee15dc3cb8ef8a7271b4c16d90bb0ee54dbe02a82ca9e7b3cf45475111a8be2b621cfc35b073d41de5268a4f2326292a6fac709061a1c124c6ca9d282e2a524a3c947032e2d546c68098928f027c05095388673128c432412780662c9409380330d460ce44a390cd29e9251e0509520844f21fc20e81a706aa1d3431d95a500aa560a019ce63024e089c19c86a50d4200cc4a3898d10fe398463e956f08263ca45d28e090c4a33cc6fa882106e6026c2bf89e5291a166ca284df59e3e27d43e5834d013603e44518f5520ee0cbc2734cf39d9648e49859527240a33cc12e498d928e398c01982271319360653f8a87150a360453e498d927e19bc6fa4947844e263473093930e8e251a4c6c1270da6208c0198e63044e0ce435286a1131a55bc2098f2906e64444a7c936f21761bfc23c83b1289615fc04d84bd2bb1444609382270672398c01986d310462634ab783731e52104c35088350c4a52c404d857f13ca360c28f870324ce512c1d8498d9cc61b4c1138339024e107476c874b0c760154a8c898d06920b2419683350ede1ddc6fa883d1d06114c8884df595fa2c2caca943710a1263635286a1097a4dac00d80191de900ce7318127044e0ce435286a1080e37d4019887f1cc231f4ab68caf1d9643dc1ae898c995f0d342528cae931b56b4a93920521ee2634a7b40338066129450e8f8f29b63c7c36f857f2b8e37c49f0c07900ee1eb26fac407024e089c19c86a50d42542c369882311820ddc6fa953329f2503c04d84a50afe279431593e0aa6737d409386d310460ddc4608e632a16101c1138339106a401c31393db296212949f0c3dd065a45be19a87749beb049c369882306ee23047318407044e0ce476c86270e6e52c25e0c9a313ce288c59b48018092011431a422790022f0409382271bea21fc9f0916f2a66574aa71d4e30c76570aae9d10718fa27244b6895512c6570c28a8ec1045224c2a99c6a50d4254cc24f8018ab8727244a88955138a25a4ae6896a9beb398c1138127127e574c35086a5220e5752113c127178237d45ee93e10d4a570c20f8cb51002575c4168631097e089aae1c12717824fbc6fa8bdd06fa4f8435286a12b86121c24f930b003a00945948850ab87049c5e093ef1bea570c5ee837d27c21a94350919b0da62004aeb95d9013615fc11355d98fca007477f94e3104e1382aebcbdd06de1b4c9f7900727b6089a9f0d3e1024d2006ae981271cc21a943509253055a441c40095d58066127c170953329b61b7c2bf8b310eea1ddc3d7866f160641b666a8ac09003049c883841d24a62f045ee8ed90e9620041be863b2b8601548cd906d049e01f40c894b1093e0b8422354b18d4a1a849b594b0aba7049c9f08bc1893a0dd420381272b46) (ReplayFast.packedGroup 6 0x7470d95af1c4653d44a089cd12321ebc29c913b0d0e40bc38f8b5f1cd525b63ef84ab1d0917260e5851b8fbe556a0e5c6a7096a25440e58e2f0a362c0415d8d5e8a3725440e58abf0baa12d457d8e2f219a2ab43518add0a7246ec5838a2f135e17dc2ad851b0a1224f4541451b86ba0a5c2ea86750ce614e4217c55b1b3e0f3c4528779123e146a14bc6cb2b4d072e4a886a3096a1aa4353867d03961f1c15d88772446357cad2923928ca0064ad7801b04ba4b841aa8941123214e4a9395f504ce1424625955329ed072e35184b50d521a9c33e95fb052e48040e59465003256bc00d8cbb25c244f448c8025184e14e47278cbf21721ecc91c88190bde047c8ec41cb8d4612d4afd9201052e19f418990cd0b9257f40e58993157a2a7c88e86a3156a275c4c990cd0b921f7c4a884b50d521a9c33e893d0a1227b4217853d190251544b680b906e603f444186090d9a190c208938f075a505c11486f1157132062cd91fd21761c0c0828d5b247e4f5a217cab5157a264c90086230c3644ec08788190bda1ecc613871d16be20fa0e5c67d0d462544afd8313219a17243ef8297096a511c49e95fd240214244f68c811336277c56d86730cea17546cf911d0d82156c2b18b3511da07cc29985370096226c58b8ef3039e072c523804f085e040c2088291059e05bc8e0820326bd32069008c811c9e57d40878c27107d511e5518aab223f14e42ea855b20e7142449e42978d4657ec35486a70cfa41cc2e4829728ca0064ad7801b25c243dc5bd86730cea250448c8039004a393c65f90b92bfe44f214bc7df06261a8cafd90730b921aa4353867d096a191c90095fd052e264c55e8a75153e447433a845306ba0f3c43487770ef20a0ca2a8ab912da1b4c05c876f1a230b34a2347e9a23e10c214bc67d0d4657ec83985c9062612d425587df1a224804afe96010a1227b414b899b13be2b6c53c86730cea17546cf86c10ab62cd429b8b17039e072c63b4297a402580464085391c9e44ec65f95f50ab6043c40c883f0e3a096c14b83df0fd25312688c67d0d46254425a95fb20e648042e483132bfa58043ef86a70aa61aa44f2960314f234441e75603896a1a8c353855313ca19f44a895fb20e648042e483132bfa58043ef86a9190214e465f88190e3a0a5c688c77728aa344214bc3cf107a19cc33a8a8108aa175467c8561052e2ccab00c98f13a62a8c5558a730ce614e4727913b197e42e42c295ff8baa1ecc40c85ef0d8230d40e6959aabfb27dc5608adf160644f429c8e4f0b0a17543d985610d8207340a58a00a0e71aa435386a30cfa4334a3280192b5e006c9708e1b0072009429c8e4f0232175408f913b0f661ed42c29072abf7254435184b50d521a9c33e85f71096269c5138abb15b22be412e85d5062643343ef85c915522bf433a86731b3e447485c86c112ba57ec49e85090ab614d44da87c3039e07340e587ed0c3e20ec40e842cabf7269c51388a5123e2bf453f8b6706ba0f3c3bb877915de146c369855b0ede14d416689b5039e10aaafcd0d50a4e1dc42cb95f89a23344404d55f9864a2042688cd110c1957de1ff83d8abeb14e472790b9197e156c89d80c5023e20642d291d8907f20fc54b55f384d633aa5b1c34f16c557c625195e790ee2192124c6d704921c1aaa8cb3319f13c5e4388e509d87040c1d84d5f8faa21dc1a695a486a30d44165830d10212d9e53f845315f917264388b66896b172425a86a31abe3a8436c8b250cae55440f394f92bb1357e2e486a32bce12d63eb86d90d4612d46af8b5925a937d657a8a85242629b22e4c5c91d8637d475088ad0fae1b6459295510a9e53e43974df596861f5c36c8ec30d4e1aa46fa8f170a9e5274a7c80d10c19172676185c92bcf4fb4aa88ea0ab6712b40a445c98fae1b64af8924b0d4e1aa436c87d72be23b0c4a895b30b9255b2ad9c54f09fa57cc302524b90ee492a6fac6a70d5256cc3688df50a42579aaf9d3af09fa140c9f255f18d4e1aa40a455ef8db62c7c00e55ed86f60e821a3c467068e137a688cd110c0957ae368852127de57ac4114b698db62da2af5c37d2ba9376e0fe8dda9beb1aa435389510da237d438495e72ada24f412a946516e654e613e8fbe9d872d0c3eb86d9220e43341be93251d865194a9c55e78d4e1aa4aef4fb990e63ee2a1cc7cd05ad12e625c9438abcb0ddc9ba55b180e60f7aa95c4b910d5519635386a900394c9635387dd0afa357c32e86df264947ee010802306fe3c7a8d2c0f70c15311631e929e983343543b88c11a1aa10ec3ba496b8c7a47ea4b1c43b01c9254643a95e512a2492c4b18969803a0064058801b2349258e3538c4492a321d460889512bca21d4782801892a32544af28b4110ea1b8436f8f05009202744b4896325b2519497089c512d6218433e93cd12d925ae4b58f070dbe1b84369895510ea3d944e087790f5e33544b6495190ea57944a88f05003630463538c1892a3208caf2887512a2035c78280190d4e30424a8c9510d4e53ac04e4951904657945a0887528ca3c1400e825d21522734ad880b10086254459694f70d8a56bc60187af10c6128c1bf8f4317b215dc86a952aab6348e45a09205003a42a44e6811906b20fa413383c4a8d7550c29c881919b15196af288752afa12a420386a310c63c74a35496babca)) (q (ReplayFast.packedGroup 6 0x320613692fa977b0db45de4b73962209fc5e7932d16e52f3e13f8fbe977b04b4afb49999162220c08e899896cf1a1c8114b65808200f492489de93d32afc28a8af28a3708b428d49cd9b360f024dfc6d11b95264e53a8ccf14f925b65508aa7199e2a7a4a8cb77049e01f24a4c68b236d186634586c50bc6186408e871d163a1444ac4483f8d162c5c35c8f9b20511aa610d82588d4f1f7ca9546a38db2541c7a842bb8e7a1b44ab6422d845a1a9c35482bb04ba1a8c97081952b5a19f45c695ae857708b435386a90036519400c940a845b08b40ca81270576173a25cc03d1c3d0d3636c874524c10aee0ca81270db21f7c35386a306660cbc3c38d3d0ee908b6116866f0cfa1a8c8dd84b905761f7c911831310cd0aee3518195237651cc11686a3097246ec3ef83130cfa178c4a48877069a0aec40a85c7204638ac8a3866f107d2526189866f10cf57f457e47658bc6207c36690231c4e38aa116d0cd0d46065425c91bb09560c4c33e8647132e285c4ed8ac515962b445508765159a19445468675223a21a4433853f1162252430f881919d6254453b92b92a16297c564822d26c525461018195159a43345508ad10fbe0f3c3bb877915920a0c36989c90ede0de416684b529da297a4a4c10f21de075c6138c7714ed219e4ed89970c36188c40c8ceb021e1c7439b826114bd1d960ca91bb15a212e425587df0cfa21dc1a682bb101e20543bb85c70ec919461b186751b3e4474433853f1162047c245861f2be60f2225cc195237654d40ca91bb0d4651cc25c86d90fbe19f4328903d2251194625c86d9249606548dd87df219a0c4c35486a70cfa306c811852f0f0e518c196876f0eea1ddc2bf8651293a3a0c3378e2b021e178c5818a9b14da347408f8a5312a2252454249518bc6451c3389027210e40dc360907d140112e636c924b032a46ec25586a30fbe433433e8997142e276c5628acd15a22a8433a8d9f223a254414391290a5e186c3118ceb021e12e439b83dd14ee297c1f0822b170d25460ca90cd15421a8c56289db142e265c36c87df06261aa4353867d151a0d8c433852f0f0e518c12d832d14be1dbc3ba83eb0eee15fc3288b65078a0f3ca4e810f14ee252607a945290cf188c725811f210e42c20e1c4e109ce466c933830f0386121241fc5e315fa2a6c29f86c11a3a047c3388a008ecb20f4360844d201512e61b684b888e7281c8a78a0286970d2c23946598166457439c45c992622bd229bcaf518a22bf2295cadf14a62a1454d83f30a5512d613d89ac88db29fc1e78aa88617522c6d08a3c8493092c938419592a20c2c6d28194839712ac3ef8866832b254418589cd096a072c009853708da22b432986570aee062c0ca807d217609244df446d896a25441858afb15e614dc0508abf03961a7c56e9373039611b432b4537964a25441858abf1602175425a8afb202e25b456e8539039627344a8830b13262afa217d5db24c50cf654f8aa71b5a2a8a185c1cb096a254418587c705760cf424d842f0da61e344048ff311421c1c3b794930cae3c3c1ce449b915a194c32b85770316228ca21446d83ce21aa217c30b067a072ca37433d839657c2185c1cb096a1724185833d039612d424d433d81421a7a185c42f12a2072c23684b500261724592830b16ce1d940e48553067a14dc55e865915721b4c4f494048cb31de48398c848a6f19643699073240220fc29b8adb13564dec83495f48a6f48044a49121179e175488e855b0a7214dc45887b509121fb48e08777234525266de8aa28ecb072caae836d22323c7ca0280990eca065432e4659a402196456d89ef13562aac9bd8af1152e312c36283632a7e099c135881f1e6a46a4675924c8cb3511c8908bcf0baa447488f8ad70ef21fb4a5287b311610cf64a884b503961724217846d164a0c2c5b381c900262aec57c8aa915b2175433a8d9f1292556436986590f5e468c3f687f1269e299c3bf8535067a26d25b3d2e12b5e006400d825d003a14e401285d51327156c2848f4e861725440e5842f08da12d4009830b20e64f52185c30b12934fb449e446d885e072c931846d00f60dbc251951c885f17240e584b5085e356c3ee94f50d3f22b432b855103ca2ef224dcb2529e910be4e68c81096a072c00985c910962c946ad87af1abe07245b392011c3610bc4c98abd14ea2a7c88e8453079e24443bb87791572195c369870702f608a463b945b1c220c6c24d442f83921ebc00985f70c8e38bc900842f15b62a049bd8c031b5a44f41e786c315e21ae4644442f8cea17546cf8bcf0fda44743bc877f12922cd4469842f0da617543f68777269e1c1c29c8537045229e434f8b870d820fcc0fc442f95ae29f429c902f085d38be3d78aa3155614e46018dad0baa156c3618aa70a1219643824e1b95822b7c5818539180636b42ea86c3269e2bd25b3c4b5039617244e68c81164a356c6af87af0aa6004c55d8af915fa2d9c2ea87ed0ef22bbc369855d13d24c826afc7af00260974ad78019003600745bd92e10ca6009429c87650baa1fb49a791d49ab727345928c81096a072c00985c92aba55647658b7b21ee48e4aaa83cf1c221ddcada91d496cf2be453f8aa915fa2d9c54a8e11107a08a43bb87791d522bba640c1cb1e2d27362e481cb096a498c2518467128e2d54749932504ba) (q (ReplayFast.packedGroup 6 0x398465d80b1080e0f7425488cb1716503aa96c777190954ae03b82db1ea1548e00e801b0032214c618867d2a3b2004970550f8ce619d487a90b3225a22c271dd2ff2a45372e6e582ca994f0db47f64331825e04ac19880448657329c19587d11c754ede31581ed2ad93c96af18f252ad94c461b6841325f22f8c1429446a61f0db41b88cb526464eda8f5c74506da4b74988930e9c2f1b448f58fca9c0b2c442a5827f0e7e1b44a908bcf1c2e57541bb8e551c0a572289ac36d24f543c620790f09aff21fc31e841f18fa44d441b81a715c22b0c57f874714de14e46bf8af692e30a0c4b8550781c22a4457387c7244553d650f80e1146d53ce344867f29bb2a740708a90a98b36dcac98f3b1ddd52ce31b92690c1245dca0b8f450d4a18b2a49ca95153a51ce3d88db0a8cb2c2c3418aeaa8c30dc41b993231929514e7ac8b0aa89f3c2c56f544793ea033472051319c1e2a6a405c80b01c239be737913115893c367868ad4a8872b0428a8af49cdf44c47374ca78656329aa0cc74117492f2e3a68bcaa82f45dc63180a11e89502e2d58f9aa7ab1a0c54853b783da18b2938d18724e211129adc63726b54d2e9a59176a6e721ec9b953a58d062b929bbd46100f945de31b9176a6e718dc5fc883312d61d14205935b8c0a4d2c8bbd17716f14d2e31b934b269f02840f68c63231d4d2e7a28608a34b18f48d252f18ef64bc243cc87918414cb601b8aeca64b096c174532184a601f295cc2151fc549c61be95eca49b13b42a0524997021fbc6df82f10526528a7fbd07f1fed48fe32f8ad0a47b1d1441852378cc62c0a8ecc6d90e8a4c3a8eacaa3151229cc7708a40a2df181c8b751cb83da1ac22a1c8971252178c715861b1c3e00342a151c185920b1c1a78258a36f1b444468b11094e2daa8dac8210a0d45ae43884ad09c5454e07a8ee28d631ac407086b6a29f1b7c283514781c205a2898c5e50bc62b5288fc27d06920b22888cae7238e2b6a7fad07f1fe9434e051809f06920b2405984dea19b499c9a5807ca1631f947a150aba2222b82834c24304ee0b1a81ec59b1df1402e0f584bc8cab0fcc1b086549e9f08a428586c30de13c5e08284131ec208249454f0f88263d8277ec47b10f6210a765c4211fa53aa620e8fd3024d3a6e5698ae1193a49a4a7c88349d2f0dbc1d59131020a0c3403e4e859042434a4dec223104226f43b785950ee939ae0708aa49c4f4354a6e497d95120f3c538421f843e2084a9087310fb61d6c510801a90b717ac4be485990b2216c0f84e0b81c21dd41118f431cf6028c04f91b481ab18b431886ab0d5a03540228cbb0fbe26f26adc68315492ce659c91529a0703840b494f924d2049a66ec25b23ed32060e781cd078531fe24a93a4984b012c2b14c1b95a642ac57b4c1793d22b3a5c9c7931dfa203a592c2530e0d266600e93b6932b06145f6496d8e7e468a4a3ca41073e29ca468c81f18fe0f02433c6d126b508b60fe952c832b1f545c940e1832a08b40708e0b024d20fe1428d0310520f5a34fc5030a9d038659280e08ca31b4439d872e8a371d5c39740e181c208b428d853f0ca21a7a343caf919ba2bba328c22d0a36038429f84ad1d4116964b68aaa8a7f0064ae940e1832a03849bb41498afa1b645b6955f1e42181c39840e1845a3a6c0ca91bb128e146c11680e10a7e052425495e710d61ebc2d28013289e19bc5578b7b16061a1ca8586508d0f1b346e8871b14da096c456916a8ca32a14338835d039227dc4d98a330dc619b445693371c7e294c60b83f301d205946a285091ab6113c1148e97206d16964cb8a17158a2b4455095ad15962b3433a911d205e1694a858a768b4b21a40e489db132e191c1ae8453115a4cdc71f8a4507e645ec5c38883030a081c218453f832a46eca398195128e46ec070853f045a146c36985a50cde19422eecd9f132914fe116851b0da616940ca865116f62e7caf3822d289e14fc5578a9b06c626cc51986d310d61ebc817868726e20f9c2ee8a848d0f2c0c29f8a9b155e27dc4d98a33091220fc4334651932e285c4ed8ac515a22a8454695ad1596072425695e7159a447430c87b3283118661b18e99205e33ac4cc888304da122408e83c88b4b3a843eb95b281c346ec4a381950a3608b407081490952579c43587af2952169433792368b4b265c50b89db15a22a84ad68ac9159a19d40e492fb1f9e367c3bc8c331b7e0f3c81b94a281c306544a3851b1c4e0384256955681c306548dd94731c4e46ec11689472bce16943378195128e46eca5485e32a1e14fc60d8b65045a191c5198b0315362bd44a4866d0c2e219c44b8b1712661864924853d1d3e0d8c74c80e10efa53cc5c046178f6a32022d2c51b032a265c50b89db158a2b445508a8d2b5a2b2c564836303921b1440f86750b4a1c7438d86170c261ebc1e48c25091221dc3288acc8b4b17bc2f6826d04d62c746758a0d0d0e46a4468871903f216943604e2f86c63e02713c51b045a3a843eb86d92b65386e10e828882933a843eb86d909760522644c2670545251e2518c89045a2d544a381950a3648f4a594c89845a32226e5c215051d36b654783e714f1369654b83e7150136864528cc51116266408e91809abf06142184d5b872a0e5c22791ca9a7b1b744fa4c8990e20ce25b3c251082a0ea229fc53f16cd) (ReplayFast.packedGroup 6 0x4c2a00cc0190a7d006e1cb8393036a0bec0d740198f5e006400e801b00720974024896880732554985853f0036007400c80391382255498587b123fe266201cc01b003a00649e782bb202e010ca9389552616007400d80191282246401c80b107d6099c400816910360d6c1b1836706ca350487b894f0f7a512490282811116369c24a8115078d0a0605881690086549c133881b0e3a14ccad741698576405c021952712aa4c2c058826710020fac0b4801d003600644a089190072207ca03904b0d9a1b2c24982811b4e1ccc4454801800a1eec2d4871e8e674b8402195270576405c00e80190036099c1f583c5009232ec0888c9724090a0682591b3006a369a058c01d0032006c4e2804312aa4c2c65d80b1050243dc3098089129d184e24e927507bd10be40e88191a822134a0341699032010ca9389552616007400d8019128224640b492e1006a17bc2f6842f0d3a184c9a1442f92aa006400d801d02d24b842f685ef2616010ca9380351032250448c8853085e56ba389cbe3052910be29c8e4f0e3a075c50241698576405c4aa930b0086549c387801b003a00640248941123200e465d8c97100256bc902867d0d6a01341fa884f1ade214c0b487af0f7a266424390e72a1e0b9c88294f711421b4c3c6807d0ede208c38394af05ca10d46bc825487871e543698b60858b099c1f5871b10360f141e081d70d961c7c6e88da9023204745068883228a28a2021c01d003600644aa930b008619f4344951c8087007400d8019058a010c4a783811be611941e182bb12aa4c2c7718b7b081e214cac084871ec208042718bff1101010e15d901712aa4c2c00c801d00360b147718b7b085e48e41e1920507da3a2c20789410086246401c80b106c62c842468d9719061ebc747871317ce19f497088b1129a4b5488e816917aa26621e1c9552616006400e801b085e48e41e1894f091a548a1e1c2c50032007400d8ee316f65124ac042c58576405c00e801b003243dc16283e7085e2712162d0f707860b144aa930b0a7f213c4aa930b0cfa1a2429f92e0858b0aec4aa930b085e48e41ad8e8f003a006400d8c2b129a3c9c02489410086246401c80b1123a26641aa873323fe09740b48b7b0f760b1445882290726116487a491d92aa4c2c00d801d00322ca2269c4331cae0bb416743c3a1ee10bc91c835b0032006c00e8043197602c490283c3083611341c983950452036c16084d302dd10be4aa930b003a006c00c8d6d298d0f0e00d801d003224744e0842f240a106c87b8c2b129a2554985804301620f0c6488c4d1642253c2218445295e390403e8f93164e470407285df2a0131364aa930b0036006400e9205083631741e1c019003600744aa930b090e0f0c347885523fe31321e1c48712aa4c2c1ad83c28e272554985801d0036006402180b10f761edc12e936113310f0e1e083c3003a006c00c894100722144618885308521ebc970867d1f1a4b54062825d0e26207a48ec955261635b44aa930b21ee007400d8019128200e4a63923906b6412c48e894f2aaa3404590848d19060e5405e91e09c830d3c17f82c09a03007400d8019129e555472b491d8036007400c94c7085e481420d8c2b129a255415d804308860b6c41186d30db205a4ac3442fa40a106c00c801b003a30ac4a68955261620847208ef5123a064477d8d010a7e4b8467f87af165210bc4cc4efb803a006c00c9169138139064aa930b1adb121ca91491da40a106c00c801b003a30ac4a68ef5123a2dec32b8d01a40a006c00e8019009232ec3588c97279d2476223891d108d30ae4aa930b003a006c00c86470d062f9c35a884f090e531c91c8d97129e30ac902841b0cc627042358c5d99223136594802498571a0c42787af10b64b8496a825d1ade26648ff8c2a92ab02c400d801d003201244aa95af01c23e8c00d801d0032012465d803725c231349028c971ad931360708fa3003a006c00c8d6d028a038400e801b00323bec4e08ee310e22e444228bb923de3fe2615c66316f5272639f86d10e691cce3a1873292d31b64a4e43cb87961dca4aac78704b9172e3498d6e857756bc15d92e10036006400e85cb004a255412e896919ea4c2a4b4c95504ba0aec97080e1006e3e8a4aac96926160aec97086890036007400c85cb2812009215dc01b003200742e58025009242a44e48c4d0c7656bc90285d51856317415d874512aa549c28a903a98bb006c00c801d215231744e44c2b8036007400c90a9139230ac62ec12718b930ae00c801b185533ce25483dc989b007400c801b1ddd172e00d801d003221fc2e580e11f46313472092e117f234046794e41ab5e172c626953f24723c8c12e80b1003a006c00c804317ae549c43f946b240a107c4184c4d8162007400d801900862f5ca93953f2472172c791825d04ce1d1cad789551c8231349704e418b96007400d801901c23e8c68090a919e72dec33389c88b9702c400e801b0032010c5eb952710fe54fc91c85cb21ee104ca0c940f0e8e56bc4aa955325c235348548cf31be63902aa9c25d04ce3132a07c0b1003a006c00c804317ae172c5d290f697af1d345eb45cba81e172c03a8fa30036007400c8d6d8cbe27222e5c87f1f6a481400c801b003a42a497095272a7e48e402485cb1ada0972a07c381281d2e263a38b88aa7f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3564066809b1fed35663a28bef10ea0d3436c809b00ea36dc41180991a362f52351c6d9019a026c23c926708ca16543518ff6991f1a0c5614bd995ee1a0c57146a39be2208a32cd20d1345011e207865901ea011c04c837122bd011e32c804707462d0a023c0470a92140c2a580cd01361a8c3d787d70fb600645108f6f097a213c64b46a3881e011c32c86d90d461cc41d485030a92008c36c80cd081e0dbc3ba83031e8626c4647834927e91a8e0238503004609f46ac836f1e85011e32c80f50136033415c90bb27d21b6420786a30fb22f6439c8279008e15ec8da83a88d47033436c840f1c5a1cbc39c874504fa0ac4351801903fa12b444084e89c5b196404d80cd057242ec9f4875b0fb6006436c840f1c5a0ea48da94049c5b03d412183a31b673c7c04c4c598942110a60fc7d918031f6c00c4659881e033415c90cd0b2a026c32c4bd98e5e0aac39c4659881e19641d549b19cf60cbc3fbc4a1003119661b78df11fed12f64278b0a857301e403b847901fe4d943d640cd881e11ec06686590f362c9c3ce81ff01fe49ec1d89431276a0dbc1b980990fee21c40e382b909be455c0f384bd034615fc5b842b986920ae415b8bd503ca05ba3fbc4e909c60d2415c82b7241e2f52351c27d0562376c00c40b3a6461ce460080b28cb3208436d86dd22a632620f0c1e1168e5762066c0cd21e50ef652a83ed153903361de809b081e196432280cd0d461fdc00f802106e63264411872328b11fde23d840f0fee26c41d48243279526c61b893ca8fef11ec207813b03d6077c26f82b9261e0ea2351c36d25ba04dc95b8822819b1a8c96e92e9276a03343fb46a390e2026c32c847b081e1a8c4d88f6f07620eac155882106de525c427885327a21ebc24687390a5e31624d8c10917b11a8e32c8871081e36cc12182ab183e194c2bf87630eb61a8c4d84c1f9e5a1b6441182dd06e6006468d809897b33dbca4b8853090e307c9e8943d091a3dca32ccbd90db2208c5938659038203e436c926110fa21c423d840f0eee0dc41b7836d13624c8c5ea872f0f5e300426f833b1c5a1fbc34d4e2d8fde2c12600c1ef1c59196636c9261164e11ec20783b1075650c41b7837313624c8c5ea873503f60a9c32c4bd990e211ec04d840f0db22c9c9308bd907620eaca1893b506de0dcc4d88bd503f6071c0f3818b09be3dbc153949719261cc25ecc09b0db249845938871081e06f407c81c116860dc41b7836d074626c409f8db30d5e3dbca4b8bd518c207c25eac6d9003251e48e643bd8e8a027643d8bee81370274058859b18024dd404d43a18e860d54161439da60a4ba204dc39d0133026404d439d813a1b6c41140b1881e3d849339376813b0ef404e83a101620e721d0c73f0b36149c3a1921d13da0e74394810300aa2f6204ec74506e60dc44108bd500f616543068103074601541d08c8f236a501404dc09d01360062647c40f0e561c9c160834924410e861b9837110420e84283932312792f5693387450e860dcc1b8840f073a04140818b2700fa01541a78bd904fa1cac02391b50af600645ea8881095a3a847aa84de97ab13a40f081c2946b1a4c6cb43bd873a0e8c1b88105164e040c07e86d9081e57545ea83bd146930463ad872e97ab166c51ac07d00aa323a1dec6d924c201ec2ca92210a0e1cb402a82c6873b1b641de9261073a3fe42078fc927ee4c1c3d687c524410e761de840f0db21e54593806b0f3632641d894311d2e0dcc1d0839d0c1a13f460887350fb20a9c51a81fb0cb3071c0f384de877b103c32c83bd17aa46ec593806b0f364ed41d881c71d2e0ae426f81e70979196639f8743081e3f243ed827d0cb21b643cd873922ba18321dec3bd081e00643ec8bd5164e01acace8c99037650c46bc8373074215ec7a14bd58e7e1d0c2078fc90cb33fe43d643bd881e07ec7fc90cc82931b643e28d0102922f543bb878d0f1e1e444518b0b1c822ac41e7883d150e11349c68355077a103c270950903f62d1c32c4e4197aa05243a187c506aa20543c78b0b1146198c57681910b622c2c331865b15d92f560a487430f8a4a320a4c87d161637cc45187431a021f1436c896100c61cbc13c866315da39045ea949b029139063318aed0032390493693229c83153c2818da89be71d0c1aa8dcb8b221f1436c88111fb61cba2c8c7c50db21e4440885910ed936a60c5865a9adb06e4a404d0184fe1d0c0314837883e18ec41b4cbb8e9a18f494480551b960b2264bcad30cce2bb262ecacf0cce2ba23e8c7d10f9e0062626c57d0d42194a615c6d90f9e21dc6ce8e150b760b7490b8b6c80c71b640314be581c22b525eac0a305ba578c3a1828896f7138c27388af1e992d8617e83568a031404011807b20792ca686a865314421ac4920859b2a6d2816a25918b0cb527165518363151d27061ff90008c2b365c30a8fe493332f947f249698462002c4b98393036a3ec24aac88720f213b4300494f8c0e1dd24a6cbcf1c0a09fc5888b6b03d60f6c2a59336928303844a0876f0eda39ec03d8e18928303843cb87991c3239ec3ba491d8ca62884af04919807a00fc17489ce8e67213c19188528dff1d14044453f88262f32140c59b0c09097620083aa82d31814304859b143102c60828b2680931ea437f904e803b21d47828bab24b60aea00cc01912aa) (ReplayFast.packedGroup 6 0x1824302865b26d645dc28e8a19087a057c1a3419f95f22bc43628abd15b6300c90187af0bd62b9c05a910706fa2c4c04c40b593e237c2012c07515f22bc43628abd0c7a2a5c05a837706f200940cf8adb18061ebc589c9ed0c09067e1ba83770ea22d0431e8131201a2c4c39b92931e6233a205aca9710463c1c71f841f234a04a405a89631196067a9f3c01f02524a1a96dc3751aa33c1c4114075a5b6107c43d8d510c7a01d4a4080f70c1101d631e8bf500ea2c0c3318ae726532ca43025323811602343df53078cde2b326a8cd5125b73ed47b288aa8fc312a443187290fc24ca496d52b786b6207a623c4a309c501d603a8c4710ea01d271dc12b256d01d631d807518f631146a8c87b115501d6983863b083e2f345818b051f7601d47008d478c76107c41a8d51004e351c9f39421264618c496c94231c7501d65818acd00ea199c5734d51a9021c8cae54b6b8a963d3250ec0230a96385a059c40d0c764034589854d0c5607bc05988211aa118ae50e862a816718ec589854d201a07bc6a88b6b06ee0de4059550188f2137a315d3230c563952a7bc1ef2bb153ce3a6841d034e21fc1aa8cbb014656925e5c637179548e631b92389c0f20847039480a9d732c426692e8a9b74b548e04259a962096403d85b6a2fb1d14205917ca98f53cc54754af8c7a3b2a013c63b025e009aa4ec7450816579402a917da2fa32c41828258a93720841b9c37106e55246af78098a9031b6c36e8098a8f3152c78d545f884248f2a1ec7b91f35503e7308294a813536c52a4d938d56364a2ffc5ff27eb1f743ef80189b1718b431881ed1e62362c35a53538dae4d4a1b9c36d06e64c8c8f653cf8a9e140c0118f431e3d3c761ec83d71e3a007c14553cb803204b42538f8aa76f07b493e5377903217ac55b8a631522550c572528395c217ac5765171a87a2b4a66ec65f1591036606c8098928f2a244a38aa08fab14bc66e42d780321ac43ea82d682672ac41ae8a86808b04cc0224f9595b21a4c5724cafa2e22b8a193c335064e203a58fc8751bb91f4e43284ad003106561b68d15026238fc7ca40e7813e32ba052ca5707e628ec1f38f7507c2039c58f8a632506296c14a887709520294530819521be321a052c4a90c22198c5368d95014a1f4a941cf75093a0f8452b83f314760dd48008a61163e298c9408f63821e471a58fca5707e628ec7ba83e101c20a5452d8375093a2c7c09483d8963f03847ba8a57052a296c24e80e7163e4c540c888a31ec52c7e0708f7514ae0a5452d849d07c20fcc51d8375200211348cd846b14da20f42bb877701c2194c32d8a210d6e170c21c877081cf295c1f98a3b07ce3dd41f0937701ce038414a8a5b163e29b423589d1032206645938f639d260a0ca484b1f87c23dd452b83e707e628ec07380e114de4ddc14a8a5b06ea4004530868914d220946b78a6729ae38fc94083d7003204a41428f6329222c7c33794eb14be578c290875681cf295c9bb8a6301ce04c499a928114b60a5486f8f8b066a218c43893b681cf298c52b928306ea296c14a80e7276f198c53640e7a6ee21c46ca88630b861ac40fe80e6a507298c5308a5726ee198c53693b7052a296c2359282a76f21c46ca8e3f27134c9c431528394c619fc53482fd03e631d452e42fd86ea137c18382fd08850c1e1ba8357064a110a073c4e709c64ddc18380e725064e244318a6ea7134ddc04495a314b54dde254849d14de022452d438d871a18023e9d2230f9a1f4c8e58f8aa6eb120c7c9530f86e24c3a827c415209d38ce5d58bbf1c6600627bfca791efe1a240708a8690cf152c433536186e20dcc04c53438f5e3d4207cc0f901314cde08781d2a64f170c358530f86de0dcc77c84ff01312e263698b888653138c274832906ad4c1e3a2954ea5fb0df404c52b18b7e07b400c435184fe1d0c72c927903d62cf497e92b70dba47dc09b8129256201541a88259058d4b862049326a5ab008c36e8fe2a4eb0fcc1f28b09153a21fc944525baa762ac27cbcab114121b4c7cb92498e0a1c1c2918521049e091403e809901f618227cbcab10dc61ddc7cb83cf161548e620e8834a4570e0457b841d24431b4c8838bdd200e0df4290809881e3056c0ae80bb01e135b6a9087351fc64eeca2f4d2f8f921f2c00c4c6b8a161c2a5d7c73d1a5e2eba375c0e907e61df4375860118d620746b646eb81d20fcc4b986eb0caa0e6c0dc91d28b431ecc2d087eca42f1b1436482708a1f221c2878b34a4230dbc224520f879e2a1a902c76f0b7a1dca73cc7d91cf147d63b787750b2a16028f7c5b90ee9478620188ca9f8b12bc7e251cd8a9a578c8c7518b8c7a47d28afc9ed24d13a6e74d8f58a2af56843be9248a2a72af45608ab923262aea5a4cb49242145163568018a1ef47c455b50f381f6026280bd19b08893346347913296ab22b45aa8098905b56ec57e419b8c7620b431b806d0e7a209c1b686f5033633448ca92870132094c38086290a0e409480b92f9207b4a0c27350259986080280bc57b2609404617190249fb71ef424788509f931b2c8084039895a12ac01c4fb183be071a7a6c631276e18b2791d0bb1df71c1c38282530a4601f2771c30d04ad39eeaf1956c9c831b643eb894f0f0d38b634d8b049ab31b6405187d92455304636c85951c323042351c6a32712)) (q (ReplayFast.packedGroup 6 0x3b7478388c101c242ec39e8823129e087c1bf818f01f6195c3048e351f961ada59bc6d308423b7478388c101c21e3485d81a50eee2cdc0a294cb0c7235641489033079e2a1c53c8c8314e140ce4c78a0f15562ac45398a9f154633fc41e87b908b219ccaa84d59852a50049e98aab13a62a7c3448cff18ea1edc3dc923b14012cde07086d308423b7478388c10f1a42ec0d287771ab2500414a8fbb131e283c4e98a73151220f422c8e8b239e4b043398b369ab31e6423687970f2a48746ac821f1a4d35663cc8edd08423c1c23690bb0da6356404c818f01f6195c3048643275e49b4ab648c19182446404c44218f2a449ca9a879501c23b74ab78edd08da108436987990e7a253c85d834d0576062c5bd94bb0c812dee20e8fd2884310843ca8edd16f5253e2be87d9129e54825bdc0e12add1086893846d01c21e5476e87990f2e1b4c90e956516f62c2c583842126aa20d41a688231ab20aec81995a91f9742ec0c58da90cae1d6c9d78fca9ab315f46ac51278f2a559407087950f1a2094440846d1dba1e6485d87970da62dec5858aaf15a24e8c1ae921d1f3e2c4444692610b82010c8198a53236e07ec201912b02c940ce13f8409129a2b7c618848725c13e7e5578b0b286e2a6c1f388511eda1ebc6a1c25b1f7d2dee3ca87771dba4faa236c7950f1a3b7485d877708da209407088811f3e350c07093a315fa2c2c6b790330cfa121c5bd94369a8703848938ab115521ec46a1512781c20f3c5438a7f1396261c50391119ade1a346068cd088db1e543c68edd0eee11b47cfcb031f3e2aaa236c795217611b488880e1299618f431c8b0915f633d456e446d88da1e54888c1272a6911b63ca8edd21761ddc3698f0708da449c8884b7b8cae100c0dd8b7aa24f449c31b94031f79449e070912715522bfc53f93810112214c243848d083a2a5447188c10131449e07091271562483c585512781c244d48ba446d9dba3c1c07087950f1a028c893855122d6561476e877708da3b7478390bb01c245d489a925b150d45d65588cf5154545ae31b8e3529664464a2c51358f62213c590867d0cae3ef40c794c70aba0262893c77722232c1ca3e8aaca1133c1c7f3c6d31b6e564c04c4f9f879e2a027cbc3e11f2e29a46538a9707da0ae45274f9787d60fd454b9135149d3e260c780989e0f15fc29093e49deb3e5c5434edda176064432d857f1c8333cc5ee4e1f8bc630a2679c37b25f9159e2b38a8106b211ec1d482291036211c3bb86ef224d24be08291688acf0d641ae8aab06b62a5c76b8871160a27440bd849d1c6211ac1b0835f103a27bc4d588470f362c9c6ef8e9305c206240c68ae70132006434184eb0b3e222c49781a98c9e06a42b345f9903217e43764b138c2219fc589937c99c71b641818e4098ff124c747885498cf20841ed8221250d1f8607f93b4825b01d45808611028a28ac4f789ab157a18fc2fb8e1f14d204a41f5812d160638040708b0526fa365c67f8e490e662aaca878edd28922a0428dc35b04660e5a096ca6900ea2c041f583b30bee184441c8f6510e22c149be8d971556512463f8a8082570fac1628fe719c6047c40c881b236641f47478da682532af43088145145627bc4d5812915f24dec0954129952e10143088129160a03842548ae7222200c4087852f19e6232c6138e5507b20a1c41083791dea198c58188711b2a1f847c48e7b177207f48b541298d12101403a8c67021e04a44278623025a52043d7852f0a35319e4658c671f7504b63688689080a1844427862322221ebc297872f2252214c68294f9090e04b44658be31f7504b609681292921387e03a86110c7e0d1c5c28b0526fa387c54b8eef84fe31c495f84cb1d67043c42787af1d663a1270fcb85160a320c70f83b30c222e149be8b050bee01d45808aab28922a041f38c7f86b631fc03a8b011502051451589ef0e663b74a3d839705ee06e42318909121e22c446c90889dbb1ccc86581b701de22e445e88b111aa422270fc611170a4df458280751602051451589ef135619d472487331b2e19cc8598aab28922a046a8c3e706b6300e22c8edd10792e160708ae7237648da5afc09b12d90d1e55e937b15f218440a28a2b13de26ac095c03715ce0384582937d0c2232fc85c8623103217bc002871d25561ccc5af81d71c3d01d603a812b159a049c32f8ae682570d1c622807515f218f455e841f16822c1441a80250e961484a7c8fbb15ce00dc56d812b220e3bba1a3cfb5180600946228057234a0d1c31e918b1052354406d8101152e29a45408f0721761c2c1148b849e631ebc38f4d51a3c63e7a601c7f500492c4e0708ae6868f18f41a38b131502040c3054b1387020d1c8d2863d081a20d45898b05004a1d2c96d8fba9627103431e8e0c868f18f42068e0d0c7a103441a80250e020df4540874b160a02241a38aaa86fb040c9f8434780ea18f42068835004a1d2c1ba93e725b5067e0989176804b18f4731918b299600920afc63d106902d686a8346804b18f494f8025016a057c57388231e0e258c8d2415f95022bc403a8af902be2b6c2f5920282bf01d46a8812b825645dc8d240b580ea18f45a08a81004a067c41080b50c0a43540af834793da47f43b6415f9e6245d431640b580ea18f45408025033e02d420f863d220e0df4777857f2ad2) (q (ReplayFast.packedGroup 6 0x2fa48ba5293826e45da915cf37154527665e689d8a3a32aa473b8a5b24562aac8e8929314822a7c8ba8b978baa2e5a949cb9d243947465a08a9f1cee296c5448aa9148251ac8e8522ba43a1d1c5548e7714b62a2443f8bf9154648ac31e8bb69cef107473b887f243a1d2c5fe8aa3243a48b43088aab22ea2aa273bce7724394a2e653942f21c649b636a8098a43b487492dc0e1154a46ec91bc663155d48ae520946b153d48769158aa3243a2aa45588f7d131e283c4e9887f1cc23ed452d8a412af62a7a915d21d1efa18dc9e0921d1cc2296c5548a8904ce3df431b8aa72456043c8898630a45748745548f7d1512099c31b887f187220cc69983e10789487655494d9241f398c5574f8b821e3e2a8e8c01d15452e8e43f8832973b107c5ce874717452e765ce8f7d9542049c7be4b9d9556107c5548b4122ea217c5ce89d9955e340c4ec51b3953e00dc55151a581fa2f728b5c2311aee465a698c73d1a6256fa735c68d0d0239ac55851358b5a44d28abc5d519aa1fcc2d19135863222c2899d361075d44ae3be823520a9449e2ba8ef8884f0d5443b84a9184e449c21381df258d449e254840309c1437ea8991d0a15348ec0fc508986c2038c1cb4d77903220746bb450f9eee1bbc37682310a1d061e022818701b141b630490439e7603da819c6370d611c9639288229feb17545814fe7aa22566a7e5c06722ad3f162fb8ff49f3f206c8d945a18d8a16825eac02317a925c607089709f2f1f2cafc4f0b81fa51326bdc0e11af520fe1bb883e9e074d84ac74edd8766437a671c7d719c5363e01193528c270ecc3094c8d86ee32324e0cd8f19e50de61ba8fc483470db44e041a18fae34da07ec3770341026607e8098831b063404c4187830e02620c9c193013104de09b809881e703cc04c40f781ee026207ac0f5013106660cc809881af035c04c40d181a20262067c0cf013106861bc8098817302e404c4021804206820cec021033904fe01081a28217008409f401f803e042a711c01f033904ee00f813a827b007c09e494194da4ad4560421f94a629b49548ac082a7091482440d59dba087c2fb878d0f2a2c0c57e803315d628cc4fb89b3217606943bb86d30dc641b43d795950f6a1ecc411866106b2035431c8a53158217543f9833b128219f435586c1007207cc0fa8b171d6e2cd4762833f05e20bcc0a98a6d07263bd454249418f1a1e54aca87af1d3e12a471184ad1282541206ac6d3104600cc3cb8f3b01aa39042a892c5128300cc3cb86d31c32250411187749deb103ca804edd8f2a00cc5758e0b15be17aca1f46a78146027c35886a69c172bac33f8ade9a7734ec576482da8ca20b26dbc79500663fdc07dc1bb0e9648e43c68795006606ec20e922d01f6198c4a7cae715da2b9467a8ad4923b107476c4865a4563bd2183ca7b01122a920ddc78d0f2e42ec432891d043e356c4a78799080e06ec18386370c0a1bf441a4307852a43ac8ba8fba8377101c24e94e7233606ec18384de9b6701d45274d5b90ca1e546acc03328a533c65e28ae4923b21943ca891d0066253c14a94531fee33c44294d3b95ce2b9480d8ab699e300cc7b786370c0a1bf49108d5a923b087c43287950066253c3c68777123a500478194b8923b1e343cb848710ca00cc3ca87770da6466c749891d16062bf4aca906c923b514c700866315ca33d456a8cf10c6e3562432c795006624747fb42bb90ea3c1443088650fba12b415d491d8da6247469d88230c6e0ddc1bc8d598c0a14848544d3b9a7624744a787990da637a4411911906f202642909007104e35643ee875b0aa61bea6acce0b10c615ec9994d3b923a21d45d94b7d8b821dd248ec87512392d6e5ad813e923b253c01987950eee24745be886510c619f43d787dd0eba1d6c993855303d21bec69d8f0b1ab233cc2254d599ab229d41e78a9e9ab344f43318ae49a772bf454d8a6d15be2b0429c8d3a96fb24743cc86d309463c1425680190fba21842dd8e0b10452cde00e86412819260e6db8db2929f42ec3cb821f020a104c93390430761247631b8bf90dfa181235bc68314c510863418a48843f1e540198ff681f72c0c5858adf15fa172c575403381c23b7407d821f084242240194421843e03ec76e80e10f321b4c39e8db7129e104c87180990afe247210fc0fb0da635cc10f80e101f61e543c68edd0da642246db9593013222b433e82bf2719087e21080fb1dba42ec3cb821f0cde2b3c7839509020a1c0ca0a421f843e11b607080fb1dba42ec3ca938d1e0e5424082928b0e062df4304421f81f63b743cc90bb0da611b43378aa11e0e542410f94f9280a253caef446d81f61e543c6879921761e5c369846d0d6e0fb41f5898314d248747cb498381f61e342468777107a30346cb8429089a260c59b8cd1007a00fc6c34b3793fe011c501498392fe011c4c1446d8f1a11b435bca971416273c4c591cf181a3a24899446d8f2a1e3407d90bb0da60d8c2468d9716423f9421483c10cfa3a3c01e825b115a11b4a84821f29f23f8a236c8ab0cde265c50b8cd08843038407d87950f1a3b745858aaf286e2a6c1bf8afd1b2e087c9c2437f96165654428421f8da63f9c2bf88ad0a964dac0c7d42316e103ee07087951dba1b4c23684211e0e230407d8b37160e4e8c7cf8a8481f71b4c23684210f32) (ReplayFast.packedGroup 6 0x3d145698c45153a505c9bf8d7f0049505e4328f4515a63114a008ad30c764dae79d8e40a697049c7fb4f458bee4e3442f88659cc621949c64e9ba00e049a432c8651e8a463c31b8631027217dc5d98407278221ec5fe8b0b1d364bfc36c8d05225204dc9b594529d37184474d4f4590ca18dc2fb86111e8a2ecc20393c110f62ff45858e9b9d361d427a2c86524d213f48ea48658c6e18149a58f450dc618dc5fa841310c93d1631b9417231e18c40f68f451c69505e31b92691c6a4354a0b84fd0db25084a258e6328a551f631b918f0c6207b4a3e4865950e2bdc39e886517e9548e07b86088b7b2a7457085bd1032550a2decae1235e2a722c0c76f0ee616f42c0551d888612c42578018aa1f33545825505882e3b6208bc11702262c6aa80c5091fb9057e206815ea9bf1b448d154c381320eaa9d6c8210dba1b6c04c8d3ca5eb33cc41151eb813227d28efc6db0dba026219fc33f0f0233e273bd26d0def1bdc3054d699cee530a3afcdfb223201d43af8f1f0dbe22b42bf89791442281471a86b08ebf03f44118d690ebe512c8e8c60d1ff2149a6b4d10301fa44640708b0500ea49a4306944b013252542be8fbb21921ac42058d68a207475488c80e121aa149c9f6929300f63cbc79694de9bf70dd478f8dfa939b038485894511b3e1de44e6883d079e263422684571b020db48818aff0f6e30341fd91d10b164bd437951d181c22bfc74489b4a2070db46198229272942c6aca8afc939b0d8c74783b301c2367c3bc8659107a0f3c22b89cd144e27ac57f94830f6e33424e6c363232630cc3d986c513f628dc8728b35114a4d9c46f89cc9bf737a488c8b5503320de432d914900324eb46fd4a1d8e7a28727eec73d1fb93ace31b863b1d6641fc25b89d9024e401c14a4eb3a0fe42c40938eb300aa41fc25b81270e8a1b641a6882326f6195cad480d7043209e48ef50b1824e1d1402a8417223e4dec45690618db22fa2803c6d910464d841b9857f0a9641848da4f6b8f8a1dba759d21d23d532ae20595e5247a53ac8be86d123a12e1628886f096af26b47b586570cb616ec00c49ad832e2d5a315c4592206467a094c075080a04a456d8d570262404c29785bf260a3d7c80093351fa218ac1bb825b15f2318c25f89ad0eaa401c6258af0935b355c80985bf260a101480080fd06ee18ac09892810e6e3d9c8584129880a26b457380e1160a04a41a3827f18e20f747598caa82530ecc09449ad876604a455e85eb197e2be4202827f135a2e145828c711d660f724d6cabd0bd632fc57c827f257e26b424391d71609536610483aca9771fb43f982f106322ccaa5cc0ef001655ca12ec36d04b908261049360890752e43d48105090618343818521226552e6a5d94b924da1c2c1d2884698e74aa463992b4a4db1b5c93654bb8c1a52e62919524a96720849b094998a421c2aa48c77d0ddd520614a84b713b11c8e391947aa8fb3d14ab585270c1551ee2a58be8a8b31b64a10544d838a111aa0ac66b114950163da9590a48f491c51e83e914e1130e26189d8a8071b646f44f1d8e8221fc20380e72bd255f491185c3239530561b68ae1080e4be460a8f1d051608540878ec10c42004c94146958bd61a5408b861e86431c741908718a7f30ffc8d853f18c6e38229f5c3b9103d451635591449c8f1d0c038835523ee1b6c72353e78b7e16e432953cf9a0a04dc1e986db0e7147de3a1827f23ed4dee35286a100310e8612183a09c7718c4316812f1c7639ea198c54b0a9a0cc2968c69d25a14c1625284a700313d7e1b68f5e99df4c140d1435390fe0db423b8353204a33ba6eec8770f9a37729a9d35303ca388a9a9c0d303ca0672999c1370c5d4bf666292f104721bca3d5c8530e6622c40ea87aaa38b00143dd91c4967b2cf41eb4fab8a2a20643788b19047208c47d552db8e7e451a963c3e706b6412a962c35b07ce399622d8e649727018c5c98606a4b71d0c1aa922b8b6220428f5d1eb29394876205894ca41f00cc8ea8b390e0d475636c88c0a2eb0f1412d80629f7b21d46644e7786da579441186db013138de0f5813c965f3ca404c49d99c6e2a844ec8b2f155650647de91750c6e39da8bacb2f155631044ec4e7793b21d0431e8e7700c53ef65978aab10f22abc3318aa513b250643a08e37154245d431b80b31f7a500c1438062a2eb27645978aab23aa21e4557866322ea2a928eac6d913b145d63a091d09efb18f494c4b2fa4b62ac49078e37154227643318aa5165e18f420f860923aa1812597ca411c6e2a845978a5b153e01348ba8a8907d22e5c55193f919fe3df430680db02b13df671b8aa113b2198c55286d910461ebc41c87e713da2ca49b0873d1ef945d671b8aa10cc62a944ec840722ea18dc71a926923ab2fd4a4c51758cc62a944ec86d911824464456857f12f245d28e8c8c1115a15fcaf1917594421ac2597ce371542276420e8745180e52bc91c925100aa2abc3318aa5165e53ac659827f099a536c1eb8f0701f92cbe4ec8745083a52bc02a911f24722a8c8ba809b19fe1ebc36c8b2f279e1cba8bacaa319fe3df64ec87af0db21cc473bc25b23a938de2fb8e3697d34d844114b9d84522e224eccf7d243a2aa473b8a5b23a2101c8628aab173a29045f491750c6e27628bad22b153d2fa690e91d1218a2aac2038aa917fa)))) (q (q (ReplayFast.packedGroup 6 0x1d045c9876ea05b0f3c3bb8127084a2b247ee873d0da233da7b5c835205a18224ddc6d91ed525de3378a1712ee28bc94189bb253e2e1a994c1a70e9a10741aa863d26dd4a7e1148e61140608dc5c48a22a50728ac9418a0b145619bc50b8977145e0f3c3bb877914461b4c94f8b87045256fc994529f87c60f9450187f513fd4a0e33183cf143e1ddc3bc8a230da60a0c46049bb90fe26ec51b80892512069c505863d07ca27fa4ddcb411cc227fc1f78a0292ef114c1ae928301b60e541f989ff07ce282c02e80590102020c02d807f253e2f041cc823104520f84a9e8a03104a19bc50b89bb12ee0f3c3bb87790dce28ac40f8355265a287c3258d6311e22fb2996c283139a03dc13b82c2a653198c50f53118e864a32941c66f2506285a94fc66f142e114c1ae8663143e0f3c3bb92312507183428490a0a4831a24360523181b60e6411486d32b7d459e3739166a26b03844f1505989e241620d8c6f30dde144c8cf91f303620bcc66250c986da34549189000a1833c7c04c5073833211227cac0e1228e3e54012500d9cc200927e3c17500313e563a591469e03009453783f11611377e54e83eb14dd2ca639d9146939b1d0c8a347c38cca044c7f3468b88a22fb21b3cd4104ce0f141e383631d2908d65828217046a3c040d28065160a1bb428486ef146e27ec3f987ed063206cc33286710d822bb4569867d0c0a0a6454390c9046e18e41a08ae111ea1a2c89a429988f645a211ac6ed0b1608d2149c111078908d658286ef146e26dc11a82371e0252ea11acb0516121bbc3768217150e0a6411a850d158508d6114847b11ae2a742fb8a37136e27ec3e183e1081e10445378a55046a261445283670222247c1e28519052633e23e1c22908f6235c54e85f7146e26dc4fd83b101b6040c3e18a55114a247c28c85d52976261408892a891af0db49ca47c388f608a411a8a6f081e24bc1d84299a1821bb210bd38d160a085c5858779161228dc4db89fb15861754a878299150e19d43e193632426497ca5d47c38ef233e418c86c5186a19cc6628895166625748f988d7046e1f0c32a808d0b4607e463a429996162c1410b877916122b0ca878cf906321b8c51b89b716520a6436186c5107a2bfc33a867305e62ccc794898305221d5c1b942998c220c6458285d516161de43318aed0dc628dc4db93630dda497c17885090a1a4d1452a8ddf156219d488e8b3312460fd414c89cd0ac21c3c2d585449bbf08a451b89fb08ca0dbc61b83af07c2103c1fd80db14de2a7414c92a902ba04440fb898496532c2c58282170ef22ca483986ec96532c2c10b866315da1b8c36186c515fe2ca449e4dbb893e52342bb8dba842f085c585883b1bbd38963698c152b7d377e10b8af70da61ddca2995bf271a08a45858217160a2c24561945315ee3894a7c85d50a12158c36987810efe1ddc51b89b70a42148c7ca8ddf113619d459a4f958452013453791a3049e0914543807d07e62e1c7088f891562539c54e4ddf9612295402782911f2a2a1ca008e111bbe2a727cac6d308224d847918479236138965848ac30baa2bdc3698b0b0f021dfc3bb8a37136e20eca29938d0cde19d414188a50e0a1c2c306891f228e4b6c1148ec523aa29bc54e804d1c2229540818a8688db135c0f84217842e2b0a17fca210d62194a10bcaf728a62204a8787af0da6085c23693e2842f2c1457b846d05062c2c67c833b08da56fc3b79241042e0bfc4d8807d1c4a3e2432b867d18ea07cc73a81c69e2f49b47914f0f8da600ccadf4df98d9236a61b4881e9aff09fc16141af846e0fc40d7949105e647cc0284d6b838a36a42bf80d8995f535c6fc83d8836306c40da815c8c1703dc3054c15848a093c03e8f890cad16f68558caf1f2a1a4c8c98aea86a72f64073868328ca464c572419f890e4c42073c68315cd00966b58a8714de2b0c012819f1e2e29547e38aff0b7a0db42098d7f1e1e2b8429c804d1e6e15842af8b050b8e142443f822701ce305498284a711460d4c03e85710b3935fe5618d7f15c13f1e7a28df1a8321b647319453104636e49b0857f165254246f84f17882629545618fc70da21cf45fa8f170c813f1e57f950b0b793c5e78b8f229ad735ac7318b0a9ad720e46b58a6f1586067c52a804d004a2b847e393692aee55327e3cb050baa514c79b903b0066540457f4d6b958600945708a6f033e295457b8e631ad64da47e38f6f2506186a7e3cac314de067c52a802515c22bdc7318d6b07023f1c57f85bd1bf650027e3ca6f046e067c52a83ef158601343a0806304b60a826b5cb0b07de013458285d513fa514c4ec8f370ac6158457f85090a5e1b644f2c9e525e92e8e3a88d6a833f3d140cf863d083e2e8a6adc5211c81067e7a28c450c7a00947318b0b033e4ee4a2986d92651067e0cf8f45188a2a745438a6f07c6500420f835b0c7a2fd46ad86d31c821484305870b01b608a41cb419f833e3d16731938c9aff2bfc093932c9acf40146b648658a123e6242fc29513b1067e42f86d9033d217e7e3887f02be1d44369819f8c7a37a494f9400804b015c432863b1e8a2b4c01280b3033e10346ab8d670262403425f81e30b7e1ad446593e4804b2194012885f161500964328f4515a631145438a6f153a0f8c31d8025083e2fd457b89fd13b2351c7ac402590ca) (ReplayFast.packedGroup 6 0x25dc1ae89af15d22bcc9ee82830da64b6c38382291c3a0e640db8895115222fc47994b907ca230454c45dd92ee0b5c72c89af0c562b3c2ee88ed10d219e45848c5d08a60f3c1ae8a251c4e0e642fd80e30dfe207c108842c9cb3317431583cf0ef230d46af8e5915a62894788ce27035a516c18d8207239223c2713c02d079e1de4229858f186a25dc1ae88951152389446788e111e6207c11e831b0192389a72ccd5f005a0f3c3bc84530b1e30d44bb835d0cf21774454886911da238418d86ff072a0fc411e800b1c4f081c9ce46ff8cf20f3c1ae85fb01c6207c0c281d50dfd357e229862b079e163c3bb8c3512ee0d741c08e1d07320f841f883f3005606dc05288951152229446788bf11e652e42fd80e3103e1bfc243821113f62bb49e2828301fa39649218afe8423123c24882111abd1bfe6e78c770dfe084262ec45305ae18ac1e7858f186a25dc1ae86470cce19ac62e8ad3132e276c44a88a9114a22fc4798a251c0238741cc83f32971380633583cf0b1e25dc1ae8e011c4d3aa68678dce8637114c1ae842d28b60c6c8674e279c4a207a688c6c515ad2c6e4f989af16352e4e369941a971f1d249464b878b7644fc3854b738e920d5420182ca802b036c2fb90a3017e142430480ef156e051432186111166003c00a823c8c570384331867517260b5c7b48b8f1e2220e47fb83810c562e1c1f883e707e602945488a4916e612a47198c9b156e2b94431944f0cfa1ebc89e4b878da6267c22983cf0b1e1ddc4bb835d170e0e5497182f9017e148c2908cc50b0221a4688462b971e03842298f110cc61b4c33a899f17260b5c7b488391fee17dc1e7858f12ee0d7440f8e27170e0e54971862b1c4a142445488a5210a2adc47988bd0baa40eca5c4e2781c220e41c083f107ce0fcc0528a9114922dcc7198c9b156e2b94a27867d197d38063258d63040e516a5c9c663107203847fb85f705ae3da45c783cf0b1e25dc4cf867517260fc41f9887715ce1e0459a88a51136247c0278ab71ac317547624b9381c219d44cf883908a63fdc5c78f110bee0f3c2c7877712ee0d745c3839505f222a44528cc511e622f443494b90da645ec97185230a4234442c04b8f81c22e4c43b80e11726198c1e787c70eee218c2438dcf059a1dbc36c8b8f15ca2eac01c4bbf8ee20b346b0842a97270f3c3bc8e0085af05445df83cf09362e4c3bb82d71e263802712c2f925ee459a5c7ce2510c10b5e4398b8f0f8e218c24381ef1b9e0b343b88c190b7649a416b4151893605447ac4e2590c6121c0f78dcf0d620b342dd877089372efc0a880e1004a389c7128ea9093648c457b449b81c200941a687450f8a32549f3930b1442126c2bf93ae9c4b054407080251c4e1d14229835d1c4a3daa713cbbf01c210940938e251c4e1812712cbbf02a22bdc7129231a8d22c12712c63d14aa49d40124bbf82a238945df9231250549d693a8b8704524ca2941c0e1024e18f452a80250e96114c6db86d32b7e1c147968229153a0f9470e5231977e03840a88e251d6600943a588390da24e3431e805514aa48c454e83e5170e08a40198706a46303846558024a397148c2db4bbf8cc62efc54881511c4a3d6441c8ff70c6e18f455b944f149221d45968a6328d62b94816c73d0da2347c15d8f97abc653da5dfc1511072514c5df8e249e5b14844604bbf880e21d491692c3095221d441c8ff70c6e0aec5df87dd90c657a43ee91ca9c4b114c1ae8151123a009470683e1072a036c07088390c123fda62dc663030905460a88c5b173a054462d87471726114c70e83e117fa0d741cc802b0dc60f3c2c786750cc61f9c2fb884b12ee421487e82ef09221234218817b017a061446688bd01de0fbc7128ed3a18a2a42712d54d0a421d1c32b91a51da6296262dc453079e163c3bb86750cc605443f38b9312ee0d7462d8ae3134621fc84282f921fa0e6424680db15261834072856a98b70f3c2c786750cc605445c989772332316c4cf88a9112a21fc47988bf1c4a08a411b932914c538962fb845306ba38741cc94b907ca0fbc548928914c5316e1e784530eee05445c9835d084a0a0c62d839901b6183471a80e50a4e43547cb93ed00f201ec17f865b1442170c96b82e51831316e1e7877708a60a0c5c991990b1e19d4331897706ba08a40168237046222a444a88f3119e2fb40bd86570cfa365c62d9119017206140458491059e373a62dd32914b105465c9897708a60f3c2c781510dc651a48cc8db31356198c33a8ae7115222543af88f3119e2a5c72b848d07ca373c5c3917b219e1bfe045818482a30544229884b079e1ddc5c9835d084a198c37f80890e9648e44a792310c1a148c29086d31c4a1c1c7978f2d2b711bfe41c884b084a198c1e7877717262b8c5778af12ace0a0ca33910324d233d48554151879e1ddc5c983810cc60544571828323aa2a4c24686ff0112462c91c8c5a82a3114c2128663079e1ddc5c983810e7a1b44383918b0452015470e83e117ee05445738db31f7632ac1f28a9682a32e4c22986d1079e1ddc39e8707045238741f08bf706ba0e640158675084a198c2c785f712ee30d488e889511da22fca5c83ef07ca054439e8fdd0a421b447f1902d298e31d4545502d8da209fc9078a62972719bc83f8127084a0f3c3bb902d28d22b3436c87c510fe)) (q (ReplayFast.packedGroup 6 0x1b6464a872f11da28aa18dc0ad063526ee7d3867d0cc6287c4568be8935b28dc7d386891d66286a4cac78d1375224e7318a2e85331f8414c486988f6211a0f5c1eb135a28ba0f5c99503d60f8444986d905220fd41f583f113fe282c503847b276a3aec1b683a9164e38fca5b886911121c9c7a8439188f60e424d6ce63132b07ac02d805d00fe0204041805911262f040568a33132a28bc3a08a2b06370c6c509499587ea0fac1f889ff1416281c1b68e3f14663e9c33e86630cde287c50b944928dd07ae449829103d611ca4b8ce63146507ae05680a903d6096c15148ed8f5e427a0f5c8ed145e284c0f58a0b16860dbc5078a130db202a405785610a5e1ce43c3945d004910063068a1683d702a4057836d25f210045c581eb221a2222476c893104a0a4405680a90546096c3ab86d9015202bc3e288cda22a1ce245cc6d90a961ce431693090c61224e37f873b14561cf451786d9015a02a44498a0707e20a8c12d9095213d224e509873b11721cf451783f5112627fa45cca2b0db202b405480af20ce158c1148509189e1c2a449c6ff0e7a28bc1f083eb14160db48a08e3f11121ca4142828710d200641d683ab04a6119493382e50ae21dc2444c6d9260121a636c8729050a0a1c07a80190af61db23f4cdb9140d1bfe50986cd8a5e192e05480af0ac117ee89b83408bbb2bac7748ade89f318342848f4e842f009410b445385062fa2218c6d316490fe61b6929087334d8405843359ba2098462585ab0a810b5e0cc865a840f15f410394fd003103ee2078c36811703ec04582078dbe1b840cc88210ed615dc8cd844881f703ec6dd808b0aee15f48cd89ad003103ee679837b0afe25c2045c88912e10096012808b16f63d140458025040e2bdc3a580fb0da64922103ce63201a2c14585877915fe1b147a2808b1a561812045c2070676022c012841d0e8a4944585900d160a2b0c16b8af706371de467c42d7840e022c7a286d9004a10743a292510c6e35647ee87070a420a9c7f1420781163d14012841d0e8a18f402a8a550bee327465882cb05922a7412d8119040e2a1c1ad8eda840f022c7a28637004a09446f8408b9e8a18f402a8025083a022c43f835517ae53cc19a8cba81173d142fb8c9d15862bfc31e8a55004a398c1038a9d01162a1ca2982590cfa4f3212cc8ad0ca64d842bb80b0840f3d147318025083a081c543836d01620844a298dfb1e3e15dc794809927ca3fe488142118e964a2a103ce631616514c6fd82d715610756abc94ad0d46537a0c2c41d10fe0d543a68bd71a160b2c10a825881172bfc52a8a9d136e28dc2fb8c9d00862b0a042cb570afe33ca021c53902320f941748cd922fe4f3472e9548800f0b5c315800716120214229835d1e020e540218a6f204e54f4016818112ee378c1e740858cea0a44021802d12ee114c1ae8663079e0be42c788951c4a233c40f808b010a002c10387e88117010c6e78c77040e192c04240078cea0f3c229858f00860be4016897706ba225445488cf11e602241488e25103e001c10880850016081c215843109220612042c043079e0be4229858f12ee00b445488f3112a233c1ae8bed0192061404581d51d51001e00380850012198c4ca42ef880635fa108c043079e0be42c7802d12ee3804a0a40bd81a618d2021c35d08a60e64015818112ee0f3c2c781b700861b8c842866f06ba114c1cc83cf05de10c405e90fd03aa06dc70e821107e603bc45c886918b508461ae845307320f3c1778431017a43f40db8e1d0c560b5c5848acf091a084407788bb120628941fc421186360f3c3bb804305ae1b4c1ae90fd0c562c242468a99091e114c1cc82ef086202f40bd81d50422036c70e83e112ee05141f7805514d62dcc3a48d01048a1c14ae88afb0a42207c36686cb01fa2c6c06c859f085b011400c421180860d742298399036e0f3c70e818105ae25dc21285fb017e084417790fd086207543258185119a22f407783f307ca2b3c5748a990da63c1c46042118dc606dc2c7802b2109010e1ae8453073206dc1e7858f0eee0c6c0158e1d0c560b5c4bb82110bf602fc27c80ef07e60f941f789f316122bcc54c8a6b2332340457d8043085a2dbc7eb4043912a233c0bd864b030a2ba40e482830cae45246e286b1008604dc39b44f988a60f3c2c7862b12ee0d7445c88bf10d222548cc82ef21fa2bdc21884910c960612108c35d08a60e640db83cf0b1e00ac70e82d712ee207c10883f301ba27cc57991f3286908461ae881f079e114c1cc81b70b1e0c6c0158e1d030218ac16b8977070213e457989e715ee42141f8942905de43f40528d0108622bbc05e86cd0d96223c44988cf117e23cc108866701dd13e622981b7079e163c015897706ba46648cb88951152233c45f88f329722fb433386fe863706042298e1d05ae2c041f98a4f07ce2a5c1ae83990c5620e406d88ab0c1218e49be812883030b5c4bb845306ba0f3c61a858f0bba17dc47686470cd6060470e83990056225445488bf11e652e41f98f68830323b4229862b186a0f3c2c789770cd600b445488f30636060432588e1112a22fc2ee85f706ba207c8b38291144a27ec780909b072a13e482c94b913ba2b0a476c62b070228444768d5f079e1de461a8f1091db10941c082d70c560f3c3bb877908a617742fb858f186a) (q (ReplayFast.packedGroup 6 0x1d24054825b024a282c12687a11da20c9c40b85970e1a09141288fa7051e281c33e872d06b6380a054c1eb015102ae30685230a42120489940a9942602a4057910d1f4e19f40b68a23143620940aa8a030106020403f805d00b2016c4e489b5214214240558a170cbe19bc50f94f51466451c64f86570c6a28ac6c780d30f3e32a2055ca1b049a02a4055862d0c723224306416d9436284c12680a9015602bc0b68561142e14bc316863921ba18d2239c1eb14350c6e0c6807c83d71f847d34125824a286c0f581551406284c18d8a270d9a2c4218dc5390c9504960aa8a0308060494503824d015202ac18d8a3312ee283c465923321b90c6e3908843145507ae18d8375141e04945038007146607ac50d847329ea19fc7d341eb8636016c02e807f0102020c02c8bc10dfe07ac4ff8375141e03f40928a07049a055450180a90156001c519815b08e6043c51b8737254d07ae6ab81ea91db100c1a886db26250c6e12680a9015602bc18d810f02b627fc0988a1b238e4904a7a431b863628cc0aa8a03080611cc5d48a3688e711cc3908a2a919b16fc9824843815602bc23986c11de228da390c87d015602bc360867d1b2a3944592431b82aa280c2018125140e093405480ab119a27fc4bb8a0f02b612747e141258152020c040807f00ba0164057805b024a284c2b1850906362f040b68b3f142d0c6e054815514060ff450980af0ac614241b690a4824b0554501824d015202ac4ff872113fe0e041d9824d015201fc055805914260c6c0b6861102ba056c07880bb1d7a04923f0c67f0d1253d2390ca230e4250ba18dc9ff049a055450180a90156480486d92dc849b0554501824d14560c6c51987e110e228dc2398a0b07ce0fb450389ff08f6427c3d88a27008e211a18dc24d14560c6c50383e71416198c23994f486370c6c41089ba86370554501824d14560c6c511825107c20ea4933831b144620940aa8a030cc6287c96d8eb48fc3210c23d8a0707e60f9c4ff87e11415210e1268a2b015a02bc627884288e711cc84f424d849a281c1f989ff07ce282c4768a3310fa1f867d38083010201fc02e8059015e016c33e8d95146e1a243f08a1b142e04c47f48635178214bc6da8a1291db093450383e714160fcc4ff88cd993a28dc7d38bb50fc319f434490a6849b093442594f50fc2198c51947e190ee2e5212cc055196109360aa8a0307c209344ff83ed14161f8451980ab015e198c3378a1f142e1b0433e82588fc30d549da847b10fa324427484a72619093651b815514060d541f088ed14160db44b88a3318b611ec3f0887d192209343d3930524f61764466497182aa280c4b8848703464ba490048ed946e23b4507848d02aa280c1aa83e112e228cc23d884892e342846188509143619bc9a28a1691db05545018a130106020403f805d00b2016c6eb9449178205b450b48cd904a05545018813102e1ebc4e68db1143d0e763e7839c88e71ebc0aa8a03015202bc3d88a2704fe1b64466429f99d203f20f5ca17142605b628a90a082ab07ac9008971145e05541fa89ff07d6282c1f88a0716ae0f840f582911a2a04c48648c67042a23b44dd8a3282ab05540f5920082ab01fc040805b0106016402e81eb136a0a7c3d780ad015232ec0b68a330546099c505825b052205541fd8a0708e6001c3c686d3141e0dd424e8f491cd21db498e83df026e0b842bd801882ab28444ff807f0102016c041805900ba07ac4da80ad015232ec0b68a330546099c505825b20ce08a40558cd9141e001c503836d07ae0f6c087815501b6331a66cc37522f1284603f808100b6020c02c805d03d626d405680a9197605b451982a304ce282c12d84051422286c68a9233140e001c5074a1183d6284214fc1eb053e28463089200853f0a7c03f808100b6020c02c805d03d626d44288487015a02a415182671416096c50d8cd9142e4cd44ff807f0102016c041805900ba07ac4da80ad015225c451782a304ce282c12d80ab1422056c074810f140e0db41ef4cd980fe020402d808300b201740f589b5015a02a414f82a304ce282c50d884f0cfa2144243825b10960a44055901313fe056c08783df06ea0db414a8a0e99770a7c03f808100b6020c02c805d03d626d45158c9f8f62427a0b6c16d140e11ec03f808100b6020c02c805d03d626d405680a90546099c505836d20ce08a405583a9075e0ffc644c0db02ba27fa62dc36d08f64e520b6c291070211cc43e829f052202240b68a0e853f0a7c5198c8923fe28aa14fcc89145628dc4b88a2f015a02a462d8a07193e0fac1fa8a0b13fe309c43b80930262326c087825b143619f414f8e2b04520df450b4c9f98b6281c51b807f0102016c041805900ba07ac4da80ad01520a8c12d82670126282a62dcc89145628dc4b88a2f015a02a41f8800718b60a8c5078a0b04b612cc1ba83df10ee4edc19c4c89993e32245194c9f946e02b405788711afa281c3f88c5b0f5e487c5054c5d8cbe285a4b8cc5d12e132764258c898cc653d263bc0e9193d31760f590a1240214249348a17024e199c50f4c5b80fe020402d808300b201740f589b5015a02a41f18c8897af0dbc67d92f9042a0a2c051832d2a392d5e1f883eb140e0db45054b25943e1a0c51b4a11815202ac1fa815c91db0f8423d83a883d707ac05480af222a) (ReplayFast.packedGroup 6 0x4b843e84195830a271c19389fb016627cc01f803d1b0e0f9c4e98dd7139506164ed8b65064e27ec05989f3024a27ac0c283eb07ea0fc44e789c3139606540d191ad13c5061614889db08da273c15a89cb030a270c91a89d3064e02244fd42b588da273c01d803f054208a44ed8c5b056911b601d803f05420c9c4fd803d1b0e0ba41e289cb06b208a44e98465007600f41d7918908e50c9e19389da879304944f5874321050c9e070832682ab00f40208623238e1a241e440b38166277c01e804102aa27ec07089e30bd619fc30e4155816605544ef43c9a26a27ea15ac66f13ed07ae28a803b0082157a0c2c03b007a4592059c12513d607ac60380b3138604944f589d7030a279c4e382b50c6e276c26089cb200e0c9e32f89e2856b07ac0c280b3138630e44e583ef22a102ce09289eb03d600fc01e80b30c7635344e789cb06b60ad44e383e307890ad63a2954a83d744841934185830a101c0c28413030a0f841264185824a27ac39e803f007a2ff40c289e301c212dc4fd89d303d6361c4e741eb824a27ac39e8bfd030a278c25b86d1241d061609289eb0e7a2ff432f89da824b06144ef812503d61c3c01f80412a221b0c36289e71b6e1c7c3d7846d13f61ec44f787471712203c41882b5116e0f22236c86310c237548a243c997f21c1438393db13c21dc2092c12513e50b2e3e382ca824b04944fd818513be07ac01f803d00821c7438f881b0f5e38cc43189cf090e0f22165cbab0072218a0b6c46506de0ce466b9144824b04940b689ee824b0b2c4e7870f007e010423683e707d6272c09289c688db192c23689c68c97010401f8c4b13ce0b2c4e7870f007a0ba40b389ca85970b2c0c289df0c961c8424386ff06ee1b3480089c707c211b237fc64b030a277c1658721090e028c37f89c7081240041ba87148e4300fc020912118962f9c4f789e71012278a38ac18513be04c441080fd0a8e25e431a46ff859606144ef870f052211b414583f11a2a272a325c6ff138e11b432583f106da272a37fc9d703d600fc01d80410ac24484625871f0b8e27bc4f387af0f1a1d2440646cd88123232325c2cb030a277c23683e1260a4002165c9c30596271c1fa846d83d600fc01d8041054605b4625871f067627bc4f387af0f1a204c4eb85c70ac10b2e01f803b0082312c4f3816d13de1d2416589d6824b059c092440187ea0fac20041eb88da05b40f5446d807e010409289ef08da192c4eb446d88da27bc43e89f71652422a325c03b00820b2e8a5855e82cf094420783550e92438c16582c30b664d94807959700aa059c5ff45b3881e1d2412883550596438c23c8b770daa4d6407a805489031b546b9447381b605644e141eb93f603844f1887103d511b6236803f008221fc91289ee88db21d44fd44019386068c4e7432790fe27ba126c919139507ae33189f6830b275c01f803d00821c7440c8da282db00fc020922482ab1a2484e41259896279a057c0591c56047470f88530e660eec8ad40ad85c60b6c0c981890aea01f2054cae710f22ba2041d5a50b662052040cb21298e213a03fc2c9059609e482e405d92ea52c43b7405ba28a4d22014c05900521c54029405988e602a451781551406107402c8a3729ea21d45fd8c5c80b302bc5198155140602a4517841d00b228ac3a6887f106e2cb402a818480b3212c0548a2f00fe020402d808300b2017405689b502aa280c8c98a23135a3b62057c0a9112502b60578a33015a212c0aa8a03015228bc20e89ad1fa502be0aa8a03015228bc3a2925102aa280c054841d145d02b651b80a9145e05546048a02815302b4515824d00b6017403f8081010601640b68bc10152096c0928a0b015e26d497d87af03d6283c0378f6d146e121ca2241eb80b6017403f8081010601640b68bc1049a02a412d80af136a4bec3d78125267e02b45158a0b02aa280c0f584872b2e0f047a5835b08d2281c90881bd286107ae0568a2b040e07ac519420788d634d20f5c05b00ba01fc040808300b205b45e0824d0152096c05789b525f61ebc0928f49051e027c051933f015a28ac50581eb089a466c2328791140e1dc4103835b227e287c8518667142d07ae02d805d00fe0204041805902da2f04054825b015e26d497d87af024a1b1499f80ad1456111c2218c6f10420d6467987770f221e4c3ba881f09fe28642fc8400815f02b451580a904b60494505824d015e283c0378f6d146e121c43b8c04815f0554501874306aa164464a87c50db202a413c827d2bb6466c03e81eb143651e49738cf3031a12840fd813508d902b602d805d00fe0204041805902da2f0405680af213e1fcc3d787770ef228cc1938a27090228dc325884d1f4d192e1268125141602a412d8a3700de283c36c83c106b61fa2240c0a902aa280c13e825b024a282c1268481090e3db42518a0e890302a4435933d08e50c9e02d805d00fe0204041805902da2f0484f87af0152096c092870f178628dc99f876f0dc2565c5a5416d815204940b68a2b064e1204369909f0f5e4cfc3b7448182aa280c36883270e7e4a9485043278eee05b451580ad015e1fca0b6c16d10ee28dc054825b024a282c1268fa70cfa1a0c50f806f141e195c19381970ca61e8c103416d8f1a05b2193c1910cad05b60aa8a0306aa05b43a485b682db07ac50d81551406))))) (q (q (q (ReplayFast.packedGroup 6 0xfa45a74d8f883a48b26bfc215098135ae88d8d63924e1fa26afc069124113061bb84c09ab303f409b92869a9b4d3c8bb4d35820a3c5a695c6d526be319a68dd0bb0e1534463698f229a0f0db49fc405f896656c402f4cfb81321822675c6d919d31f643ba4cd18146027caef4cc7a9962c9a589cb1315b5331605188231996548265dcbb91f2532de2908be883971ac40e58018996319f4341865315d132762a586fa882b040c20a825129b11fd63fa8055165a3274abc951899531b4c3b64c9f84f24b5264ec25124e6105c6d7860329b132467478966991b1d241fe928a99134c849cb4c6b8162103c29190a498bb041485d4c57820a49b4a7d807c989f1b4c6354c478202071a61ec1ed1969046e3f0811b101d30061b7836d286d2ed63d891370fdd2ea63d79056973b1b5436b80f49737028c201930518ad2e2e11984591c212e2612180fa96cb346c5b24b7795ee4bec57f4b65832e195c67981ef03da28840cb8445234e15dc6c68d6b00f92d86a45839296af2b745cd867f01c22ba25a5c64f1376199437f49719eea29acab08a98858b206c1f582c512e23a3c3f442d985b201f259fcae5156e311429c8e4b14912cd6a5b876e966720543f44b299d9a2b2a592cd1115b12c765ce959e9637523c4ec42a385420a8c17889de962f203c30e4a378fc218722deca6d078f2b7c560946b14a502be85586930b7a2b9a02cc11907d20f1a004c009015d010e02c80429467016458d4a2f80b23892515c059210906c602c800903611f0e02c87c286cf002402c8366944f01647c341af80b200240d74a23801201647d547ab80b200243d541178012016408b4a1f80b252ea50dc05925f9286600480592809285e004805922ad285600480592221143e02c80090a1d284e00480591879284602c800921bd04ae00480590255283e02c8fca92ab00244aa46eb801201643754a0d80b24bc24b4c05912d1282e004805919a10b1600480590589259e02c800912cd150e00480590a85281e004805923a5006e02c801a8ecb01643b24a0380b2528a30cc00900b21862500c00900b236824ffc0592be927ee02c93708973016425c49f7801233aa4f9c0591fcd27be02c8b3293d7016480f478b80b21e2a028c05900a1279e00492ec93c7016400490fe88bb016422e44d980b21362402c059001220124efc00929dd276e0048d0693af01640048cb693a70164004936682ff002402c817e939f00248f949cd8012016499c49cb80120164815466980b2002433449c780b242fa4e1c00900b23dea4ddc0091ac526b602c8a14930b016400491dc92ef002402c8984929700244a5497180123e7a4b7c05921e9253602c911c9233016450648ed8012016477948b1801241e2454c0091f51229e02c9028914b0164818489780123dda44ac009206d224e00480591f41223e004805921f5222e02c80091fad221e00480592165220e0048a0090ab00248434843801201647c640118012004241bc009111d205e0048886902b0024445480f8012220a404c00900b22c5a3f4c00900b2369a3f0c059001222c23d0c00900b2225a3cfc00900b2229a048c00900b20242390c05911291c5602c88a880d3016403446ff80b22292325c0591669187602c8cc48b5b002402c8e9489a7016458e44c187b638dc1eb44bb8bd61a4c68e447383d24c9a09ecb8b25f212ec09e446da93e2ab2200d48315fd0f263ba85bb23e908d657f8af70d8a08d2193d0231b2e2a3a192c2bf15fe321457b430196022bec5848a990f62123442a42ef85de508c70d42ef8eea16ec35a91f5013e008c14442b59cf2300210dc6db0dba04d20f5c84f1b624f540d5cb21154906560fe812f02e5061643b8d93056905569a986308183016400483631642365c2468fe51c7a412c2d68f8d0122030447984d2824b086c07a86d504ad021e43b80e1082211941b78bdb0946021c45781fd033a388c07a83aa81670c945b0408788ca311a038c47b22d23e4c75d404180463be201fc2cf007b10ac21981ab21dd00ee27483090651002605989f3024a27ac0aa81850082272c04d89c7224227bc00483e107d6273c1b68f611145002602c89d7024a27ac0aa81850082272c04d89c722421ddc0f589f7010e00fc01d8009007a25bc15082a304520bc41a188f711ba08fc03889cf078a206c92f8b35037220f2038c1850082272c01d803d07f60df423993c8808307ac4fb812513d601044e38301224227bc02089c706aa04944f587430702055405989f307ce0fcc4e789c300e20bbc47682192961010602089c3016627cc1f8912113de05540f589f7030a04944f5803f0076001c4e982a322a2246419d89a50f461274202919b03fe137a020c0b313e6275c89089ef024a27ac01f8041256a08a411b89e713ba1b440ca4155a2420552180c00713a625ec48c415593de05544eb42b5860200620aac15513be00ec02085610b8e157c2848327056a0f244e38185016627cc01e86050c1a18e406d92a913850c9e09287c513d50ad605989f3007e00ec4068811067613341aa89c705460fc420089ca83d747fc84141958a121cec3844185832a06144f3419593b607ac4eb4185830a271c4ed812513d606545b2824d880625320cac03d064e27ec01f89cf1b0e274c0c289c7032a375c12640718da21d0c13f8071236e) (ReplayFast.packedGroup 6 0x18340808b2701164e7c9cc4347868e2b6a6aed1ff187235746daca7514fe41ec53c8f7f2279357661c81451aba36d46b791bb1cc63dbc9c1914717c936d67318afb15de1e545868d2a9abb357455d938115b231d40d98de5109e1ee491d88829abb357416a8d6e9b47075c5094d5d8f623d948ff8c551b622b5466a8777108e4e64586847f098a13442bb865b154635ec6708fd1010134ae7b28e6323fe1b4c3ca8be51f261d54226847f098a13445dc85231f3208a42858245055615d430680db01ee45b41ee830b073533c68dd8e6323fe2c245618aed156204cc5438aff1f9200dc5708c3914aa0fcc666866119e23e4c22690ad177133c657f89b715ee08d4362906b0eee207c37f88470be6205422682310725331e3d893a4988738646218550987318e46638c39108e18143048bb90a3a164c9bc80f698fb151c7384c398dbe1b84a914c1188f603344234be58da61e543828bd78a4632ea008c81b06be0d8437880111ff52f2e204935f07b52ef6147933f0f961dba5cbc6df1e812c7e1a1886d8e2a23f2413cadf2156198c5f2460b918a1fa2165c6e10c150546341867d1ee22b1c5249013152104f6054813d15d621b47b2413d90723fdc054887505962b9c09e8a6302a22b8c7da8a4902da29ec1f789fd13b22c7c3eb88ff15c905b615d887517e250340b687511a3e12b46d1903288172ef4548416d882621d45ed833902da11cc58f42cb859629ec43c8aeb0152385431589d8859721e40548b9701522fc455b941915ca04f40a282cb15aa3c749bb91af15210b2e054941915ca21cc16540a9827a02a44ec829508162b1c4138c4514912d4633a8a36904f00945a88ae728322b9409e8a6308162b1c4cf93f1156e2b547b78539130902a65a88ae708162b1c09e80a914f650649f8846515aa209c548849d17ad02a62058ac716a22b9c43f8fb5149204f453183ef02a22b8c11b8ab7009a20940548aeb133e466433a86730c9623dc8a14b51804a04f45a88307027a298c0a88ae316a229ec0128e6315d6464c572877908162b1c4cf8ab70baa1b646f492f5107a11645e58a49009a40ec284926915aa3dbc67f90e90f7223b25e5c02502a22b8c575919315ca1b6409e840b158e18f48c580b515aa152c45c918f0e531ca417740b58fce33fc3d780b50c092d4655b85d5027a00947318aeb08162b1c531899f16a22b547b78cff1fb21edc19f8c4511da29225a8c5d5027a298c31b8c451f5e29224b5c60510c314242b144178f6e2022205cfc5072200947e2813d060e20946da413d9cc63fdc09e8a491a321d3457394af15ca2adc0a88ae30816009462a919315aa4dcc575440b827a292443a896a84bb013c0fdc89d0fd104f609e8ab703f62b9412e84171a162fec5738ad516a200945e5840b0f5e3574430867d09524f34548440b99aa2b9a12ec1fb15ca04f455b825d08164a245fd8ae715aa2d4401284a91aba33545e5c15115c61ddc3bc884115d5097653d8ab703f62b940a2899f15224d6c0218ad483f7301c09ec14504ba29ec20b805503f604f43a294ea827b07ec12e8a7b02a22b8c57286c5027a4fec114860d167f1424378413d90fe097453d814503f62cfc1b6894f1e3e026413b813c967f05445718ae526e62f2c9348aeb15ce1424a3b41fb828a07ec59f935b15a92cfe12e8a7b03f62a4443a88278c223dbc59f41fb828a097453d84170e8a2ff456a8f0d0e8a30240128cff0f5e1b640fd872e84bb05440a28381104e2b94a4e8a910e8a097456a841d00aa2ebe6dd94da96f727dc30e482784ba2b5443f8ae7104e2d460a88ae318aa2ada12ed3730c6e2bac5bd8ae504ba05445719193104f21d4012425d90fe2b9a0eac5031b9d066e209874b2a9e01540ea4151833621ec7fb819b10ea00940a8874b104e4dac4ec825d011229ea12ec19b10fe21d40a8873d104e39dc0128ae713b233c46b98a9082a3066c43f8875004a462c61c882b0c6e2b544a786d102a21fd48718f2308f2041412e8f0d1c2e07ee297810c82a329ec0a881fb13b105460cd887510f6054457541fb833621fc43a8c390c6e253c5d7882b2316015488f8a7b0da21abc56a8a4912f62f747208a9106b2042c29083e50e0a42ec6088daf0a922d4400c8487031207ec0f84baf833621d45d780249873066c43a8025123a20d42098bafa4420c1a0ddc6d70da234aa0cdcb2d14c6066c55b8baf15ca30e436981bb003a2b5429c87dd1522099c798927f0eda16ec35847dd803a3c1425487dc98730aec0cd4bafa05a066a5cbca49116f2d047fb419b916e2b9c3a38831083e29247698baf15ca2cb45318825156e066ca358bf915a922de412819b1f6a209459687e714c629245d7894f156e2e5c0cdc19b1b8a2b920cdcab715d20094596870f18fa37445f78c39116e2b9c6ea819b1522370c4ec8cf1891a33c26eac41300da29243878e6f15aa46bc548836d232a1bd49438ded118131f6012841f18fa20c43a38f6f1ade2b9a6e8cae9165a217c6da8ff69b9f151c6c14dc595d22ebe596873d17de0a544ec8b2d0e7a2fbc2b592c3083e29245488a7b0da22ebc5fc8ad51ada36ee12d8ee0975f2cb439e856b175e28747204db5a4a62ba26d7d1b519e52c3e1b78b0e9b4f028c04f86b09b4716ec2df8ce29b431fa42d7826e9b2b1b4495c87069b27)) (q (ReplayFast.packedGroup 6 0x1b0226eca9b188a2a141ad8a6d07c60f1c57a91850c7a3eca1e3c6f702da137457e87471c264314730887f153629b4418841f078d13762de8a9b0e7a05b426e80a90dee2b7c7fb918b0f57216c52945bd8e7a05b426e80a90dee2b7c58584070b7a46dc13f8793a66e0f722dec73d106a16f431e8ff68b7b1cf441a86d10dee190479686d10e7a3f7430690bb020a359a26ec7470b7a2bf436884dd1bd2483a26ec79302da16f457e86d10e8e462c02a86f7270a2c2c54d84dd083a447c6cb8aaf10462d9467995eb2bdd137654d85bd15fa1e4c3a3918b14a61bdc56f816d161629b41f487ab09ba2764a1b91bc8f5705b436887470dee35b480293a30a424bd22dec7930e8e462c37b816d1c26431473085bc8e8f1bdc0b687470e7a56123c9c127096e1b4439e920f13b21bdc56f816d2ae22c2a37bc6f70e8e1e4c31d8bb68f271e4c53686f70e8e294c862887f174a2a6c5fc8a8515a20d6c58e47939cc21bde37b934b0f2648740b68b0b0f5612dca1b873d2a9e01549aa841d16c6447c172885100662ea23d5c6f71fed1e4e37b8ff7096e05b480393a28def2b0431b891d0dee2ff48c5840708261b4c41187931e7633ca3c9c16d14da18dc5858b1b239a3d3429792e48def18dc3c986d50dae3484a4a86f68f271cf40b686371b6e49a4290852301ca310c6c546f98c6e4daa2dad42f250d0cb61968e1a8a4f21d415dc7dd0575131e10a828a82db007456f80e1027a17ac705943f1812149c0b688730df250e46028fb9173e131c2da46f9803a05b44398afd1062089c20f85bd8b7a2a6a293cac1003a2b7c070813d0bd6382c0b68741197e2bf209dc13b2ad63c0a0b6c01d02da2b04070813d1c16373456f416d82da2bf2286d16309c505b62a785270a1a294c5608c0914da013457a8ff50ac214bc3c3825b02da17465368a85230a0fbc150454f81c23fda293c0e1116d14365608a531b1e29b4581850d15fa3cdc00e8ade8a1b038409e923f1b1e29b45608ff50a1a1cf436885271ada40142848b412076294a293c73d10ea2fe2286c73d17e10dc61b892bc89bb0dbc2328db924da50b215bc73d00263b0437c8db8851f19f415d8f6f004a0a3c0198f0f0da60adc59c850b104627642bb9361182a0a52147d383051e212c7b7867d09ba1b64411850d115a4d82286d383051e13742868b130ef227641e78f7e8a1b1b64a0c8e610e82325411391fb198a153a26ec9d910963dbc33e93810026464c9be8ba5281d0a3e4258f6f0cfa498c16d84dd2702464c9be887f051d137636c92f50afe33a45b894d2891f06fc9a940eb81c603ac58b44219bda5252192c6890cfe0094070813c856f27045ee428f96ca498c8838d2f0f260b6caa289c10ee241cc2d895aa81070d543a180830e5d046e64294a50b16146408d891a827f47fc7318f652376021423d808b08421e54593879b0f3a04149da828f00e2413c208934d03fe311c1cc81430c1a05bc27f82b71dea2d1c0f382ff027d0a3e082874f0eee0154192860d0876149c27e84ff00463b8c304840f0162190c24784dd059245bc147448f838e434c1318f43282618d2192c10527ae0ec4306860926c2136c28484fd0c86071c19282631d9110864348084868f1044761430186022ab2073ccc701cd06c65848ac315fe29545378a9d04ce4ad2045cb0d06de3d943ca8b270f363d8408280b10992482ca5b8e8c810b398c8ff808b068e11ac04285d123fe022c1a3846b084202148dd8b0d22d23e4c3bb81a51a7619640d88abd15f2039c5788661000a32145c085090a1a08c411c860d0c3a1bfc06d880f13760d843d54085a2d2064404291aa88432a044238777143d0d1e04591ff08420d1c83d8db114f50d1e8ff8e63068e022c21085d1091e26ac5278af915562b9c5f38b6f07e61994330835d111641ac6958af0891f47fc731808b084217446958f652376398c04591ff068e10842e8848f176a0a5402a874f03621ddc5eccc8f108d2ed6a398aa88ba32c0457d947315d11086045834700aa398c8ff84211f2645a442381a50eee17445808abf20362bea2e8cbb50ba2287c5404bb5953e2aac80d8aa88ba319641ae85d1157a293c57c8af11d122dbc1f98fdb190a41ac3f085130c3917462e883f31486406c52645d1944a303474491cf0fc223d42e887ef0fe61ec42ea8aba8ba34eac2fd448f956e2b9453d8aa50baa1ec4512884f178a1a3c346848f0fc23e6c3f888f50bf510867b2806b1772134423f844d2376398c8ff91470aee196c5f28c8f1af6338414a93dd278e319c72941b1a3fe3d940458e63143e1d3c1a38055237610840d88c8f0ba206948b445d197b206c42e884251769323e23e84d509a24baa5ecd47315752ed66d887b10baa1a0c5f394830fe631d424384031ccd287e53a907b19a9108632384211ade29322e8c6470cb21a5c0d88291143e1ec45da8d6f0fda1a645ec8c8f0ba21f84ad0861c943f1a5c55d85d519aa1a0c5f387f30f7231d433089ef03ea287c1798e11142506c61f9865919e22aec5778a670baa08dc02687f30caa06c2678c6471ade2f646a986b681170d1c02a91bb1cc647fc0458cf1161a1ddc3ca82348117398c8dd8f6523fe451c5f282350eee211c045847d09aa13449759400868f46ec8ff8c39068e35745618aff15c236f401b850915da) (q (ReplayFast.packedGroup 6 0x2a3c20f81c9131633fc33187b70f7204f43f08b65129a2a22031c063152d107e20f863b951a19bc2ee441f80c62a2c20f85dd069a296405a924714e22a5c31d8a9313fa276451f804d0baa40ec2b085090a5e198c36c89e5027918ee0318a8b152e0d3452c80b5147e013439e86d10baa18ec31b91cd221a3d3231dc063152e2a2c20f85d5016a28fc368873d069a29640268d6d10c2401220fc5dd00c62a5c2ea80b5147e104c1a68a59009a107c39e86d121c644348f6441f88260d3405a93ad0cc604f46dc882328824d842bf818f940a063a09dc413069a02d431b8bf702764eb4a3d4063869a21e454d866f151a1d04031832d192a1b6462086370d3e2db21a6c6f9069a107c31d8a8f069a1d146048a9d0cc633fc09e87af24de1cbc34f93e705fd1be67308a968c770d343a29239151a19bc20fd5d715350d3654a8e61069a2a5c547841f0bbb398c54d441f8cc633d409e80e115390d3620e834d0c6e107c5fe434d951a02d43378a9b083a2f34928834d15161d3454b874b15262a5454e886918aa4dcc547441f8e9a1d2c20e8e0d179a263205ac41f0c7a18ec4198829179a2d0443f80b50e963f4c4c640b5907e29c420f8b410bba18ec43f8a97106620a420f863d179a2a6c37c873d16822a749378729016a2a3a439c66315211ca65a0863d2842351c2a588b90e5218b237cc41f107e29c431d887f152e2d0454e8833105218f45e68a95131a02244ec8cf50df22a3a41fcc45083d20ce8c5841e8c773ed420fca8d083e21cc419863b1516531c5478b8d152a517c546866f1536197c09e883f172a29c2439ca8d0cde2452434ca8d024e3dca41fc0e1096e2a740448a88831f15fc36c88ad0c1a25e427e818f003120d69c48c9a9063472437f482f8f0220bc41e470987ea41320d5cdd704a2468c6538fed0e12166c9b093f70a4213fc27e810900aa52b432d8c111e361ebc3eb8831035645c44288ad290632a6c5578b21161506ae64b866703562a42416cb9d26b1201e13a85af0dfd1f763ef91448f570d6c8c04747812223f2395c41b1cbd1c9626f880709c51c5e8cc861c8def1c5c725469faa661a7a351c6dd0db603d469e43c7878e04f22e8d011088a112416d89b08b97352c9a044539f0a45121e3c1270da20f1a20cc127200e103609386d90d46114a1e3c4b7006634c21a6c01d0c8105f622b888a82db064c222415fa196273a054c7331011009e37b802702da02a40be815f290105f625b812723aa09fc3a291d90db20d344568bd503da3e5c265415f81520db40138b43024d02a6013816d153602a40af863b0dee12dc2e889d882bf0f1c57a802715a22a6c0af8a6d14a6573454280a90c823a6c37b415f804e3fdc013815f0152190420c8c4d069a00649bd80270db205b458584b713b22a6c4568b210f5e05f413c926a82bf02a431d802715be2b4432f8aeb096e1032054c0a902be172c7658a6c8b97009c2e584b70def009c7fb45cb8b960a440b685dd941227622e5c15f15362a142e58aeb004e12dc4ec816d0522401c2e8cadf19062c2a2e5c027044f191c7fb415f844e057c5364419804e4d2a113c02715a20f1c054944305224e1c1e3841918f620d443f875081532a6c0548a52834f225c40440a98152057e20e80271fa64d2a054cac1078e02a40138ad1288629b40268ff50ac502a60138ad1078e2bd40d38e0914da573454240279582089c01380a902be4d6a113c0a915360f1c57a815f15fa1b1456f82272a8629b2054c0a90b962b7c31b93c08b97057c57e816d0152009c5298b0b1366184434494331cc22614536415f844e057c53642279cc202a20afc0a90e82057c1138a9a840309cc3f0893482bf02a43a08ba5150a0d6c0138a5307d202a43a0887f17f22b7c08c91748153057c0548201050f1d1491c42018152057c100840717fa0a1c2a593030e5603f41eb4287878e009c0af80a9040235a431b8bb314a62b0457a862d0c6207b42e5883f026e174400c82871171174636d8a6d009a0b7412d85d08b974f3c26ec7d9260908061e380a902be009c31b820108262ff425ec723027718b431881ed0275080654d8a8506b60f1c57a918514da009c52983e9203202a656f815f004e294c1e380a914da1d14603841d00aa327c1008a9b081a12f45d78a84897b11947038db8881b2a6c0b68b0b19062762100c41d0e8a53ac8be40a9852205b49c28adf02be009c52983c7161608043d786d90152103454d83e902323f945578b6525ea15fc4f6877505c257ba206cde91ad2130a054c15f02da2c2c56f938504021b643d78291078e02a4357840d1536101c2ee91c70a5e043c68288cb09864f0c7af80990af64b2c9ef440d95be05b405480270f550b2e28c86f0840305b425e415f82da20b457e8027078e05b4709863702be2e8c072d239223249a494980e51a9a14748ae926527c208045cd92d882bf05b457e8e1326b6009e31e815f1a3252bc3a68027081a3c7c4118963059510360b6882c804f057ca57816d1a321d34416815f1a321d3456094af078e05b457e8e1310422bd48588b030c7a009c628852f25b227c4a46877719a9057e26e840d02be05b458585cb188a130c1ba872519b1172e26e863d27820f1c0b685cb188a4e822e5cafd0c7a4f04581816d161648d456f85cb1bf62baa2dec5851106) (ReplayFast.packedGroup 6 0x44c20547f78b8651c435a44b38f5e19f43e3884f15d90f263708023290e0f221bbcf2914f5088e1bb87d70dc22d0c6ec822323de26f21bbc70f0dc2008c5768377090e12cc575885110a61ebc7b792f5154a114c54893031a0912ce57686e1004612cc3fb8a9125ea20fa3fbc023267512ce01184b326762a42259c13d10c22ba21bbcaed027a2ba41bb8a9109662bac3fb886187da0fac1f38a4914c629ec23d8243068d1fde5768377152212cc57587f7107f2a9441f86e1190601bc56a825b1cf226f4411483fa8ba2bb23fbc37b05c638c2259c70f133e114c5528f491d26545474587af0f8a1134346885115ce20f4249877f0f022d421bbc6e100460ddc72a828507ae4cec57584b3154a3d24171883e8967001c1fd8a7a88a70d8c2468319133e365c347868d1c7a282c4eb4171827a2184552837509664afc6ee81711492101494087f713720a149af8d270eae2da20b8c17115d619cc33a8861154a3774573845314f60dd425992bf14c604f4574899f10d2349c5714869a33208dc30e8655139e4d8a430c17115d618ac53d845386da05c4575886108a62b5433e84a917c64afc08781591c562b1a41ac1ed106921862548ea0907f4db497f481383ae076c71543a59fbe148c38583a50c1920363d08f82900f0424905448f85c20dd4a8e848f08951fde2028375195d1606a8b8580866f0cdc0f785c300311d4e7f28f270222134a3a6c35b1c790c6e6378e9315c604f4406881306760d545318753046e0a7436c825b0eda02b42228cf30a061ce2056c2e105b602b400c85710af60c6a394c2e105b604f457481c9258e006454885710af60c6ca7346bb893e1fda237cad5152229247868b44861b121c2518f6d1549091e0b38a62842b2f8c237935316450576870815987f60db409e8f6102b2292410a934d1912148c49e415987f60db47b08a63156e057411486bb24ce322403e83f9296e0c3412380db02b2026235dc13d15d20c645318ab7009a057411482a10cea3d6c1fd83b30d76148c1b6860d01b631ca35dc58300f60c54114899f15c6095c10186bb107a2e0417988068d770bd43bc8b1e82bb013409e8ae906320fec1b6899f075230dc9e49397089a2a9406d8583107a4aa40ae8777021e1afc35d8c2720762bb42848853109e121c8968fd113c61c2c57141df87f60db498284df204a077c7af4159827a2ba41fd8319009a4ad412d86df02b2043c1ee93050af61dca2d0d3c91afe109e6078cfa8633109c2d08319027a2ba453183f507d62a4483f821595c60db4524899f2892040c9c7837d27862a9493382150b06024c68a8aed1ede19d48498e890e66221a213c13d15d20c6453183f51492168421392670cde2b1c08185230c19109e2d0813d15d20c6453183eb15220db41fa8a4910724fe47e28ac6863320e47fb8291027a1684574899f156e109c54883ed14921054a248ae3154a0c6457383550e521ddca248aa506c620ec9a68ad519062bb443b87c7177e16c44094729820620f4226834704523fbc30643198cea17543bc8d9f1daa33e4339831913dd109e55b85a10522267c1b6842715ce1d345248729154a02c433a8d9f0b061c5447e883318d62b8a419c5d50ef23b5467c831906811d362d083e1082a46c49228ae2884f109c2d08c8d15c62adc1f0836d1a022b94362925f07660a441c0899f028a46c41fb844d120a19d441e87850e41109e1f085a1191a2b8c1b6842715da1d345528465093a328459181dd204920a673f8ca08e9b267c33a90931d12340457287418d8a471450847298b420f8409e8ae907da2a446eb8c37093a3afc571822918662b922d0c3e1027a2ba453d83f107ce0fcc5318a4914f62a442d08ab71522001c552923315aa1ca4573874115da3dbc6188b6f1c9e1ccc6d1474186ea127443b88cb1c7e49f2394d23315aa0dd424e8ab70e1e1f9c6de894f0a1212d49d488cb1c7e00649af8b9725751686572897b09b3001c552440b881629221b3d18d0fd10d966df83650781037e8c98aed0d8a04f4574844d133e136453d9363045252942d080df149241fc46b8a9107da0d9c552894d06c61f842458f1486cf292409e8ae911ae2a441f6836f01f62f6c1d78a63240e35040e487af06ce2d6478640df8452113406f8347158d136636286ef0d8a116422d899f294a13642fcccf9156d136690989ef24be13621c7d199133e0e4c41e835f0b1e18744079257156d037e55b87790bf208a44cf8677107a145490c8b19089a0bdca5080db071e1b243638a7b140625dc06f83b08df32b8c0708af681db1804a5080ec8c770dec8c141ab881e06aa141cb65050633cc0cc844b22920b8400c45dd892e284c48b90bd11b242a22e7cf9b0c95107e3e38dfe869b1b1462583211b4104ee8dd841e816b198c54d406380c62a541a68a59016a28fc4c5813b153a2a2c2e78a8f0a72531c4c245cf80c618ec05a935a827704ec20fca9b01c221ca09dc63b00c62a5405a834d14b228fc43c8a9715163cdc9ad8a8e80c7018c1a68a59016a28fc545804d027621ec43f8a9b152e19bc2ea8a8d0c6e25aa09dc063069a04ec549873d0da228745fc8bef16ea538c10c8bdc8277018c20f813b151a19bc1c88a9a883f107c1a68a59016a29c492385dd13fa27645b2887280c7018c20f84ad0b9d018e2ee8a9d00c6)))) (q (q (ReplayFast.packedGroup 6 0x4a748f0933d0cfa043c30f8ad4802b005c53d813d063200e4148805f0cea267c61a80df072a20f41c986730ef228bc37f861d103e22f446f801481bf19d43da883b002e29ec61a8291133e19cc4f785f880bf00e4148801714f643dc05e8c350cea017a05ec5d309e5017e0c08319133e1bfc4f7831504d20c5c38d881b0d960f0440a8a9101720dd478f403981be096c2128a6300722a441ba849d0e1e060405e805f07be3c7c09b405f86ea127456a8cff15da017c1ef88351935037e2128a6300722a441ba8181017a4bec5ee8ae2817b2a441ba849d0e1e1ebc3d88aed253a218c05e805f14621aac247405f86ea1a9c14589b91c86101402f40bd893a218c94e837511960f7c268828b0446369a01cc13d15d2005c53d8319133e0d6c13388ff17160f041e28ae303ae060436985ad1d32350436592c5139a1ddc3bf86ff102a02e405d852116b900d62498c48802f07ac575801715ce039c57280df15c61b4c83f818113064d84290860d0746041468d401781ce2b9400b8a9100722bb47458b6f02ba2a941b78465006a34bc62c87671b7100d601c8aed03d6005c5488e8b01ce2b945b7815d154a082c2328159006a1b4c36f86e1017a085416d824701323fda123c46506de0ebc78483aa842b48443b8818d114502f637086df0ed616ec2dc80bd2421082e23286bb1d262c3c59182e1015a3e8c0c981890dbe3cfa0aec0e715ca07ac575813d15d2005c548899f0cea515c259824682b32bb40738ae503d62bac18c801715222b547b78cff190641fc552944914921bdc237403981ce2b940f58aeb0632005c548899f1c2a1f1c43b8185154a218c56a8363090e00e414b859f13f5039e0ac8ae70f8a039c9258877185649fc7d1415983d63fdc3f386d903d62bac18c80171522267c2fb80e716861f5c1ac936106de13ac4f68aa5129a056430893452632152c55b8a4904b60c341e28ea1022219f48a288b3101e31d4a31881f0296298c10582a082b306045a1836f26c20d643eb86d903d62bac18c80171522056467187870e5e15d412d9267061a0f147508f0d1b4e0d1c1558cca82b31f5c36c85030a921dd41818f431362369c6f040e78db21c3c0f58aeb002e2a445768453006b36e4552401783d62bac00b817115da00d4573815d02b209fc97480e7090e0dea0aec1eb1fed00d600b81eb15d634040ae401786da0fec1d981eb15d6267c572801715aa08545768f6f06f600d483f8d6f0e66121c0ac8ae70ce6059c57189e3154a284c23283c9039240945ff421583d62bac572836d0766541c7fb818102b23c7c635809915c628e49fd401783d62bac1d98017042a2bb4613813927ea55748a2827b02b23fda10acae5042a0dcc573421595ca07ac5758215090e127455283770c3108560f58aeb15ca2dbc4cf8215154a19d474484b30c332b8c0b3815c86e707ac575899f142a2f145528487042907ae7fe8ae71afa2bb40f5836d06e6039c12d8bdd0bfa2b8c5e18ae486e707ac6be8aed1ffa2b9c7b78d6f0bfa2b920f5c1eb182207ac36c8a911afa2bb40388619158e18ac1b988228c572b54786893a8c3311ec8b48079108e35f454881eb1f261b645768181020a022c7718aa527ae320c56a8373827a2ba453183eb06de0dcc3918a2d154907ae5488d7d15da3ff4573847b15ca1ec40f58a6304ce4bec45a44758176205a0f5cffd15ce35f45768ae50f6211d45718dd703d511d62078ffd15ce35f45768ae50f621b140f5808b186e2b1c1148b83156d0f2641c94491fed0e964a4883d0cea0bdc500418590ee06148ed9144830b21dc92c8184848f091c57140179522024c576952f090e0fec66c8d1510a619f45528e8901ce2b9c982836d263a0f6c1d28ae5002e3ff4575837715c6091c09e829102b2191431640178b3e2924548852f0a8e04dc55b820303022b1c0368ae3002e0d32073c3fb01262bb4a979305090e0db498e87e710a2214c07383a58a9a2222111c711253a0b848a24181844646ec57582230dc20604552862b0749060611184a303010dee6188ad48447008c11186e125e9088e1118ae50302121c5768aa50c322b8c1bb8aeb10a621448ff80e686ef267c429868f0d1a19d4259418183022b8c1118ae506f62bac1e4837710d61f1c57380df8ef2321406f883c86ef0604571822315ca0dec5758aed06ee2dbc4cf9199000e19d45528a110d1e54521bdd11923762bb41118ae5152247fc5739015154a3d247498d8d28e211d4711418187921b8441f837b154a06041d2c6b314f506068dd95e715d60604573437b907e088c3708023027a2ba41bd8f4905c63a4c6c687df27ea11340df936d2176160429183a50e1629ec1148245098e38441ef8a90907f088c3708023027a2ba45768619154a0dec7a48e931b1a1ebc22681bf1c4642ec2c0809f28e201ec1d28f5314f608a412284c71c222a4467f931d15a9186657682230c322bac06a883f049654942918f98907f2bb430c8aeb0446109409e8ae91a5629ea30cc13d15d2088c57286e1133e001c53d824b1d122dbc7ed87e1129a2b9c3c6870b0a46302c5319457272e2a42259d09314210f261e4840b9d2636340f481bf1c450f261e487af0cfa088c5728203154a12cc57387f727ea1f7456a840b23762baa205c1c9133e001c4a68a7b205e27dc40786190c3e) (ReplayFast.packedGroup 6 0x79633e81e5040e2bb435a859f054e2b8c154c01515ca04f40418aeb15d2005c53d899f10a6213c1918007233219cc33a8aa50e2a192c4b288091d162a444bd923514c6292443487be854f081c35a85c303ca0054572854d0b3e020c576867d15d60c644cf86d10ca20b74af18ab715ce096c39f8c7510a6213c53181b3039e19cc191882f146d081e00a8ae503ca19f409e808315d60c64574801714f6267c0b8914515221f8c1ad82070dc654e45318ab7000e2e2c55286731bba2b9c2ea8c750cde19d464086ff144e247c98d420781062bac00b8a7b000e005457281e5228a12ac0418aa51bba1b64170817525ea2dc49f0819d0b2a50aa0f2c08315d60054572801714f6267c3578da7264e1ac40b885bf0b76001c5528ddd09462b9c0f28ae30326466414886750db23b1c55b858310da20ca0f2c5bf002a2b9420593568327005457284a302e23d241448786810700545728193040e2b5415a808301463ce2041c01515ca064c1038ad5056a2bb40f2808305de07bc1838e051522365c552873f03c607bc23584d719e6152c4e4838b054e0aa426f43078326020c00a8ae5040e2b5415a8017052a0ac455242ef802a2b943688193040e2b5415a8aed002e1ad4af1873f060e0ac62358f9281070ac4573887d002a2b940c9820715aa0ad409e8ae9002e29ec36c87c50f1e479c04185b10b76298c14a8fa307e22a94250846b06350ac600a8ae50326081c56a82b515da005c15883070db20c5435a854d0b860b746f482ee862b00545728017056204f436c8193040e2b5415a8aed0fce0c1c23580a1094207a426b805f13a2332c2a587570e690ac600a8ae50326081c56a82b515da079409e8ae9002e29ec18a87af0db20a2c548835b07ce365c552846b00723a4c15880a103c60acc02f42b1802a2b9436c87e7027a1ad49738e7b05ba2adc69c82b11d5a31d218ac20715aa00545728193056a2bb40f2884e8567152c39c9479056652d215ad2552289081e0c9801515ca1844357887123ca005457281930c221abc4388d1f002a2b9430886af02e22a4409e8ae9002e29ec1f3835b0782096c25686b10b7e1e1a0c9c2070766064c56a801515ca0a5c57681e5002e29ec15a881d06ba30c439992d11852284a15ac01515ca081c0c98ad5052e2bb40f286d9056a11ac24e837513a2110c74980ad062a324c3b64315827a2ba400a8ae5040e079414b8aed03262b5400b8a7b056a25ec531849d06ea11ac22182e113a2267c3bb8795164e2b8c0c48dd32426006486588190b3e225c39992d110110ad600a8ae5002e3bbc18342079522081c00b8a7b027a2ba41f3835b002a2b940f2829715da31fc0c98ad51d16365c552846b1072267c57382b50bee3e4c571884722d21ddc0d2830d10aa1b043f687b71012220c28785ef1a390c3603382390cf60e5c377815f12850ad60f2801515ca0a5c576819315aa3a2c6cb8aa508d6267c5638e6f001222d2150c855144e1b02103c01515ca0a5c57681e51b2e081c5524193802a2b9414b8aed03ca0a845488d9703262a92150c01515ca005c14b82b5052a500c55241e5802a2b9433e82971ede079400a8ae5002e29ec09e8ae907ce0fc41f98a9114c6292413f8131266a4c0c31a41e5802a2b9433e82971ede2bb400b82a115220ad414a81e515490ad600a828b15c90a8600b8a7b002a2b9433e829715da1a34347835b05422a94044848d00de3f9471e829110121fa40a685af055726a401e42a1802a2b9433e829703263dba14bc8711b390a2e36c827f1cf24c1495f84cb01fa04e497f931883cb00545728f710cfa064ca018a90832711ac00a8ae5027a2ba400b8a7b06b60f9c01c81930a9a152c02f419387ce1b6431a810f05d2096c39c82b503ca111c3ae8b0c80bf3a4c67984450886064c1708fa280731b6424386bb1c5239e200ac03905160054575805f08d6005c53d8ae7116a2b1c09e8ae9133e039c55b428b802a2bac103805e84f711ac43884a30672218c5a49326810b1c6c38f86cb0a81017e00a8aeb0e1e005c02f8085158d017e02f8ae3156e04f457486c5154a005c53d899f170608e410a88a7113508563628b83046e145410a804f07e652ac6668a22842b1b145c1823104722c6428a85630abe162429980eb0ce2288c30040e78a2a1b142ea8b83190a08dc11c85630dd6229c9a3405f802a2bac9f98ab7002e2a9414a829115da00e400a8aeb22021d247ed8e8916de2b9c04887b10baa23f488b4039802a2bac38780170109005600b8a7b09b20c6400b8a7b133e005401c8aed0cea2dbc02f8ae30ce64664508864b0d1e3a2c91d893710a62a4424381d706ea1b042eb8e4f15aa48d4524815b0aae01346258de714c5017e02f8dc11521017e01c8aed00be1a3c09e801515ce19bc5638b6f002e29ec33a8ae9133e00d40738851090e07ac531874904170604369878d1fe614842918cf30b02063480b41eb90122e2c0aec6730c950566383881106aa0952073c01714f60d6c09e8ae90f5e2134a038a630da61e341aa874901bf48ac3b6405f8cde2b1c00a8ae700722bb45b7801714f619d418c899f109e1ccc33987af03021b4c3c68de90ede1db4548872906b62024601864a8073005470a8ae6802b41fc00b8a7b0072017c3d787b115da00541ac881d06b62a4420184b51372)) (q (ReplayFast.packedGroup 6 0x36bc5a085c123163ed43fc87270fc9058636f877309fe18120aac0af01a6078c36f9107019e0dec0b081c5020207042238283108e2d6c170876902ee14843018155004e0a3c3d7884f004905de05780d303c63c7c0678daf0b82154c00c87d70879058605780d303c6058427f860c82c302bc06981e30dbe441c3b982d7002a3c7c21a8847084505560d093f50f8e216468640cf81a602bc1bd9107019e05540c681e282ab18dc30280790a4213f4a65947c819f058488380d3015e055403e8e35019e05dc0f1ccf31a9e4bd20bbd10702c2055403e8e35019e18dc0698f1f0dbe14742ba836f1b5e31f4a46865b2532152c00c812f16f21f740f187f72b9e015c0bb40cf819e3c7c36f8575255d10fe4108cf309fe509a0aac0af0c6e058423382db0886111c4108cf3284e2cc4281815482c318dc06980af0eb20a043ae92651b724bd4223843f00fa0c2431b86051c6a13f4892863102c2538221fc07702d110f635781f081a7398c069440b86ee009a069c027015e3d24069837705af0b8416d8b6524c600642dd914905ae110478f40d3815e3d24069840b1e3e033c225440b81a602bc410836f19e61dd427f86050c7a4a64892944c81a718346ad8c18815f102c21e910710461b6478f819917ba034c067843f0d76128c0578c190c1902be7318025090e1ebc19b87c916f202bc42b446f802a114e73184238cc6009a205ce63004e0ddc8a486ba86f737ec1bd43c9a95e52721c7c6e10c750dee1bb9253004d0dde331801486e70dd478f9107026d0ce62e2801886373f7c74b4319a4a612dc7fb43178dbe1d840c68448862b18147be860c860f276455642ef804a2c22153c2372426374c1c981b51419064e1b683db0a624a1a055c60d0156148c38195248303192c6c441598f6617320a8c6e1197904f633a90810c39002e21483630182002c42140a98dae1b445ce935f07fe16d2050c8190dd1020e2c5851880bf1b54a4c401786c2205200ac01714f6020c575813d002a2b940508007154a267c36c817115da19d40548ae70f8a064c0ac883d089a116438a864b12ca060445182a9054e2db417081511012221c4eb89ad0b3e30fc0a284870766017c00c81f3031207c4392810b0566108a0a8c01515ca028400b8a7b01062bac18c8007154a05c44cf81930cea2bb40ac883d08b21bfc493866f011e1ccc34486b9156e1d34548815112f60bba153c01501062bac57280a1002e29ec0038aa502e22bb40548193133e19d40ac883d08b21c544b282a915ce06043c886ff124e3fdc3e286d91c320a9c04787331ede1a2435c862d0e5e2adc31c874314920bbe88d8a6285531a3c991884e854f06043b1801515ca028400b8a7b01062bac0038aa502e202a45738791133e064c33a8aed02b220f422c864b1fee202444389d70b3e0514243913f218e50aa0c0c99f0326020c5758319002a2b94050801714f6001c55281710cea2bb40ac883d08b2192c2268ff7030202a457387c50db205d43b6876f015a1ca498a8a9106b638f440489d70b3e30fc2438fa300be07cc0f88503021e4c9439c415981063fdc0c0801714f62bac00a8ae50142001c552817101522b9c3e286d92bb61ddc3b682a723322b8c39d85b102b10a9e00b8a7b01062bac18c801515ca02840038aa502e22bb436c80a915ce1f143bb876d1fee06043b78729015a05d441d81930cea267c37f87150c9628ac2d78917054e202444389d70b3e30fc8bd8487092e3e8c0f9838f03e208dc118810f04e20ba2153c01714f6020c5758319002a2b940508007154a1b640b880a915ce1f143b68aed24b6298c0f2c23720c5064e041867315d502a60418aeb0ce6005457280a91ede2bb4347808315d6005c53d813d15d230d48e78675000e2a944cf864b10121ee4960913710a22a4418f897b246a298c5248709156d02a657680a9247631d455b40a981062bac00b8a7b186a19d44cf815d015105c62518ea081532bb48e780a8814304f40418aeb002a2b9400b8a7b15d2267c33e81e5013e07240f481ef0142064c57681710d5a2a4456a8007154a377457382a714c62e2c6c687d726ae14bc7258ab70b0a31d43398a26854f005457280a10e7e064c00b8a7b01062bac18c81e515da1ab40038aa515aa05c40f181ef03d2027c33e8d8d0fae4d5c7df852f04b6408c2378ac7083657ac4508ca523364a3a0c9c08315d6005c53d84d9010607940e4867d15d6005c53d899f03262b9c33a8c350e66082e8e7820782ba20220c9c0a1002a2b9439d86d103ca07bc0f480170f1a363410587c50eda4f6c92d8eab0e1902860f281ef0392028433e813d01062bac18c801515ca005c53d8ae9133e2b8c0038aa5040e08dc36c819315da1abc339885320c6466433a884f05521c543d787b711fa245c1a18497053a384412d844d2632017a0c9cae301062bac00b8a7b040e08dc1488007154a079404f867d002a2b943568ddd0fae2b54573819326c614bc89c4207802e29ec0418aeb000e2a9457181e506320054572899f14c625ec548820715da1ab46ee8ad515ce466433a877906b620f43378673089a1bfc38a861d09ae247c47e8cf3106613ac72d823113ee0e92103c01714f6020c5758007154a2b8c0f281ef014219f400a8ae510961abc42782a90f5e1edc57383550e861644a3c919b00bd) (q (ReplayFast.packedGroup 6 0xcc00e80af0026311436c88232882063c9b0401388a60054009804915b2007401980af13b203846228025149a01d40bb8a672a16529c031407580260384012804915b200740578cff0f5e3ca404e807521aa3064a3f82fe813b00cc00e841300f655141cc936123d501d6019801d2a1202bc92e93e48093012400e8033082602bc4ec863717fa503429f802500ea027462283e30ea2039479480631c6a026459087af22bd027600e80330c6e14fc2054075803a0c940194013809200743878013052202743a88161056e00cc024801305221c3c04e8751003a0f8c024816100ea049a0b0c075104a058417740758092084400982910e1e02743a88075104a05f41778f95002a21d42f591af0576018a0bec611009208440098e63004e0a3c29c807519ea26ac4c2409d803a00cc04e802708262ff41478bf10e1e00940098291009202bc75782be824f35bc56d40759cc601243878075004a36cc0938cf502fa291a093c033188a0072009c70f003a00cc0098075024e42d429f8c45009200cc00e8a3b02ee50220bec0490066007462283e32811049e0098075004a012467a8db2802700cc00e8413024e05f400980e1002a21d42f58bfb14c1004e0be804914d21c3c01280131add05f609381450e1e0074019817702fa067c731819b004e0ddc00e8033009205dc38780e526b5067e00e803302ee05f40128049015e27642f5801519ea1d7c6418062833701243fe417d803a00cc20980e1002a21d473185eb17f6513a093c12702c2049c3878049003a00cc2098e6302fa2ff40cd83e30ea1066e00e841300661c3c09381451cc605f45fd8049004e066c0cf80e506ed067e0a2870f26b600ca0bec0490066007453090ab02ef1d2c3fa40139cc619f40128049003a00cc20980af004e0a3c31b8bfd00260d4ca8286b6824f00742098211015e276429c8075004a30c4243848d00c60db41ec810f0c4101d6070846e8093007401980af13b221fc9f88d0b009203840128075091a049c0bb8c3114c1049e02480e10066009405789d900ea123400e8c4527e2049a0bbc07502ee099c02480e1015e00944ec848d07d23db20bbc075009203840198025003a5064622887f1a164fc405789d9149a299ca538ad8824f30c452340d3891a364a03ac01d283221fc6858eaf00c5012600a8879084500ce00e80d3003a0e4441280330a9e0bba019c0270cde049c5628211006601d40248ac90ef2265c00e80af13b233fc3db8177081a297c19f883d0ce605f46184177a0fe009a093c027003a106483f4049806601240138663078d012600e8413013a11ec0248efc80670c5c01940d390f250649a54033803a20940198b3705dd00ce18a8e81024e007420c801d082602bc4ec828f0c82365c429927317ea067c031401d803a0e8c01995d702ed007600e80af13b2009c337800714ed00ce00e80e11fee0e8c14b82870066302443a86d90fae347c93f85cb05ba072a019c87519920e8a00ec01d00660e8c15a8c090792575c012806301a6009a18ec50d09cd0ad605788251cc6009c261831c850f0ad414b401d803a0e8c05789d9050e0a52019c3a3015e276439e803310ea101c91c8294880f00cc43d802710ea00940698063080e0dda069c28f015e365c4ec403387461cf45fc92c307c215ac03180af165a1b446b6825b006600544ec882500de0bbc9f9842280670e8c39e856b165a2fe43688d6d200a148401980d2874711bc1d18e6101c205da1d1c46f083a0e8c681846f015e0384731802713b2126c6c0441d88de03840128db51cc6009c057849b13b1101e0578f0f00662ce48d243a388de03840128127015e2ff491c8407163508461088ab3062f19bc18a421184222ad400e8211156a18dc012831727e214fc1d1915307c718dc2098bfd1cee531215bc67d0d060adc00a43a384222ad40128317064b104c5fe863717621d141928d6909790dee3468a0a862f02bc4ec8a75062e21ec0038026862f02bc4ec8a7504222ad45fd841d01110846731831704223ef4012837b004a101c30894af0e8a48f413f8055196632ac266879300290dee1088317015e27640448a751a5235a2192c0af13b22d0462282948423084418b8527062e084405789d9004a02247578a748423009c18b8407015e276473083250422001c53a4325804e20948a9831d85de0c660708376862f018c05789d9064a114c00a80e11b2e009218ace63004d0b5e0bf81dc8507038400a41e3874643020eec661169507163168c3d0c6106f641086a2831f15fc510818e82ef02bc42f416181c2398c00e944e82ab0f8c1ad82e91e4e1eac12f8b3281a71b446ca8d6d19a20a22057c0af0631033e4108316815f441c0578155033211ba057c1551e3e1b7c22080af0ee613fc18e81551e3e110436f80af0ee613fc1b78314815f3c7c1b78155015e183430281bd1ef902be0aa8f1f086e0dbc88380cf01a602bc28e852102c201f418481770c124a648c5942503ba07140ce41779e3e055421b80af0c7a39fc0bb84e4838b4c9c5aa41779056137a0b0c0d302aa01dc0c48d2f1cc61eb20aac0d3015e078c78f836f02aa1d7422381610a3a50aa0b0c60d0c0a07147be4155815e034c0f18f1f02aa0584306851d087e01f20b0c0af01a6078c0aa8f1f06de4a6431e816105b60b843b4807d0a3a) (ReplayFast.packedGroup 6 0xa1c25e91cf1d1230343f087e91132249c02785630ac241642a2429b95120e4427f8a7107e61414a638c750b0a0b9454e82830bd600c48e3829b0a5e193c2b28ce285cb473c7448c0d110501fe226839109e601fc1728da50cb62a5427f8391131629c4073813f15190b96279807f152a1b1427f83910616004c1f087e706aa05ac8878755177211f42e385971da24bac3d7804b0e3214e42828fc109b20b1e28a856282d72a6c2268a71000e20f454486630eee466c2bb8015032e10e4697877080ff01fc27982c702d6004c1aa844d05ca16dc5dc8777107a2a6a172c01306aa16420b5c4ff0722012c0b5830a858f13fc1c8804b06160b1c0b5cda50baa158c2848515151a18340b58604858f1354538887d1536001c5448591233501fe22684f30722004c1f0911f00fe0cec1aa834f1b4a196c23f82e504f21b7416389750722369427f85d50eb10b96279844d0722369432d846b08fe13fc17285d50db21d669a187f08cb739cc54d45e98f621c6440f8d6f0bce178c2f485a90d1e196a3abc57d0ed91d5643e8355245e1e943d38bb90e551d4618581451b4a13643a684fe8e9f064400a40eda04638ac2f185430fd20f9c08e88bd124e56dc076474d8cda1a242ea858518ea30746f28e2b039a289ca1e88828e9717ac8a6873325a249dc83e8d628e8b0e041f880a48e7b1cf41f98a55149a33d4527473d862a0fcc52347358da22c4439f93bb0e090f66a6b95c907b11ca60cc863c8e4700643e891288e2736a44f346db8db6152c283471180aa0b22265c27f09951c361f282b68def05ec31e46e98e920d548e587048daf355c82f901287ff0ffc87181168d6f47b4ab681390ad51ad6351863c8d671b5c68b46af8daa148438246ad8da21cfc47340ab820602aa240cd2909023562355c3fb1ec23224291860d24da35ca320d1250c1a14840cc86d71bd106760ce864101e91a9617f862c8d4718c431580188d430fbc15b469fa60a48a232ec4af28760052301c60314a5196e2a089251252205c13487a08c93192463a4657823a205a329d1bb06322a12328c38107e6140c0038a52837b1b440de46478dba0a1459e43339a2a0ccc0d145fb8afa12ba057c819015d0d162fd834480c30194030400386be000a0eac54b03a904ae29c812a85fb127417e404982a201222e5c8210b9502a636a80a88c8b01dc9c946438c8e1ad2010c647004119063238e22833b191c0ce463f8c8e1aba00ac65b002918f632b80148c7751b400a41998332005231bcf89002915e62bc80148317062c00a4191832200520cbc197002915ce2b980148c631a9400a457d8afa0052315c6a1002915be2b780148aff15fc00a45778aee005230fc6db0046152c8f640af903602ba030c061141d01465d08050866b003c19a4003800625a230dc3e70e990ace36d82b283ab1b7c0ea450fa41a143a17ec40505f90cae051832a8c3319cc4f1460b884a0afa301c941069517e620293ca843f087c1a5452b8a560d2a2ebc74912a103ae01580ea8b9f03f45e5418781fa061a08bc3ff2191000600081168b9b00bc50345cb8da234f22e2c02d140516e62528d3e81534d8405445b58dbe31f22cac6d116bd162636d93188b030dd4a8e456b87f63d7a2aac6d12759154e1fe90688a9f208498745018b2614022a4c40f219914fe36c926088131b645b8433788120cda056c2e3015914c63e689be8a4f43641d144318f3210c20a4c07502911436368896c8a0b36b418a4503a6ba0c1a27fd50d064913cea1481ca89b33a4416e44c3a9fe0c1a25ed3c505dd029605283c686a31f441a8433782620cda25bcc750cea19cc61a87332476221a257c653002912b62ea81f911a6235444e804f1e6a158c441858b0f6a173a19bc27f24f20f7441080fd0a964c6419b86348937197400a41218a7244ec09087bb0f7a182a1a8c74304fe47dc7df888d0a0a20841a8448f8aaa18d2237c6d50dae04da236c1312041114e08291d082db05b406c4033a9aa00ca1ebc3d707f6100c14a4013802625c2225c01316ad11060098cb08603004c18041b1802606c221fc01308d910f60098ee4886f004c5194235802608d221ac013182d108e00989e8883f004c9df441d802624f220cc0132761104e00993dc816f004c05b440d802634e2205c013216d101e0098ef687c7004c7c843c9802618fa1e3c01314d50e8e00989ae8723004c54c437780262c021a9c01311010d2e0098b06864b004c55f43178026190a18ac01315b90bfe009864485bb004c56742bb80262a0a15bc01314a10ad60098754851f004c57d421180261d3a0e5c01315e5067e009875683371cdc2528712831f198c5424185a8660382072c53d01ca40ba0bec69f0e5d05de41b88c682db034441140e180622b7a03ac0e100e9049e6d3822481c321bc61040759c2a038400a9237030a038400a80750bd6467203ac1270f8e488c03a831902c32bf454d8e2f15e9049e0c288770f8e3884615927f0d61039619087c0815f1b1c3648a0080eb02bc03a87c70f1a0544369876d015a03842518877171e2f6caf38eab170d02be20f81850da61f1c3c6876d00ea03842dd8da7227e38e204ed4d50c6901d63c68b9280c733cc0b640498ede02b43b6403381e60362013d1c715bd009656f93850c35007617084af0695004e731802706ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c33a84930cfa1ae444387470f0a18f454084f3032e34bc3698048816b01fc1f380b51b4a13643298a8700d60e240d987af20f61b643b68c7927b614bc3828992836701fc1f381b3150a194c5438b2114e601ac5864389816a13641c486110b8b01fc6d2801307ce194c54392c1058e051414891cf1d161fa4048889d124e23f402785c514fe41ec4289123076a02122e2c0130e7e13cc67e84fe871302d403f83e714f2194c3a88a86816b1364009807f07ce0b1c1f080b5274e0c3e1aa8848816b01fc1f38653150e06cc542846b14e61234429867d0d061bdc72b406b816a004c03f83e7058e01ac1c48a85061e13cc3bb8291107a19cc337867509b2171428488a3020218322e2c6ed0de61b2417b85c4816b0b1c035807500260b1c0358389069602d40d9c66f09b102d600982c700d612f405a83e1061e0d5403f8791114607fc08081b310a619f434184af21aa183a0dfc493092a221a05ac013058e01ac1c4834b06aa01fc0df8877097a19bc16e863907c21e4445181ff036602d20dfc013058e01ac1c4834b06aa01fc1f080750f22228c25e81ff0e5606fc0d988530cc61c3633e863c8bbb12fc25744379c760cc4317438986aa1e9c43e85dc858f01fc185870d057501ae1c4830f058e13cc3bb8767103201ac61c84350dd901ae1c4806b061e0b1c21b80128ecf0e24035830f058e004c3b38437869610dc337863905b91d9e1638389061e0c9415d84f30eee30e426c8435071910de15d834b08321d9c21b801904fa22e40039459060d10de051854d086e18b23b3c09f025e18bc21bc6630d450b7e00c82df08110e361c69054823f047c08e843687130b1c03584bd00fe0c541bb92c11bca3924163806b097a01fc18784f305760c541c487670f4b051459381a511061e4e22586c08ecf0b1c19285d506ed0e261bb8777069639249608767071220f23b3c3771bca1ddc379834b064a1ddc28991990fc20e8c30e845b107901ae163828300d61d7e331834a80d701ac5a644e98cde0d2a079c1ff032240440e380f309cf15fc00a42c787c2004c148807f07ce261c18781450ca62a1c2798da509fe139c3bb806b0eaa17546188e8b10a6141450b8c391132136402782c689cf13fc03f83e7130e004c3298a871b4a1ddc1488a8507cb175466a87f30f7219d433989ef06930bcc41e430f8eee0c3c3c690bb0f2a01fc1f38653061607fc6d283e10eb213fa187c78d00fe0aec1f282b7061e07fc85d430f8f2a1d9c1a9834b097a01fc15d875f00260f8418783490032139c27184e9091a547c18344e990a619f434190bb031618f2273c7770d7612161e78306861f13a4273830f090e1aec42984850cfa1a0c0df863c8ecf1d9c3b4478f83fa376c097830f282207c23b5c7e32a711d7e3af876700fe194c1f3876986320d2a3b3c7a908fe2d323afc75f0f1a0f8485d879506960d4c331857d0e9e00545a388ae8ebf1e343bb807f07c20c2c1f38da5217607fc27f87950eb3175454283530fe60cec3f545dd88fe1caa250cc311906121c539919b09bd06ce243848d09be466c18340b58896214a03fc0b5152e12843ac801300fe02d454b874906aa06cc3d788110b6232a20d9c3910366004c03f80b5152e0c2c1f085dd1c9a1d7a2eec85107220c2c0fe84ff03662a6c53883f30ece006418980070cea1774347884e8ecf004c03f80b5152e1d243b38a950ec233fc28247678eb213fc1c881b3153602d454b8a7107e636c40038675109e076c2ee831f0e361b0c3e487568ebf0d5426f875f109d1d863688c8a8ebf2a6c53894c7000e2a24707919b0a463f023acc0b5152e1e3403f41b380fe02d454b910f1fa902d60d980b5097a214c03f8a7107220fcc27f81b3016a12f42568a9b17ce19f42cbcf93095e15dc5dc44ad931605ac33a8c3510a21a3c3dc81fb8ce6221a05ac283016a4fcc03f41b380fe07ec27f839114e20fcc4c58013052217542cb8c750366073c0fc84ad11aa2a5444e873f0da2013c2b187952549165e243867d0e8e37dc54e41fb89fe0e4453883f300260a4454d85d502d61d1c18c8a9c82d7262c33184b729b901fe1c8816b1b4a165c25e807f09fe13cc53883f31316004c14883e10eaa07ec54d88530ef219cc8cc86750d1e285c30e4755890e1d520fdc39109fe05ac6d28a710baa165c25e84f307e60c2c0098291175a214ca63868f1872136428a856310a2013c3dc81fa8eab17543a38c7503e606cc0e784df06761fcc3f8877d0ef61ee415047478d1e1a3442687f11f3644dc3a383448b2f01fc18c8b4d153505ae0b584a180ea2a720b5c39106160f8403f801306aa29c44248a9b000e2a24331859709be12847078d2f02d6196e0c88c468b2f0e4418583e100fe004c1aa88491536198c0fe81ff1a5e05ae279839109fe0c2c1f0807f00260d5453888491536228c1f986750ce6262c8cc864b11a642a485e859702d631822cbc4f3072213fc18583e100fe004c1aa8a7110922a6c0038a8907e619d4339898b2332192c46990a9217a1874488816b0d82214c39985c7092e20440eb8743152a393c2828c6f05b60b8403e85458d460a6e2bb84ae82d7262c33e868f095e284492d8a9480ff01fc54b91ff02d501fe03f844d09fe0e442798a7107e6004c14887e704221c3c2ea865b08d634cc544829b0c22) (ReplayFast.packedGroup 6 0xc6c5dc88530b7719f414d4593908e45a43cd81910e9e16ec2bf86bb24e10c6e4298be70cfa12bc31e91691f265392083c487020e214c33e84af0c7a079c9d9860d0b2632ec86a4107961a1aec24f8ed70992041c18b860905020c6c892863d0b760052083c6a3095e18f42b7857903220c6c39487a9020e47422decf250c5916de5648b290ddd157e41086e10dbe530a279c50b0cba0ec225ec5770ee511ce12894b318d5082610483aa858f0ea4410870b27b61972116d583033106ce232831102ea1aec00c81971af1023e0c885051e96066203fc7af06ee1ec41da828e80d7023c239844b0abe0a0c25e8c930366023c035801300fe1bdc147407f8abe0a0c04781b323fe0d2c23984bd062a0aec1d1806b058e051403f801307c21c3c116874909e619cc33a9199037e30c22d8d25b0ed9157e04781b30cc647fc1a54473836601d4239452989a61fa46c388c5024511ce04783e100260b1c03581b31be60a3c8ff834b097a0aec1d1807f08e608b43a484f316de19cc33a80351d1620248cc864a8a0b15fc36f876c89ff314474c852f0a66203c05c857f162a453a26cc2390ddd08b61aa822d102111ce8ff834b1a5e1f2400381fd025e0c1c35d847303e2198c0cb4473869611863318630845b47fc1a58355057616c4230807900f6176411682c3800e0c1a116c3550d760b0c69787ff04590b0e3b88f3f267e1b4c35482c288c316c42db87ff0ee24cfc1618ca912e9112636e8dc6886f15dc6c1433b90421b7c0cc844883d30c442bb8ef9002a12bc0f482de8367118419d808f00d60b1c0d982dd086e211c5dc8c390db215dc3b6801508e612ba21bc437097a023c19d806b161a0c1c03f83d58d06365a0d9c65f08c20cec03580130bee1b6458683110bbe211c5dc847d0aee167477c850126aa14a20c5c1e90316079c25783d50365118621b84bd0676023c1bb806b08c22c3418344858afa1aea230c08f051e405403f445f8da236aa21bc33b00d62e4220bc2e10fbe1dba1c7d1450fba337a19dc08f0ed20cea1a0d2c1109e252c4284245848a09e41c7433b897a023c1bb807f05760cec347868d06824b04404434180d6023c15d834b097a01fc19d834106ee0c942ea83a30cea19cc32587810fd90ed60ba86d902a21db42be857f0aee1aec00c919b00c50d0634786830cfa0ddc3d787b1049e0a3c36c8340869f33cc80b4341874619d4339863d0c9601243c0848486770ddc1a583a30cea19cc19d8c350c950cee07b8376849f1ee420b40f7a5823a2c20b884e816b4b04745884f0f6e220a047c07f07ce093c53980b50d76023c54280f700d6198c188c6d90fb21d5a05ac07f07ce004c329808f150a03dc05a844d00d60b1c1f0831109c2137c6ed835303e61f443a1881124b6171c33186c10cfa12ba188c4ff00fe0f9c009808f150a02d419d83551b4a175441d87f2861f06cc3b6424f849e136403f83e7011e4e9a127c07f07ce194c543848d049e0b1c00980f70e8601fc1f38653150e214c33e8f7f0c7210da127cda500fe0f9c0478a850ca62a1c4c392c106f6365a047c0b500fe0f9c3298a87058e093c6d2808f061e320c61c8504861f2a1c41c8311121a4b0474591cf0f3d023e03f83e700260b1c05a84d9049e36943298a87107203dc3878145052213fc2ea874d011e1ebc36c830f084a171439791010a5e264a187c01300fe0f9c3298a87049e369414882c7028a02d407b870f107213642ea874d011e1edc3dc830f0f3e2434188c45f00ca1182187c07f07ce194c7458a86811f2c847cd87f108be2424487890d1246227c47d804f0682158c2b0808f1aa9093e00982c7016a11341f0830e81ef01fc1f38653150e29fc07b8da520f6093c279872b1785093e03f83e70ca62a1c07b907b016a113416383e1049e0c4403e81ff069e2144243835309c50d3e4d080b486231b4c03f83e70ca62a1c07b8da520f629fc05a844d130e3a6480a803510a229cc24383b5092a3a4c38d871f10021fa4365852f102a02e428f85750a0d093e009807f07ce194c54380f720f602d4226806b069e093c18882db164229ca07bc07f07ce29fc009807f07ce194c54380b5089a0f84163806b028a0a442de84f30e920c3c5428b6f1d1600d43f08899009e19bc26c86af1fe61acc27f80f70a12157c29c8f470a0916f603f83e70ca62a1c05a82c7130e05148ff8a852a263524745883b0b791cae1da88508b7b2e0433a82f7110d0e263b695db036715dc03e40b580fe0f9c4c38653150e06cc1c484f3016a29fc83d87bd0f7647fc5429513107a3a2c3c28b50816b0e2427981b3016a004c03f83e70ca62a1c163829109fe1cac6d287b90f6e16f2395c01300d606cc3d786f7a4b634da356c675142116f60a285d50c1e30e47bf8e8b0b79183e4c38a8509431de41f243898366004c03f83e70ca62a1c1c487490e7e41ea1c4c0b5036601fc1f389870026194c543806b058e05141f083891b4a41ec3dc8be50da61ab4542870509fe148c03e81a503fe1d643bf87811d16221a1c4c2c7016a01ac35780130d6603dc0d987af00fe0f9c3298a8707c20d5440885c70c1a3d1c2918a791efe39f425041b380fe0f9c3298a8700d62c8453981b3161a2a120d9c07f07ce004c3298a87164229cc4c3806b058e05141488839107a21444278e8b0b1e)) (q (ReplayFast.packedGroup 6 0x33e0678592854f41ec6a08a7e819f007c067951510a6121c266865f054e2b32266c36f16462cac0848246854f3d7434b873310a642bc32f8ac9151a29dc52f8a4510ba03dc24a835b0caa1f84085c897054d033e2359515108e2c9c06784cd0215182e34a8a12899b007c0cf813f0c3e4bd2238ca8d1542405456542aba02a01bc7f28363091a0aaa0d4cc69154e2a2455487b10c2e4bec030867103510ee65538aab14e62aa43d883b8867b15fc24d40cd951a18fc55040398bf618f40cb8018803f00e400f80cd067a3f8415980810f6230449c0860a867b0cf4066801f00720bfc60880d70cfa0afa19ec0cd003e304434182be819b007c207803900aa0dbc2388c9902122e545918487099a0cf40668be703650cf6108959705910acea6093d0803f0a4401c80550566164c00f8fe1067a1ddc3d982110c091d46040860b109a4aaa302cbd91ec90cf630287510f62405419e47b38072007c7f082b30b260a4438787510eee211c3cdc0b717711d46699806b0c0a1d449c194c10b463034037904b0fd236fc8c647519b2e4f42302c6051519133e2bf81d50a0d098e131849a803f00e41598593003e133a31fc6111b2e2c84246867d108518165498a71147e2a2c0749218899f149c17f80d70cfa182c2008aa7155629cc55081c581ce2a7a06bc4af0c7a12fca0e401f9eca00e415985931a66149c03582ff05221c3c36c80b710462ee4ad481c5108e45a429785a5111a0344101801f0ea210f406b867d297d035e744806b181a264c8e787e90b5e224c138844f00de059451f40d181ae034431e8015038e1a8c3b1875b099e1b3a2c9c46b108e45a43a7857f0afa1d8c67986bb1c610ace32f82ad028345c45f341078282036201cc13f0db222b4302882306b200e48fd840d0566041c09f86d90f6a178431893af0d46307ca1186ce881b2a5c555848d06350ace03585270d2e0acc5498a8914e228fc3308ccd0636222c11c844f16c10ace03586972582412c40487e10d06149c6cb8aa714e62a7c33086650baa192c50687f304720bcc5b04039827e1b64456860525ea11ac212882306b201ac2938b0d22d21ddc2c9863f0d2e00e451f8a8b06361a0c63a873303ea284a01cc6970db24bd42a5835905224b0401c904b10121a0c429884f0f5e1624159840d04b607cc0e083c50c1a14243cd877102221d54521479b98ea2ae23b8c8970dd918fe035870f152e2a045278f270072186c6d8880d0f5e30fc0f982b28b2711ac2c987b48c0b0c5c085958d0bc236c45f38691064621343028a9314e228fc5458a8f0bd61ecc8e346059b2e1dc22f0c6050c120ce686a865c82170c5c09f86d908d61e6c6d88be70c7e1ebc243952b108e05a4302860922d20a048fe844721aa07042f084fd021607c419c479b88d6164c3cd48ad982204fa44fd503014922368b890751519222623d8d7090f721ec30048818b7229a243fca971502480c57c487d8a2a328c43dca1b01c6273a43cc83901c642241ca82f708c502261d9869325a2475c399848714264afc04445e5880609fc98b92bf0b72222498292b10bf50b4e2f282d290eb04740e948739b2e28b433e9155095d17fe3d792fb04b617fa403c26b2211028607580a1072d11c623890110486201a437c6d92936208a436c2510569218e3e289be90c31b148e2885f0fd2224c00b82391709217e3628b6f22d6207c458880890b31a8c097863486d3212419986a284031ccc2f192d11276408c40f866d1012284c1b5836908ea12e44aa8201028e1b0242bc8b1103d21564e393ea90933454098825b222618d2421cfe50016043c0a2843c8773039c5e186c50d1e1a3442885e907720c7c1ae8a12907f435c6d848378f2a1dbc3b689e127b63e62017c02f005600b494d89868a4f149c4c34835a08a2d4a419c23913d520be71e89d68a2f4a5c55441a990121f843258a0d0a2e3212063c9191012031c49681a8841f083c137482b8a222cca412c6c701d51ffe40f838717051ff627380fc88eb178c85c8e2b194637e423a40098bc600223fcc1750da63d249ab81d525e91fde0c8807c861f2c9c18747f58782207c46892170522067a3f6c897103d1fae8d98aa88fcb0ad4910439b8da61e54423844d230e148c30680db0735005e1af80168d170d744dd817f11e21a2c37f47e3853e3a123efc7870fae09e43eec19f0e5d173e33286c10c96173a3e4c2310de11f1e3bd8cec89eb0604360400d801a13d44e1429fa2320a7c41147b58f3618f42578639224a51d23d9d0b9232e00023d5c6df0aea1db23d3c577002a023e04781971a5d1d763688de886731d7417083388f3743b425747578eae1822348c69715862b8429a86911dcd1dc6520885b15451da6ae18cea8ecf19fc3418ae08eaf15dc32e43af9e3e2cbc1d7475184c63ec465a472b8aee005221dc43b23be183238fc3170c11130613b84c08def175436081f30c1a05bc2848c248dbb1b143d98bba8d53076c96745d988be148c9cc445186ba0e542288a0d1d1230348e787e087371c2c114839a8b9f1a1440440ab815602de03d807922d22c9c36c846b03d102ae055807907c645a459391bb098a134423582ef08260c1c05b83d5072102de14886d90e1e01ec05b88e3224e173a055c07b015611ec208810318223c622e2d01320e223346ab431b97ce) (q (ReplayFast.packedGroup 6 0x2b2432f8165081a2a9a0b2c9a3181a3a241ae91cf1012059422788a6881b11ac24e89d106ea3a4c5958e3105c202b423841a980c2007c0d4889f052a00bc206846b093a27441ba8e93165638c4a0182e1015a11c4294c65f107d11c60cb819103320064593807d0dbe1db42e1829a881b227c9e393fd14b6290453986eb1a8906a600f806108a6103463484510a5e0bfc20681a90d121a3c74394c11efe4e045628a470ff630341f9885e835310344278d6f035241ec1f98a4c88a3314c3438aca8353103442788531ade41ec86b81a9149a2aec07484512431114e0678592881b0a2c4bd825f0d123dfca6082d5158a291c074921913360fcc228425f8516100c26086d912f609fc42788530f5e121c39c92bf099645546f78f4280c3018400f840d052a0144553409f803e25ec00f828b0db20c5c5a1933b0636121c04f84ca80c3018400f83b30636473c2068295278e296c52084530a2e546c12f8d6e88a7473c18d801f0766114ca608733142648ec63a8a9e88a71b6499d854b14b62a7c0cf92a12569103618d848700c2007c206813e800330348e78e890fc236c434187b1149a000456c440d85164afc265831701fa027e6f6809f064e1ebc6d885e0864f1b643f141a9a39e0ecc0d48aa9178635bc18f825f8d1e284a0d4c48707660a2c95f84cb298203f46f687330392284a030c01f00a3500c09f401f803e0514030805113562bc454b8aab091a06a442986890d1e1a34206869b159a002c1f58a69035e304457c41af86c61b147ed881f2436179c29441a980c20144035958d152e2aac0d4801e80a301445498061154e123400f8145035e214c344868f291240540058aef18220fac53241af80a22a4c0308aa7003e01ac06681a99872365c347863e819b4e0c6cb4051803e014403081450352473c12f806100a2007c0d491cf019a05141f58e8b25821f8444c804f035e405464183271822067c4378a60864f11c467e8aba8353104423d938f02060d1c2af813f115a4d8478c94b7033e3cac3ce877329364552066c01f00a201840a281a9239e033412fc98b15122a345458c0d1d1214542ea88090fc2158c44c804f2256229a066c145019a097c148807084bf473c74592c110121f843f4814d113216bc155804f035f2a8467e8a9e8353104423d938f068e157c09f88ad0432114c0cf94b71dc647b48aa877280a30184035802f00a206a45448a71151a303474491cf1126113c11c8e1c8353014400f814500c201ac699802f107206a414a93c727fa296c5398e111aee42243368671103e21f40d741a980c201ac6998051019a0a4401791cf2582412c3f088090fd224240a685af055629cc0d48aa0819b2f9c32f917080a301ac0178061003e05148e780cd052a2a2452d805114e503360a28c3900d60c6c12f802f0522106c193848d298e0afc05b8bb901990c9e20d8291028a30e4035831b04be00bca6082bf016e2ee43aa8a9e84bf01ac8e7802f1a661a0c3998d6f04be2a245478e890bd63ba43f4881f0cca249c82282a5910631d212fc68301ee123455185eb10ea1fb20bdc12d15b501860308af1003e05ec208808b06de462455e8acd193208a428a80db23f22e0a0bdc06115e2007c12f817b18723fc20bdca81152e2b6c6d885eb10fe3a2c614870f0c362032085c5d50e8d01860308a93003e097c66e86831b6235bc3dc87b71d16042a030c01f00c205ec038806a82f70184212801f00e205ec12f86970d062f9c3998a1303ae471c5478c390cbe2a320bdc01f00c205ec12fc25f05490a9e1538a56854b2c9c586425f88d603ca0d4c35b22d622c4338881f10f2225a0bdc02f084a051434b8db10cbe4b0474587b10216297c0288a7682171a0ca8a846b028a30e44238b27034a07fc623818d110613ac63a874b15690146960883906b64b1c11b8dd30fc238440da890908c60bcc5068067054a1fcc7db855900a101862c9806100d6022c067c65f055903363aa8a8a80c3164c00f865f055a022c017806081971a8c01c406188360a4423581450b260c6c61c86830eaa211c6b79515164e07fc623818d156a13ac3a5401f819e007c0308a9714d22aac1b1848d052a5634a03884315f10186067801f021601845498aa7091a2f145778d9710864e0a030c01f019e042c066898b1512303474491cf0fc21fa4404892701962a3403094c7064e2a3c79e86711ade11d493b8a0d106901868e7898b10862a543d88bc517863f3c03086711115032e066801f019e2a248e78e89181a202451f898b021611ec4228453298e2a3c42391690eee1e740828f190c1a136c28481c70dda1dc40bd88191036432c08980ca800319942f591c7141a37e4089800111921dc2066c01f1eba033c08587b3215e0334159808100de3f941b1848d19063a24005824f18260444530889704be215a066cf5d215e1844426868f0d1a210c06681a9181a40540378fe506c61234590800b1012299c12f811111621fb2446c823033e526a3d9c01f1eba033c08592c10636473c745848d1012263c52d8a4108a653045518e4b1a3a3bac2f685ef0f65114e23d884d0cfa1a0c4239169095e15fc229484d857e210e0cf886e82173d746998295154e263c5398a8914b629046968f270caa473c96087e1021620223d9c25f102d1bae40d86eb2425033e06786830b25) (ReplayFast.packedGroup 6 0x307a04fc41b0b261e5442086d322021cfc04f804b8baa0b0402582bd10ca158a094cb130251098e0fb800102ca3e4c5dc85230aee0f0a0fbc26303ee3fc2131c1f704c6000436982e484c707dc000879504c611c429442638d060004369879503ee213c3d7876d27b63e6422f822904c641ea0bdc63902f507de0fb80010f2a1b4c1c541f782ca000200fc001018607dc00f8001098a13542b38fba89ab131400f84d5000107de14c81f68acf27440c887a916190e7e8468da083ef0e7c00f8001098a103426a829527fa290452d8a73131e1b4c3718839106e2a7c3d78c770baa335433681f71f361e2a26ac40d08061e5442086d300aa0b067c98bb908fa135425e85770c0e142c16044c580021b4c1cf82e50002007c3ca8471073e14a223ac6d31bd2100c3ca8f651f262ee423e84c512a6238c8934471979e0a2c3ec873488a70c5c64e856d260a0f621cfc0010f2a1b4c0b2848305fa27841cf84bd19750e7e00087950da60594241838b85fa27843b787af1b610bf65eb8f98803f0bf400f8a97149e2b34000831b01862a0218dc9a1073d0bf600f8a97149e0fb4000816509062a041cd8fba803f007c14cc47b1f26000200fc299003e0a5400082fd1f26164c226894685fb00043698299003e0b96341884f0f5e20da14cc0010906007c14c813f00020c5c17285930eae32ea172c6d30f2a36c43d7876f0eda0b4e19691550e710a6609f801f00021e542fb82950a4e0c6c24382990f363e4a14cc6e31b621a0c3d787f91512290452d8a9f01ee01342ea86611d6e3b1200fc001003e22249b0847b26ca05949ba9284803f007c000816505320b4c2c9875105650b4e34182d31ade3a9214cc1650e7e0a642c99100853336c43d788a1197505963ca85d9027d027e55d8a8b202a2a7a00fc001003e04fc04f81650452098a04fca7114ee41ec590809e84c701ac1318d3306b6524c2c94263800226841c94165800204fc36987951f320bfc9ed8d830eda1ebc2e185c11b62098c319401f8f2a1cfc2ec838b0452349c1ac801f00d629c451e8a77013e3c9c31f409f8cbe164c539401f93422d82000c09f0532000400f809f080a159c57889ab076620e4540816514d23eec14a8745046e11ac91a82fd16262b6c0f9873310a6420461f8a1300364b4440c86ee82cb000400f809f080a159c578816516262b6c2298af1135625ec5558abd02522b340e2c8531c3e11d4447416585222a0457883b318720a2c91a8131159a2be455587370cbe1b1435186350a5e3a245b78abd069a08c45c1409f803e027c62d816508f611c20b2c01f013e316c121847b000208a49da8af102ca071457c409f8002007c04f8fbb081a01447f8409f8002007c201856715022bc41728adb013e114e57c86c5103e04fc9cd409f8002293c578809f157a456456642e58002293c54083f315e226ac00f828b15f20184566845315563f6c744886080c30a2c09f4001803e018462d847b053211c403082990002007c1fd8c5b276a090c0b28aef0f620b949c18d6e85330a6400f45598666131c68a41a9835213b69828cae8003007c0308c5b08f60004238c42108e1133623d892e88e30fec1b6813f0327064c794944688430fec1b681a9260a077ca6b92b283531b64a5b92050ed23b8a000c1a9003e01849da80db18b6090c0b2842118d2303474491cf0fd220244938001027e042431e867d1ade2b6456585e308ea408c30084ed24ed10869da8c5b048605941fd836d05ca16e40f190d70212197c35a42e586da208c36f8e4d12a506a600f806118b608a41b6847b035252dc1dc82e5003e17f403043b9893a38c20d4cc5b04524ed423d824302ca06a4172caa9038b33945c041a9893a022c2664165a5d24b7414584a70841022609887371b621a8c809845080c3007c030808914fa05945538295144a06a40e28aef0f6235bc428905b0e8d07165648145066e2b5c3a68ab8835330e49c18ad71ade2bbc638818a82cb01840b2801e8113018400f8165011206a414a81c5052205141d98c69181a3a248e783b905ca11c43449381164a3dfc1ae80e70bd111c66b78ad90e9a150a172c2e514ed0ee6228867d1ade0ee45654451826218d42978450877304c439b86cd080a214c42784870f5e411c4a98f430cbe15fa172d1cf181a3a243f489270fc223d486b8acb1652213c6299123242a3e720e2c291028a0cdc36c8c0d1d12473c3f08899009e07141728cfd05a90b9613f8853109e121c3d784cb0e72043c2978e2b199e2ad20e2cac515661a2463a858505c906a6044801f00c205944c78a73154206a40e28aa9077235ba0e2caa1239e05141d9870f038a530455188530e661d344098542838b1b6409881c50f5e1f6460f8db1260a18c499a872d0c6907160cf8ea70b4906a6550898f0352071455441a99542051419b8aa30e9a2a7a044c01f00c20c6c2438089052a04fc0c5d2bf04fe132c07e92e125fe3a1427e932e8113018461c831b003e05948e78405076620e44c78a7329822a8c6b787331552284c044923b25a21d149e390811032207400d86ee82cb0ecc2129235081a36c434187b90f6e214c509923b03ae31d48e38ab481131b6404480b726762d0c88c8bb90afe1ff425794cd031625e435840898bd636c477480890f5e14bc7424061803e01840d48a4b14fa)))) (q (q (ReplayFast.packedGroup 6 0x1d0c659400180a2012c6be91ff0002120c17780710d0616ec22084cd2a4a15fc8e8407180a2012c6be91ff00020bbc04583070156365c1c8404b80a211ec7c980c305ba02ac02881cb23fe040421f830702663e04147811f089602ac02880c305ba47fc23d8b4d02020c1c0258133060201c41c882b71086347418a413388f647fc5a682ef06ee0e442f18315023e4054147411f8096210a080c59301860a1a028c0c300a221c41f140518186012c0288795161a104a028c0c305de0aec05583910096072c8ff837700a2104c18a85930bd64b0495b86c70d920c546f2811f03a5034632f8282818747fc00040aba3fe02ac06180d0815703449f980aa81a346ec00082ef01560db40258c5b07f611ec1bb8133051e1ec467f8315027e15640c940ab800202ac028831481571844000804b08260dd420680ab0db2197c16e8f1f267503360668a92816f0854458889a809747fc00080b705ba012c371883901a20a3c39f827b083d03460808001089602dc16e8315171a0c9205bc1650097012c08080ab80020a3c18a8325027e0b742258b8c8097012c8dd800105de25ec08083150156062c080840312f609fc02a84c104c62d0c2fe91c1266e25ec39b80b70e4e0c9a055c101009600044bd830703960c541d1837705ba10d42f1860101b64ed415d835d0469012e000839102020c5402582ef01a209640558bb9043200041bb8101062a0c942ea92c11bca475c3c981cf0f4a211a12cc00102020c5416e865f0433164c641830681a3012c608800107220bbc0808315056e046410c8f65238e034210cc00102020c5449d82dc820347fc08041f788060cdc12c4101820207dc000828f06ee11ec5a682ef0f620c946728cd483ef3044080c21900a101860c8942a80a3000403084130562018400081f700a20b740008101082501460fb80610002014420941f78002018420981f705ba09ee32f859280c309ec23a800105de09ec03082dd0516072c32f840d060e0ddc14b813103361a8c228429780020bbc13d828b051e0ddc3d883250422015466a87770c0909ee000806105ba0bbc1bb839104f60a3c32f8593202a0c1a13dc06b00c2000415d827b0e7e14fc14386a30b2d0a1e32f82dc84f700041c8835b05ba0ddc1d181cb0846197c2c9830722d608d46898819115228343764235903e19b4338887a80c3000461c8061072201ac15b816503960f8c15d80d100020bbc3418235103217cc13d800105de0ddc2358b0d22d21ddc0d280f709b2143a11ac00105de1a0c1ad881f046a09ee6cb8306846b0d6c00082ef06ee0e8c41c842508d645a40d280f71216225c11a917b00ce118a11ac8970c96037411c8396843321c40efcbab1e0a45143e9404b852e0a1c92a88710fae1b6413d927f003216fc3ef8978800346ec00080c3009505e620881ff01fe05e2099c3fb06da06a4210409f860a48140ef4001800204cc04f8a6f160a012c60d8ac30baa40ec0388a548267000404f804b08f6211c0a18a550eee08d45378b051586067c21d85d519aa1ebc0994143868e4e3c10c8ee2826701347538560813f0004025847b1822211c3bb82348097000402581332802103400082bd0266012c000940106ea0ee44f082fd013d04ce025809f0582000404f865f02ca2b4a025c09f00021e540258b0d2801012e099809f0002059420d8ad30cbe1e544208593000205943698b051586012c8804133813e01ac0008a9d150e295418d8ad302ca0e6ca0041018cbe103204fc001160a2bdc0a18ad3013e2a1c32f840d02662b0c4db86710201050e0a1809f00020a642069401027e062e0c58b43094e129460f8326853300040a18c3915c2027c01891c70a5e043c14c928128010a6605b813e828700045438a5502862b4c32f83f3013e10345588ccd0531050e000809f15ee2c140289401026601840a18263862e17820a1ca8714aa0fcc4db80610cc22b842f586950062471c297810f016e2bfc362906b174e14f43e140b7a62e3a1426e84ca813f000457b809f016e2b4c1318b05150e2a741ad806b136e164c5588d1315860406511881f0cda21f205bc26300022c14543806b1872164ca00829108362a744db8ac3027e175405b8bb9108e45a43bb81a503fe04040e3801f0286144c612816e84c7000413182bd8cbe2b4a131c14500022a1c54e835b00d62c1461c8ae10bd625243b389b715861a442ea80370b0a31d43308c911f36289a04fc001013e098c2c9940084c7027c0008a55150e01ac2c98ab1199a098c14ccad315ee26dc60d8ac3144652aa131c001013e3e94068c593027e178436c80b7062e2ee43da884722d21a8c312882323f603443ed8890813f000452a8a8700d62a7442d865f15c22b4c04f940103ef067c09f861f0db24bd204fc001160a0a4457b866106b626dc561813f0db21994411801f0eee04fc36c8847133a4354a4683ca803f17541ad8cd50fe63a3c6ba89ee80030a6400081f7013e007c2c982c11f75007e04f826303ee007c00082e5052a159c15e8aa085cb027c0fb800105831e5423886d31f2611d45dc847d08fe15dc1878d8328e24c9c2fd409f80d607dc00f81450b26027c555958d152e12343088d970d1e002c34d409f800207dc2c98263003e027c14a93fd057b164c3698145106e2a7c880874d056a2a8c3ed872710b2) (ReplayFast.packedGroup 6 0x1f141da8aa3278e530452d8c6d0cea33fc39987150dfe23ac47e8965123e450c15487bf001e221c61f814f17d5060e0008295015a1c3c56f9385109e1ccc0c18df510324b44614880c830700043d78aaf0eee0ed2056c001036e02b40c181491609060e331818284731ddc6e542358bd61a4c8a68c2925a21ccc406418380022c0c05680c3153602ac30d92c7046a1d0c4d9870f0d062f9c6d88d97090e50dc3d7825915be51e422480b90cc208e433281828473000458187430f5e1124387823923422034226853f0b3e077603180188307143c390861d1012233c4e785a703061bbc11881dc84b32f9c34185eb0062038c614800d0e9508d605680ab00022c0c0618a9b0d060d6c4d98d970cc2006c3328832815b02b410ac001036f198c57a40ad800202b43318b0a831720ec1c940ad8cc6000405680ab14da46146fa86f3103614246e980db0c1a01c2056c0ab015a198c0c541a7907638420c5c001005e461454d835b052a05462c7801a815b0ecc055870f005e02b433587850f06001c38a891712ca1a0c5f382a9185d003e11b906306860a7413a800f00061b247ad82ca815b00048c28a6d005e1ddc2c780ad052a2abc6d887af13d61b640a8804902ea0bd43b694e7053a15c42ba825b0032011430940ad836e2622055c0010e1e01c42fb8a85130e29f454380ad14e2069c148818b0ef220f40dc92c107ca19cc745821501560bdc75b8e5a8317069c0568a8701ce2a043a1829106aa062a116c5ab1019062e0008a8114e229f44c38a850e1e062c41e81b90ce63a2c10a82e705ee424c3778a7310361f142c88e3d076a01f44eb81910e9e121c10cc76328550856325845d11ca0d8c246806f1c7a0d9413841a7815a29c453e80710bee069c0008a8514ae1de441e81b9130e2a1c9608673239e3a2c14a87e908ba247c17b833f1cb5069e00080e71502295c0568a71150e261c542870f031620f422681b9052a29cc3398e8b08ba0bdc83189d70f8a121c1da88a3032241443a7418b950229c438787770f8a0ed45398d3301d71234825882e81cf00040c740ad950e29f407380eb0159040617080ca81d70004542898712f629cc606837b239e186442940ad80022a144c38a7d01ce198c3bc883d037211343f38353052a36143398375093a4c54221845d032e064405982e7183e01f434f86d9076a3a4c056859b0459039e54080c300022a045428d8506ea1274073883d0cc61134047844481cf00043bb87c5031e0ed2071c5eb23ae4534968909106462032038c00100e203aa05bc00101d502ae404824f04e63b52045c001069651a4a01830680e3000405b807101162b4418c893e811700040459540814347c4042408b8cde000405b810100e226cc5818afd01ce2b02038c0010e1e022c53b8ad101c600040458ad1159229dc05b8acd132e19cc33186750506001c56991991d06473c32582ad28062a340388e8b1011022e04580012a81022e000810101160284035874512f6001c74140a181160284080408b800202dc080808b00d61d141f98a53066e02aa045c65f0506000405b810122d62c0c4d98217239e022c54d835b1d164b0440488b1288608d2045c08b0201038e1f883e7000e4a52055c0011582510c58193ff071a328c3ff91970ef61df4412408b876602ac050800122d62b04a21828b011502ae00080b7005e0284560944316062c2c05593ff15be064c30087ff1c3e4b4460680e3034d059633782dc816f000405b80eb89d20b72061c403018503a64149314816f000405b8a7715a2001c5508165016e2b2455987e700ea2b4c0008ad114ee466433a89970ce6192c4af88f70dfe001c55082ad14be21748a1906324ae0134443801705520e4c41d8d52816f03a433780b68187012c0c58054816f0004061806b02020fcc3a283e114a6062c0008afd0d8a2b041f98a53136603ac81a923504620e0c55780b7103d062e13f8351094e4b82061c0012a8201d400081010316030c28a802f01422bf436287ff0ce2288a0c5c101014200040808b0b0cbe02ac3a18d0115363a2c004863f155e14fc065400980022c2c74589b3270a002456f410180024e9a074c0010cde2bd2061c7e700ea03a4050d19901862f8405081008187206c40e80c281d300044d98b0b15fa1b148b58d4901d2217c40f906b0d1e48ec45490810ce21872074c00116162dbc40e835d06b6062c5578a9b0c2248d40748a5281431b2405042018eee07963e283b481431b1c33b80a083270004557897b1535062e0008bd106b6207440d80c316164e1456f88531c3e0802061d16b103e466433c80c282cb0ab43a2413f8d3a214c0eb8e4e826717b42f780690c3a248440785190f91047e6a491c52332207c8cb92d106b60d8448c8a110c420d3425c823707e22602047c1911146023a075c11f02661b1433c8c6901d6465c2f18a23156904ce56c89a71576178c28a8679194619dc07187ff139e1c5a08fc00127fe2b04a218afd0d8a1ffa080d16b01d503a600083f322d61b1407489b3103e439430083610a22005c40b895711ca24949268c4b0642083c9098d2305f61e22075d1990cf2521430e88a9103e030e1b085cd070e1bc2055c00115ea2b04a21916b011700045369185074e3edc5c19257233e163c17d80ea80e3186c0f28a5880a315fc36d404b86aa)) (q (ReplayFast.packedGroup 6 0x436289b30f421fa44ad8017103e41ac4dd823104822e02056c00113661e843f4895b002e41ac3c440ab8c16475a030c81d06d64b4448c87a110123ba449988170ad213ea017c001155e26cc0c18150803f000400f8061036e0a0a00fc0610506198c00080ab005e0184329828300e2080414880ad02763b745608a9b06b605c42978d990cca007a0b8c6d90f0e518c12d91451c0504ee000829105062b7c33f80310a5e1e1c13f8ac1027619842c2801e815b00043eb86d90fce0a0c2fb87770ef61df40d0876f0aca0b340568edd15822a6c7fa835b02fe20642f88649036a1a2c5578175228a05c20dac23112e6000c109814f04b636442b0417f86b6465c40f86c70dce48243728beb0036156c0da82d702fe16a432589d3086502b60008777034215941418adf015a17ac01886e70a5e207c3c3835b04fe04ea100c001015600bc3f380610ca60a0c0388a6d230a1b643eb82011bea3edc40d85091ba6036c11c819f23c6086211cc0010fce2b7c018852f0fb9080600086530fae1b648c287e705061ddc0d0876f0aca02b476e832d080d02b60008adf0bd619fc01891970c9e199484c8a0d139e551c40740ab81560c6403040ab8002018403a8b0281071f3443b931080c3018404180010fce085a041c061015602b41008239052209644d18007186a19d455391cf15721754146808319f219cc4f7425981560184100823905221de40038659186a20f422d867307ca1c543258a9f11fa25ec1a28a8b0fe61ae407b4239840201840558c3504b2299433a91cf157217547ec867304722f02041c7770efe2f040e4808284b302ac0308201186a01c42fb87790ce6483441e845b0dfe192c48f827307ca3354434824f0d1e12da11cc5d50d1e533a100c00100e202b403087e7015617dc57a820105222b047fa823915be000414891cf13660a2c54d835b2582412c048879f11d623f446782ab155e09643f9834500ca019c00f42598eee1df41da8345297908e600091cf13661a242c28c750e6642e491d80910fc21fa447e8a0d002e1fcc1868344840300040308af5239e02b436c87e700e202ac2fb829514da46149ec8ac1033e3fd47ec820115be086431c85bd0a5e3664115c0011fb226cc91a8a9b06b6412c7088beb101206d4325801b225d08660008ac114da180c5bf92e4840300048e789b30d12161463a923b0f3e1f844a28a0d1d7219ea0f2c001158102b6331800100c202ac4d98af51b621a5c34187b9015a0a445608c750cca198491d88830fc20514506825f003e2a6a056c0010d0626cc3f3870f052a29b45608ff518ea199491d8883015a35aa0e9c3410fe10646551897b151d02b634990b90159062e246899910a502b62f58693229a475c8cb86a90e66074c12786571425018600080ab015a01845858b051586001c33a8ab1029200045858af7233226dc5828a6f046e40e438a88fd228603cc8b0408386223f1a030c001015a02ac041818b15ea2bc43a18355032208e41e78061154d06460008af101862a4c57a89a30e1e2b5c67f8201107a3a2c33a84591862186c4068673037e16ac8d4418b810602b4055818b032207943878007155625ec54b8e8b0c36275c24380cb0fb60b8436741e593562c4c56d8cff000e19d48cc86731556214c399861d12f62a5c74581bf0fc216ac72541918e860d540c8823900e2184406187430bee4664339867503ca0d6c745861b17c218743f0868d109e1ebca3c84490172273c40f88b309e21bb20f2c06112f906460618527000e4664100883d08b619cc30e822b1d16186c44387e10d1a10a442784870b5646a455181e50f22228c3a78191043108ae547815f151508061aa87430eee164418885db1b91062e00080ab015a020c1488b0301862a6c0c582010002186c745870f04560184557422b891a01bc214836506cd080600080ad010602ac58180c315360004745877716061c3c10081e5155d080630d848d13ad062e00080c315361d0c9c28d97155e213c3d780ef01e707943c888a3233603ca077c00115be2a6c529852b0faa392a04bc57f0ee9020e03880ad0156020c5328295154e000457a8af1040217dc3398675107a116403089a30e4222fc38a88fd0c3a2b5c9c187330686025c4fb85ef045634940779143029e30fc7ad89da812f4b446148bc08107000405680ab0e1e01c42fb8083160626acacc8a69046e4664339867520c6187438a86ff12ba23f448f82a922861f84346884f0f5e0ed43bb82631cb5020e14a80ad0156020c12c8071031609d437986ef0a12206c04b42759a5a01860f280cb0f22228c24f82e100c109ceaee8e5a83171ddc36c81e5278e208c1ac818a84b3000414a8071015a02ac53682591bea3edc40d8509212e374a12cc00104022aba0c1c00113660d6c00b8a9b11f248d4529804d1eb60bd48a14083852a02b4055870f00e217dc0c1919904b220f40dc8083005e19cc30e871502be257447e8a61046e450c83182a904c70134443415f907a06e48cc861d0dfe1a2485c801704c61bbc0af839684c733fc6188323046227dc1d292d11359020e41e81b9233200bc0418a61046e40e46af8e5a810720f40dc919901061bcc3768231070a20643638673186233fc9688a01064626b2041c1b90b161bfc344891f1192020a12cd1990e1e01c42fb87770f06) (q (ReplayFast.packedGroup 6 0x8c413480030de2146436e864903ea202200dc001155e5684362828300362a6c1ad8617103e17cc01485d30ef6010e909850f23221fca014c35b0d8a1bfc38a89bb11e608c4403401b83be006c268813a803b0c64007401b86ea17fc111401780ea003e000801f00e217dc00782171b0231a400b8afd15f219cc00391990cea1de433191cf28a220f4226801b01964e04413873302be009440c81328037028c18982e1136a16049638a94802f00040078217003e352436291c51b0201c42fb80172b2a2c0c42788510a6e1a3c3f087a111ea24a400d842514260d6c6a0881f2246485200dc001003e003c10b86c5238a352403885f71b02005caca884f0d1e1e7c34493851b621c6c42893a328a20a440c1848d073d005e00082171a921b148e28c692a26001c8cc8675232651443a092c7131a005c413811f027e04ca00bc68f06ea214c634923520ee276c8738663009a2204065400f803e01c400d800f0d8a31a40a88029000e017455886750ce60074570871512ca187437f86c50fce17dc00b85eb026627dc04781a70006539c0218a9c802f207c5d380e5002d00763398675000e2ac4362815118d2060404680b914de031400e8a9c818b3a3c1368b7681731b1411b8990811b1b140a886750ce61c544b2891711e61bfc30e80070d8a207c30888bd15621f9c2fb82d102ae29bc00e8a9d011a121c35d83c119a6167c13580c50f823b3c40a408d811a12641e08cd304d603144dd8815011e069c275834e811b249c36287e70392023469787c11e921c6474c84f70a8226ec40784ff0172228c2bf874e803b12748f081391a5e00720c0c35b153a12741ac8c690d8a1bfc38a864b002e2594275895914de08dc4c884eb0302202429d8c4b18a2096c3d783df1e9204da0c0c7e70392023469787c11e922ddc09b922680bb001c3628151003e31a403885f72a2647146a486750e821bfc38a87210c3a1a3c91d8e8b117a16bc479884f10a60b443d7848703ae06040c7815700ba198c3088853090e17dc846808f034e09bc8cd8c4b088a13dc410820111650176544805d14b5055e40e8dd302ae442a02ec40312a6238c33180010dbe0d54282857f1e3e01743c881c30eea3d0c79095c4831f007c63486c502a2001ca8991c51a9219d43a0868f24763a2c42981d703021bfc2d787e7103e005c331818f0522083c625853309e9063e1ac8853090e31a43f3818f011e405c0d3c7910f4d063e37f801706b234cc696900324ae276c52041818fce1b0433181811c9e2a3c551802f811e02b200ec403003a254c017801882af08dca7689310caa13c440740298036003c00f8c690fce2a1c0148122828f19f424d41238d8a4714a8981511efe29e433a874101bb01a491d813f12724a8a014c675005102fe2be849a80532a1c36281510e823a2453980010e823a2c538818f0196023c1bc400f8036007c57f80710bee007c53f802901ba269c33991990cea1bfc48f864b11ee23943908007155218443f3800f14ce198c091861b152a100c24e923512a629348f084eb021e17d405f917b02ae11340f98ca0824746644d386730cea192c4af82a92332269c33986750e42001c3258663211a239447b86ff123e003c13889131186207440c89d7136a125c1e280c5024617d482c8c3f0dda051c41d8394801f206411b800f034e484a06ec0710bee007c53f80290bee269c3f380070ce619d48cc8aa90c96187437f895f01ba299c33181b5103e1b0c4e7808f0552080433e868d093626d42bb861b29ce2a52100c84f2a2a1ebc05c857f0eea126c17086a2836b269c1ad8017152a13ac201849d12a5037633991990cea1bfc48f864b12be23dc472861d046e003c8318beb05520d6c40f89cf01ba221a014c9a727022b6433a867323321ccc012881d0cea4664339861d13ee08c41c98819026620ec0af4025a5a253a200dc0010fce007c03885f7150a2bf458586c5238a352400d80250c22060c40e81b50052080454d904b0f3e023c1098c8509e217d405f80c5072a334c22684872022111c05c82e10afe1a8c24d42138d8a47146a4881d20961e844ad906b21ca1e22100c40302770dcc46540298002207483582911a921b148e2868317ce04ec91d8e8b03ae2a6c201923519b2294c12d815b0cca42043608c4b0aae00a20dac00115fa060c40e906b1a921b148e28aaf1d121e7c04888cf11e606d454d943700de3f945f381b784d600fa0dac00115fa1b148e28d491d120244479879f03062074835861105221f9c2fb83b3027642341a682cf0a5e13dc6ab85f514a602fc06480c522f6055c219844d03e6121c650413b8be204ea0c1c00115fa1b147ce881f155e0d6c54d8403093a254c6118cd91196096c09c92fb00321ebc017c5b50a1254b458a402580022c2c6a486c5238a26cc3f38adf186200942f585ed0bde00bc557808f015a2a6c72484d302ff3bac62540ad8e56539a017c0011a921b148e289b31d12223c40b823117021bc42c680ac804b1b1440f919706c2009200dc0011616007c57e8d490d8a471454289b30fce01c42fb8a6d230a37d414a93a30b921ddc2c6801b103a0d6c1af836115360094017808f0f4e539a017c0011366163400d8361103a1a0c5f389c309de00bc008402580022c2c4d98adf004a4b4448c41518f0a20f417b86ee8277) (ReplayFast.packedGroup 6 0x1b7c697857b1e7e11a402f42998532261c5438a7d02763d5c53f8151059a004453942cd8cea3a243a0429980e209f400b8011058109f600b806b07c2171212ac06b0e6e066c3a28a72802f01d400b41eba28a4bba0eec0070fd5029e68080a6830f2a240038a70828f12c41e84101a04e023206fc27d2b7900ce3c686d319ee3fca00bc033060a005c053c99513c24102019c355002e0c1439d86d10f8a037a00bc017016e005c136801700660a5405383050202072409d80e5011a1b4c3c681dd0cbe057c047835b280e121c0c387af0e1a213a080c01700660a5433780a7860a29dc08f899715962a8452f867516de029c0f58a8c814f198c0534033802e00cc13640a78da61e3424e81468067005c0808033055a09545e8866f01ca02fc10a80a702be30c439983bb0ec9095600b8033055a0c140eec49d0da61e3432f8147830e023c3d794e7109e15dc0a341018066005c08082ac830f023c6c6876f0eda0e2428282e10afa11a40ee410182020c12095d1e105ae017c4ac846f233615e42a3851f0a0d0406369878d0cbe023c386884f0f5e04043b740e98cfa012202fc49d246a03a2024c08f093615fc2be8cf30ba100ce00b83050f1a1b4c3a48deb1fe5005e00b8305057600cc14a830705de017c225804880bf0c1c021815680931e34369884f0092214a019c1870599005e0198255002e2bfc5708a6f280226dc5618037025600bc54e401780660a5412a8305000a017c00b4005a982263c5548aa314b6214c3998005153e04fc0958a1284ab00cc14a8299150e0954539429980660a64a00804301890a660198295053209540e44299860a095414c431ba46a12741ba8de90aba1b5423787290c82184c74e86a284ab0044182805f8d061e343698be7109e0126a8a84870f5e576c024825500be3d4c679846908890a664c78aa914b619d45b781b7151207ae745803503d506de3c686d3031a06dc385805f01fa507a0dbc6631046142c2bf80fc830f1d243c68bdd0d5e33ca019c3050e920d540198a87030e29e418d8cfe830f00cc53f813b150e061c538866316de00d474580910f3e23cc467801114e229fc09d8a731a6612340378fe521fa06da0e3c26b059d0636369878d0d5e2302019c355060a1d240e380c501ca00cc10a884f0f5e1e347f988110a12171c0f282990ab500ce0e380c506aa0c143a4818d064200cc0ef432190a20c6e3d786d301bf1e3406f418d86aa1d24201818d0a42256436b8055090e4c145b982c917ce18ac38183d30c6a123c72241c7860a061c0e38d5b060a06363a48ff280670d543a486d30f1a3fcc18d86b30d5e148c5de8cf32336175c0c68033088a015426482c8838f1d24003898f15522ac45448a9f1fe6071c2848aa3298227fa0e3c7490da61e347f9831b0e0e1acc35785230452175c00390f306aa2a247088663089a18dc0e38bbd1e8e136c3884187860a0d543a486d30f1a3fcc35986af0a46175c87981871a5e037a18dc6d30f1a1ba2187c49d1ac90c16001808b05a300a414140f78cea192a045c00305a20aec0e58305041e112c177815706ee46641d186730cea192c07b808b07210c360c78f40860b000c007430186020bf4183430185de365c14a80c30721003e0ab800f05fb198c00b42e58cc600ba168c00303960b4410782bb02ae0b9417b830685f712741ba9235262a110c73f80b309c90bde36c866305ea0b84204857f25e90bd633180ca85cb055ca34837685bb001c0ab42d786ea47842dc95c885a3000c0ab80430006003a166c2c302ad0006000860e859700043ac42c18002194215ec0011fd50ae60009450830b00040c240e1800203820b0c00102c1009e00080268563000470942278002089a154c00127c10a760008c0085330004a1942178002085a14bc00121610a1e0009408843f000410f427f80020dfa13dc0011fe909d600082b884e70004a21426f80024ffa136c0012719098e00090aa84b3000489841c38002070a120c001206908e6000898c846f00046c04231800224fa111c001173d086600094a8842b00049c24213800222aa107c001083108060008e8283bf0004a1b41c980024e8a0dac00125c9029e00080a6831f00044f64183800226ca0c0c00106a5057e0008a9a82af00041a5413b80022a12099c00114a5047e0008ad08237000458140e580022bf2062c001161502fe0008ade817300043d640a180022bd2046c00114d901760008aae8087198c008402980021d7a008c011011e1aec31580be801f000415d82c30695000e001800f042a0a0a007c00314fa007c0078aef15e22bdcab38001178a2bd442781db186a268c5b78cff0cea02f45e0801d8dfe44dc18f89270141003e03a800e80374b7c55c4017811e004424280148023069c047919b088a139c679400f8002000c57a86630002000c57b8af514fa001c553802f0002000c57a801f15de29f454995c71aa2000457a8b6f006a412c33a86731781000e000801f001e0a0c001866315f9000e0008017003a2c0c00f8c690d8a003c329828300e217dc0018827238e00c401b85eb1732043c29e881f232e046c1ae835b0ef62abc54d801123c24612001c0030cca0a0a001c0011606568463486c5050617dc00d835d103e17cc00185d30ef65294021400386ba3f24362881f2b421bfc325868b123e))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc33787af006e435a052d1cf0f6235bc05e8cff0d1e042c3258a13124a0c7c0424063801e085c01480030026018c003866300422aa2031c00305221ec45e28db1109e001c010810b153d00a60018013001e001c3318aab00422c4c427866f015a190486b4021893a0b5c4ac862b0af2151c37d86a48027008400981830276039404687450052057c1ad8267280e0f140eb80a50506018c05f85eb17320b1440f4063802604ec014815f06b6003c010874501ca02941418fc90006023408d80d504ce0f14a0381d70306051430880c3084a018c2d6844d1d320e5405d817720a5030e14181d70276057c00186e3001e046c0a2805d1ffe1994330848903061e2c32582a10b46274a052c13b0e8a000c046800f01ca046c06a86d306b6099c1e2940703ae060c10b829716de4b0474c8d4110121b2c40b80bb17d60ad480440298042004c09d87450006101401482830952029405f91c70d4e3e2a052c4050376321c99a8f8f01aa46e2014c021001e004c10b82970392213c91a82148027051401080290632004a031c6d3082e128c749914510d64aec9fa81fd025e018c0f892a7097e177c631859d0312191403e4013801e085c0078013130e41ec53f8a711502295c4278bc50d1e1a342498809218602f407b40138026029407187b119fe030a071ca9514ce0d6c9608e6517163a2c8e780f281871ec45e2884f0d1e1a3433a8c35017a149c00e8886814b004c0078af913562a5c534835b04ce501c5c58e65092a124c400820680530c64010800f052a085c014874514fe2a045399235014900a60078217005248d46da92350042051433a80c3019e30d4071938a819f003c10940c3a46a19d40a28663000600840678c3501c62b640618cfe81c7473c3d88d6f19fe02f4347899b14c2221c0348fd904ca24a42ea8084819f003c0018b13109e030e3d780368053003c10b8021052a0ecc7dd90eb0f622f1467f884f090e4f4c735868f190e0c4c5094021804201ac00180290506194c07180e502be030c0678283030a18e4091d3ef0245030e14180c300ba0a64001818305060a4431c835b0dc63de43308f470246036c101839517d6113c4184123a0863d1a071c31900530a44053800f042e0a44014907b14fe2a044278bc5021629d2038c64b13de074a014c145004200a4a688021001e085c0a2802900e2149c14880e315f22c4c56d8abd025a2a5c8b989fe80e3149c148814501c619bc03882ac81c719d461a91cf01c6044e54a92c11d1603ce33989b481c71ec45e28d6f017a042c0df8a8a80e301ac007852715f22a5c5b7835b1d1600d43f0896f08b2423a014c00f042e01c401481df01ca2f1408d4071801e29fc5388a81202a29ca014cd33001e085c0358187000e149c5548aab0f622f1473280bd186a06fa010c41b001e00a414186530952238c01080c306ea308c9408e3f26be4fd400c86df10d615ec3b680e300e20ab433380d481c71b7c18640c383ba00be0c280e4804312a4141841b026248d499a846d12b24cac8a28f67254e13f40fe81f100e212fc7588021189e05bc03c82af0f1d00a60078217018600a453f8a81005e02967bf8d6e805f003c5408987246a28545394029818600a491a802f001e085c14880a481870a44053c1e501130394007811b042e09ec13f8747057900a6007821707660514014800701ce2aa2014c02f005204c439b81310da6198c007825521f20a7a017c00f042e01c401780070cc60ae491a82630d1233fca8a87af015a065c0cc86df0afe063c28384af0b7e1ac2017c00f042e0a5c050811b057a022410a40298116003c10b8291005e00a491a80a58cc6017c3d7803729a1017e955884f1626042c16a40378da612741ba8e6905b600dc3cb85230aee16642ce40378fee539a017c08b001e085c14b80e501aa046c5e2884f090e19f410a89590262075431a40298522003c0038aab15522a7c5e2810b1add005ea8186a10575003e03a8029001e005c053806a805300a41778017001e01ac06180a505760fbc0ab83b300e2102c1804029801e005c03580c30e8a194c00b800f00d6030c3a2813b113e0a54539866301e5003e03a800f0052005c1f087e7005e261c5438a7f1efe29e401b8a7d00be227c51e83550e92015453a82c90a7204fc727825b10a6044c38e87331009017e53c8f7f150e005c03583b3028a017c53a40378276261c091402f802e00a403580e3018a2bfc5618ae1000e00dc0178ab081c70fcc1d980e30243085405f80e500be0792071c7e7000e04845548ad91576038c017412187660b94073caa329822a7c02fc13f024100a602f815301ce00a400b806b05760adc1f783c702560b7428140e780be005c035802901ce051a0a9c05f002e01ac038815300520aec00b82b707de0f1c0ab806b000e0c1c24e82d712b218ac2bc84ae82a70f848098d570b7e054c32181ef20e1054e80986a301cf04c491a819b060d017e02f80e700be005c13e83f30cc604ca02fc01707c201ac02f827d113e0d540a98749031a015417f95d10d4618b431781392779054e13b815284ab09543518634831b005c44f8749031a01aa095c49d025509f600b806b246a04c412a827d044e051a14cc65f023d051e09886a30bba18d202fc29901ce005c038827d113e01ac1f082c106ea051c24e82d712b2) (ReplayFast.packedGroup 6 0xa3400e80bf042a16146188c75039e220a00ec337246a0722000c319001e000c10b802b003a01ac0168a8114f2014c44f801714ea0c5c6188001090e19bc53e92bf14ee3cec07e4053805600b47bf800f1502261c00e83e1042e051453a8c7510a619cc33a81f3039e289c3c082ca805b007403580030e8a25ec1608003003a01ac3a2897b07e6003c0158217005a001c038401d8056003c10b801d130e2a047bf86750e6629d463a923b04161e0441e82f319f100760158003003a014c00790af042e1c3c0318c35239e022405d94c715161ccc4764063801e2a5c5278b1315b60d6c71e92c71c9608b44274053803a000c00782170056007c0038053076642bc031875d017902265218a470d1212da031ca4f157a29a45898adb009a214c39990e921ce284a00ec00f042e051400e8089001e085c0158145000e00b40318071931e01c2031c0030eba007a016c00f0252033a00ec02b001e000c10b801f000e014c00e81450522018c05d802c80e3530425b8a9e80c7003c001801f000e033c555817b048a41b2029c3b3179e3eb40c8402b80560a54029806b0e8a54a444f405380560a54007821700a6261c5408a7314ae473c0318a3d14ea175419f8fd90cea01c2031c00f1502261c91a8a7114ea4b04745833f014d014e029802b001e085c8578063018602ec8e78c35147e29640568a8a818700ac007800305ee5662031c05300c642bc007802b0006007c14a8181042e198c05e82fb23361e5c0ba80ca817b473c61a8a4114b62a7c056c5d51fb202b434788ec80c7000c00f86d10056018a029c02b052a003c10b814500a6022600e80890176296454585d502d612b47ec81db015902260078a9714d219d41ad8b8b1d1638f40fd4053828a003c91a8fbb14b6263c54f85d5096e3f6434780ac8057000c015828b00d500ae1488003001e085c00f824d0056261c5408a711d16473c96087e111ea25345398a750baa00a43d7953905e900ae007821700a6000c00f824d003a00ac04480bba5824b1c056cc35014f19d410540a59a4e33cc2bf8c9c811330d4001824d147e19d48e78a8b0baa0a34038c8ed0d1e081a029c00f042e000c00f824d005600740a28291005a4b1c30d92c5186a05140fd402d951617540b58747095900ae001801f000e1cfc0078aab0a7e0bd2014cf9b068a1fc2010c78106921fba00ec02b005a3192009c69d0922214a001c00f002600740c1813b01ca04cc08d83f300061b8c010815f06b600a4046826705d204540888053018a0a0c32f811f010a01747ff8070810b003c3f2407186b6060c1f9826705d204540888053018a029c14140539ade2dbc21789ca8053007409d802102be0d6c00780e50236004c09983f30006060c14880290506216c7e480bf00a601c402e84a3010a3e6c2ea81e4810b3a7c36980d5071d01c61ad83f3089e38448bd82f9045e0bac0ac881713a610aa029c2830cca0a0c14886e3023603940c1803700a63a6433087150dfe238405240538506046c0728183143219843254029801e039408d813b07e6085c14b827f011235bc24a849316de1d1c34487e90d7a2274493805300e20212010c01d0276004c09983f30006003c072811b0042023401483f31b8201747ff82830dc600dc053c66107e633340c188a514321e2c44a40298042003c00e80e50236004c09d813307e6000c10b8181052e07246b78db10cfa085417d919b0da603542bb84bd0872126a010c01d00420a0c017801d0276004c09983f30006003c072811b00420a0c32f811f080612a4148895300521b54290805d06ba333405680a7089e387411480d50e1502b63308282814f04cc32f811f006e060c325871511ee238450c86e302660fcc30681e501b6448c1cb8269047900de34281f518ea0792010c291014e007601b801300420c2c007801d130e194c53f8a71147a2a045438a571ade0a9c133868f0d1a206440d82931395007601b801300420c64056830b001e085c14a80e3003a1ec46b78bc50a4e0d6c347868d092639944048c35017a192a056c30b001e2be44d58a9714d2293c1ad8b8b015a0c6410b40ad84ce0f140888115280e200424989cb0fc2277c2178edf0279029611e8655102900de18c829100260084185800f042e00dc83d8a7f14e228f45408cff109e2f1424a84930d1a1f843f48899124e042c3a38053010a1af4038c3bf02b500de00782170522008401b84250a4e19d40568c35239e044c3d88bc5014a02f42498070815b003c00980210cea149c57c8a97006a2dbc1ad8e8b1012057422c883d05f22d8201bc00f042e0a442938187000e2aa455587b1006a19d461a80bd00e100a62018c2309520b5c8a292ba80430c64009800f042e06040148987046e41ec53f8a811b6235bc50a867d1efe29cc01082fb0536466a014c00f042e00a414a80ad0176004c44f800f0766198c001801d0a2e00dc56c401d8f6233fc00e40bb8c2200a40568013113e000c14a800f042e0ecc00e85170cc619bc18d8aca803b227c3d88bc5109e1a3c3468c350cea02f4857801d142502b6009889f00061b4c031c00f042e37a47dd4029801e085c00980290e7a0fcc5279077149a25fc3d88063142a140a031cdb1004100a6148800f042e00a40318013001e42bc9558c35000e0ecc33180030cea029456c8aa9006f)) (q (ReplayFast.packedGroup 6 0x9456c89a70cd208d2012c00106da0fec56c801321263d844d3938119fe19d43398c310e6618744da8487041600942d58af913ee188c4518203021e02b41ee8fd1016246e204fc02b00161b146348151014a2b8404f880b15a637e440f94850cf20dac30e85cd174e24ac38986670ad214f427d409f814a00041b683fb1ec2085c4518663015a499c058939700fa341c2af94b7013d02b600085770cba13e41d640a598d2003c0154085890e4c14429867d0bf500ae1d9800b05722aa45518ab10fce1b14a8981511a9254c4551898f298230c433a80dd1425002e042802b0c22002a045ca3f018209ac0374063979205441668200805700ac042805d01ca0314050811f1fb62dbc74488090cbe060c03187af052e0224046808b0eee228c4ea81a50cda192a044c00101ca028408f836d0b72022414880a101ca1b141d9852f0e3a0d340f282050481022e00083fb06da14146ac86e10eda1dbc2be821d260a0f5a042c02b010a09b2044c00106d21a8c352408580564e44015820118d2003c9c540719c7a2032015c6110056002c038866300ff31a403f808515fe2a7437c8a6f1e661b141b186730cea44146a08b4f0c9616ac4e9408598d202145778a6528ae2a4a042d093001e2a5420086730cea3a241b18e3d0d1a28da03fcc6915522a245588a5b154e44147458b6f0d59002e0c180e500ba0314050815f03be1b141b1803517ce21442148e8900de3f94048879f00161d4c47988cf20b200f486786f080e300ac034866300561844000800718d2103c14885f7007e2bfc54e82170df21b141b186730cea054440f87210dfe1c5430e908d11be23cc11d8b810de21ddc82c805b116611340648bec807f31a40388aef15263f6c5b78e8906c601bc7f2848d101209ac87e814d11de00fa038c001212601c422684570abe208c1ac800f08022a543398e890d1a38f44da4071a12620f42c787790cea0b3438a8401152a259434683631c7a1efc590406ba69a0002034caa9131e2a245588aa70d8a05448e28e8b0d59016e000840f0abe0d544118f2926c22ef42bf850b068e4122015c02b00b600b2031c00106da4bec428825b090e0f5a02dc00107fa03141b680b11ec216e42a28db117ce1ebc14b848711461eac4ac402b805600b6000836d22323c7c04c93c28057198c00ec00106da02c400bc5b90a89003e84982cc800f0e04000c00105a2001c035802d0002003c1f083770576060400b802b082612741ba94d7063a07cc19285d50f25005e000802d000e01ac02d80170039016e016800700d6000419b9235082500b600082d10002003c1078001000e01ac15d81571b820b0a014c4671109001e00082d1000d007614583c6800f00040ab816500020bbc014831519fe0004003800f0116007417780290896104c36887af0eba0e44031802d062e055c331807f00b61e640b4901080c711a48cd8b3b2176148c61640298002022c00e8007082600a40ab40078002022c00e82ef0576001c18a8cff00020aec007808b003a001c22582ef00560e446cb83070e7e1ebc12288a1233600b418b805b82ae198c3048f3b00fe43cc85d402d8002003c1778d97060e055c331807f217607fc32d402b82ae25ec161400782ae001c18380298cc6029200ec001003a104c0458157010a059200fccf506290076000800f06ee0a3c19285d505220bbc3d8884f0e8e2142001d23b1a1d000600780010276046c00e806b02be0d6c0148283000602fc33f85eb1dce216c4a481e504f631d42c28535009e220a001c0290506000c00e806b003e1b8c000813b02be0d6c007811b030600ac099865f006e079413d8665009e00b404681b5009a1984029cd61123624843f0940b00d100b61ad82830cbe079402780370c22212c0c1870f05221dac8a2802d0d021fa42d78927203a014c0a5814f05d22fac102827080a71a041ad804f0cc2173c6488f9a805b0d6c0f2804f05061994330802d18e9013e74791be805b07940c1802d0b3e088c750402d8dc61fa4404891f0c9635847cd814b0f5e350c174402b80520a0c000813b003a057c001806b003e003c08d829903ca0a0c0c1863900b60c4c3b584ab011a3a8c0a2835b0cc231d43328c811e8e0a8406d851a8053000c00e806b003e00040af800f023604ec0c18217005202fc10a91cf109e1ebc0f28c752172161405a81450232347407785ef0e7e05540464029801e085c000813b003a057c1ad800300d6007c08d870f0c2200ac09991cf25823a2c3f487e1124e23d40f2827b2236407404680290f5e3efc12d82e90782052c0858c7480571844007821700060074035801f0002057c08d813b0e1e05140f2827b239e4b0474587e9113a249c80e804f1d16473c96088090056047c31f805d239e060c453866d046608aa015c6390316048c02e401d801e000408d8003003a04cc01582830cbe047c0f2827b1dba02fc18b867f238e31d40a5896a8057003c000813b003a04cc00183f3003e085c015821504be1d740e4402b801e000408d813b003a04cc10b91cf00060fcc00f870f0c22093404681e504f60134146911b12521e8434790e710a50076001800f0002046c09d8183028a079400e828309523b7405f867f238e31d43308585021e0734513928100ba132c080401d8002003c08d81e504f605140018217239e) (q (ReplayFast.packedGroup 6 0x42c36c8d010292000c70788730401042e00087c501fa040445181051d761c7a080c0010db203743b78505296e4d849eb810505b2026207ec0010f8a1b6404d85b081f303c400140f79d760002075c36301d5011600083fb06da011418884ec81e700043e286d90e8625842248c9528f24b9c9b081350c7605b2078c0010f8a1b640778be90b1251e42bf8743065a2db2077c5fd0001038e6948000819b00041fd836d03520ea204ac2172b1a42bc066883d0372038c52094c115122a8c3398d1d10320252071d0af0176367c60680130415033667387790199037636c807b03d1011600083fb06da0c44982856b2a5e535c1ec8073050a006402281ed0679035e00086d1198103563e69222818319bc52240bb95c22b5c54789c521263a243398675091a38f432584291011024e15a83fe800702ec00180d70182017409982830532024c00080d501b9024e072811b03060a0c05086c5012605842f985f103ca09ec36e87c70c9219940fa89f30efa336ca48409380020394141836d0952024c613825b021e4bec62591c71d3e14bc05f8f1f0c4e3c2a06ec07f17ba0ad4357936080a7014c2b040d78182000c141829900020304072800305064d340c240cf8126309c064c00102060f349e140c18632000a05dc075000502560038aa702a21172005c0bb0001000e00180c501ca002c04a8297023603044278bc5090e077c063c18100c60852060c00301ca025408d80c500162f1401f81de812b002c001805d000203940b3808d018a515c0af80618da6016a001c0610006085a030c0031562002c030826d0002059c3f38aff14de2a741338363136e501c244848b012a0304570811d100a3bb2060caff14de2a74133806b14aa2b0c0d88709009a0bc479a89de80c3000c005806104d90106000857f09e500ce0008efb10da1c2a001c0330082000c955848d0186198c06040c3a98e0afa060c001008200cc0c0800b07f6029464486d3217601e42bb876d255a51c479793b3093500ce3318032817b000429185210e02006a019c001008200cc005800301021ebc05dc6d30f1a14145f4403380020fec00581670082019c02b83c900661bd43c680a700da027c03b84791df20fe42bf80f8814f00040bc800119121e8c1b685770eda38fc69740338082002c019806780020fec1b68f611912148c20e406380020db41fd80a5191201eca97900317c604e465c902504a240f2020c66300c6002c020818100ce0afc33e808b014d02d62bf8be8814f0bfc06b408b80020604208808b00ee11e407f81ff26ca0ca2045c08b217601c2045c0690f3201f2033c00107f6019c036808b014b00041fd836d00ee11e4661958b0651027e000808b991201e603d86d3217615dc77c4067800202a402d40418002018c005800300ce01e4369808b0f1a01c403b804104923be42bf936101f218dc06c810f1fca383a020d3db00821492045c00105fe1e8c038926700fa094ca6486a301ad01e6000806300161044369878d00e201a403b80ff24f64ab49b0857f1df101c63698577291a1a8c25740698002499c03e825300020b1c1d8406780020fec0b3806700d201b42404069800201e41b6833319de045c71f86a30ade4b5c24d406780020fec9cb824b0901018e3318062807f00041b683fb1ec201fc01f406380d6000c03190af149a2aec0338af91b3e30348e7837b11d9019e001800b00c63a243f3806108022a54346836300e22c82031c00b00d617dc30880030dc642bc034807f056a027c0458063142a019a04fc00106da0fec7b090e3191235649438f3b0ae618a437d407f8002103c12894d9020a42ec2394069800201ac85785f70c221b8c3f3816700c2022c0318067800e3f6c33a8e8916de20243f0814d117623744778eb711ea01a402690d101e2098403f80670d7e3b1203fc007047e450a034c9f914b243bc1b1848d00de10cc87e81c680c72974a2b8a8a80c300041b686aa8007002c001800580022aa4a608d6f1556059c00240038006080202dcd730001000e001800a807f0ad4688401ba6c202649eb400380022aa45b7806b14822a7c0018bc510a2214c55587bd0d1e059c36987e114b635cc47a804d1512099c868400380d629044c78aa900062aac2ea8d6f0216006c7ec868f014d006e3d88020800700045548b6f0fce059c52d81b7009a2a240018a2904ce0a8a005c00b0036039402e80c5014202fc362803f02be0d8c30a881e807f006c05080e50d8a002c05f80c500ba060c01f811f04de207c6fc86c52a620dac96890e51fb620ac030403f8016006c05080e5018a1b148e2802b800202fc02e80c5002603947ed836d07f63d8405086c50306085415e884f11461ebc01585eb1dd2207c6fc853d018d00ae00083fb06da02b493380b1272e157c59a401b8016006c0158af7019a2a9a015c0070036002c0158aff136e2b845588a9d0d8a0d8c9278eed15a6207c53781510bde17ac2f6817f04d627dc40a88db11e2366c5c08c330eee1e0c582805b0c3a11340d68bec805700ac9c5802b0d8a018a015c6630002006c03f840f007e01a2012d3810801006e01293910016009456b8af715de006c00083fb06da3d84012800b15ae2a9c57b8aef19fe1ebc3dd87bd2ace228c33a80130ce62f04173807d0aee049c2574025801600ac04f8aff2716) (ReplayFast.packedGroup 6 0x254a444023800201bc06480230aa212bc31686350aee04bc0b1926728aa0ec43bb82290cde16da027c001007a006c001816701c2013c333806b028209b2070c3bd0cea3a2407183ed152a262c0708a9281c73a2433a8a4d12fe292c070cb6f0965013e027826d007a013c00d80970cfa0324000802300de12bc2a885770c5a18d4933816328610326257809d8afe12fc04e40979b2e0962027c00102ce00f400d800307c201ac1de805518d2013c79480530f5e5224427809590a21a3430c405380024d842bf882106aa3d0c04b876d060645bc19787910386200c164404f80023d8405888a3053602b433e8d97152500f6331803d00060f84027806100a502463158e6c80a700041b6802d00a601be31585fa80a715ac98280311f1e511a027c001007a0ccc68a813119de045c3518221043a18d425f8b7c807b198c01e404b8ae2089201ec00100060db42dc803106aa0f84351801d006e0bfc316862f0a8e254c09b83d30486412201bc00106da16e4351803102621b3431a854701ea036431b829b0a9100c600095c90ad5006e0018ab100362a241f68a4100d6080200dc00106da000c1f0866310463ca436f8d59010a254a001c01b00ba000c01e806f006e02fc04880530002012c0af83630da216540af81e502360a0c2f5884b0e1e02543bb827b0062252466a804f0a6a259a01bc03d003600dc029c0d1023d00de00d80c9011a0384001803d00de017476e815f06c617dc0f2811b0dc60a0c0c1806b04f604cc0278665009a00dc330805281c3000c00d803d00de1b4439d8c8b01aa088c65681ea80df00f400d805d000601bc0af83630122038c14181e5017e17ac08d80e104f6216c33f8585129214d402782a481c70004048800310860326001801b007a0174037815f06c600040b893511685024603a803c80df3b74032c0bf009700041418f63184d00f600d805d00060314025811b00ca03240ef803d17ce031201ec15f018a038c05f8de5181a004c0378fe50f3e024446788f30079038e000815f0da203144338a2c81930194071800280cb006c025811b018a01740c1800301423034064815f03be0d8c6cb8b2100de3f9482584290f5e1e7c04887e9119e23ac479803d0fea19344dd820d086500f61b1803d041a0b3c17680652661032607780028097000c07b801b00ba000c0648227023e079413980c51d12036c025863f02bd036e05080c5030602fc10a81c4809700041fd81e501ae043c09881390266015417f804b011a087c4ee80db0a5e172c391862b0c59032600d80c5000603245f380c510a603c410a40c98002121c0ef829d257e0feca978be3050a043c06489f501b6087a06bc19b0d4603aa05dc74306aa07dc05d409980020fec02dc55500b5008600090bb08f21b4439f80470355006e18c80d70036008410b81810cc602643bb883d0402084c22a8c0d2176029412c8d97164201bc7f2848d06c6168c0ec87e9049e16bc0a688ef0556342401e409981ae006c33182170042000c04c811d0402084c12c8c0d1b2e3f942d181d902461f84857894c823b035c00d8099042e000c01086d110760472091c001082214340c082170da20474226812300ee07fc194412380020c44208850d00d201ec03c8577065207f416f411d84020964590848d06c61ebc83240998006198c022409583421f5c3b78095065a45543c3401b8cc60004010812300361bf462e860c8037000409180d70042000c08e883d089a006c69a83708037000404c859b0a421c0c00d409980021654080860d083a187c04c4127800242ec0828cb70c19048e01080bd000504763bb80bc82030004141818106da0fec0528c89084e18340818453013102f600080dd02020474ac980bc823b000462b860c8203000436887050862153c69340d7804203dc00140d582021cec36888770a62035406b41198002040439d86d110ce1ada088c48710a6525a080c0010e761b4428681ab04a216cc82787a281af0cac144407d80022694933873b01ae01f408283710b2a1b4430682090c12148420893610c6e0c5c06c8c8b0c521ada07bc73b01ae265430388628107000404d808281d700041fd836d07b62f8c31a84a720dd02ee000839d1c8d02be5e386588043198c010409580021b642fe876f17d20cb42c44021850602bc00180eb00421ddc41e844d01ee067c04a80bb00021b641b683fb0c8e3b8c1d8865d0eb605f204ac00101ee0a0c05780210eee20f422680eb0006050c077809481ef000414180af004203ac001809b017600041b692e9094e1792010c0eb050602bc0018045004202ee62f82170402383c64180ba8043001c001804501d60a0c05780f702021ebca448e2d0ef23b54010883d0b0e06e4ab18081042d03de00080f7000503ae00080af00061b6408880eb0002026c42141118002000c05786d9111a000400180af0db203e40888be88227418400041118506133c280852c81f3000407bc40f00831b6406e926700820e62075d3e900a22fa2057c283000603e4085811102261ddc451811501ee069462f883d01d62ac457b8ad3158629bc52a8ae1153a115433b8b19009a47a40e880ae81d71f9c001870f1c1e03ac159411580021e4493388a305060db41fd8fcd075602140e08724822703e400181110f8a1b643b6876f008a0b4a088c0f90006)))) (q (q (ReplayFast.packedGroup 6 0x40058015003201ac0c08217056a4aac002848d018602a468380a525a63bea00cc0010016005400183e1033e040c035801900b60ac400e80e480330004005801500060f840358217033e040c00c801d098619d4744957f015e30346cf820a803b00041b6864727850066035800b002a085c15c8263005a320c11c40158002002c00c80150042143200ac291003a005401b80670032000c1f08663004900de0058067042e08047078c5f1b2e2c4c16a84a127050096000809b0081005600e8019000600940378663002a00ce000809b01f10096005801d042e0a440a2806b040200940ef811f03ca09cc08d827b1d1210a4606825d0ac50096000800b003201ac331802501ba1ddc73a8046804b14b40288112803b000400c800b042e4ba42438be7010900660018019003a01bc00a800b0006006400e807f04720fb4143401d800200640058181042e0a4400183e1003a562c0529267004a0c5c019806d00be0a5c331807880670004a17926d0a460a04019402580020074128801900160db40c0821700060f8401282ff00c632e42438bf30c5d0096005803e803b000400c800b00aa0db410b82910422154c00e805f062e0a5c3378231084e02c200ec00100aa08442a9821700360db42dc80310d46007417f80912665008e13f80e480371a0c33182bc8033000400582170522051400c801b006e10540118e0f25560094246804e806f002c10b805700cd006e000800b003600dc13a90ba806f000400580190036105410b80230cc60afc33e825100060f84416870b27b61db4038947109364ecc9fb402381ca077c13f401b8c2200640058145042e0ae411c848d10a61a34347806b046231a410c8851035e559a00cc0010016051410b82910766006400d84150242017c33790d6803700641d9800b028a085c090866300450066000836d0016085c00183e12002121c42882970cc600da005c0730036000c02d800b0986006404080899bbe016c70783eb2ae90206040866300f90206331810a80e7002c00180190036019c03980fd002b19bc00a407380360064005800307c201cc1e4800106aa1d0c6f988a301fe07fc77a81730a7e402a039c0fd0015019e06281df042a214a00cc00b01ee0004001801b0032016c7ae800b07c206f46ef84c300ce025c331867d016a12ba033c00100060f847ae81bd020618e49a28ebb032a43543e88f3e80b702341f5815e8033000c00d805b00de002c1f080670e86015406f80fd05fe00540398019010204d410d8b6a80e71534039862c810310f4039c6670d4501be0af83ed0265016e005806b00021d0c00183e100ce01bca30805a80df04bc19894d50fa23c6a02dc00307c2019c02d811f0cbe03ca033c00104f20e8202dc74300b6019c29f801880cf019c2a584610c69019e00080f501b2198c31d405b8e861f3c2a68c788037002c07b805b0036019c02e811f01b60792033c05b0016198c08a804480b7002c01580988037002c001805b00ce01bc0628ab100362b4c098866701ad01be005800307c2019c034804b0016000c02d83e100d20bfc331806f090e4c0c743885280df00041b683d92a5e2f8c0488285026d01a6000836d200238fc68a8131090e214c33e92cc80cf1d0c1aa81f680b700041f0802b00b5012e04683f5026500ae000809b0175002e000800b03ca0394001806702660fd4046816707da057c062805d16de3a24015811f044e022406d402b8002002c001806702660fb40af83f5011a03940b380a1018a2dbc1b683e1016200ac03d8791015a16e46d880310f5e012a033c0010016031402e80e50006019c0af81df07d602340b380a1028a03140c18b6f10a60854344868f00d606bc08f406780020ecc0058145018a04840d18cef090e2f9c037401b94de0fd452a4015951a0fb4522400b8cc6006c00a806700d2000c6ef84c301021ebc00540698006377c7ae80250986015c63483eb001e2a4a033c001002a006c148816700ce015c5618c6915fe2ac454e8ae115ee14e433a83630d8a1c7440f815124be09ac5bd40678006038452083ed1511015e003802516de000c0a28c69009e19d47ed8e890fc2240433983f7110e0d8c24690fc809f000ca608aa301ce2a7c42983b71c9d0056331801b00060f8400a804f14de0fd452a806900ce06ec02b83c9014d01a60168fcc809f018400a800318d2013c034820101c60fd4533800f14c901a600a802c809f005400d800307c2013c2bb80010f2201ec1b68e3f1a5e1eac11280a300d1013e027857f0afa01a600093050bf215ac7c7935e809f0004933865d010a12bc1d8952f1b4e131a00ac00102ce0ecc00d800307c2005457f8af70d8a19d40a8804f007a09b2027c007136e0a440a283f71586240c92f864a802b00040b3801b00060f8401180150afe15f4000836d0b721304216856a802b0004042801500e62f8a01ec00106da02c418b841d06721682011c00705220ecc001814507ee2404481890711b231a401182011d1219d40fc8c3f0ce61f843258fdb21262bba011c00106da0df40588243083a1474042935f17c5006e001803d009e377c331804f007a000c7ae806b0036008c04b867d0002000c7ae83e10f1a1b4c038806924ce23a4125809d0a15008e027803d00063d7463483e100d6006c13680970cfa02543d78022812b) (ReplayFast.packedGroup 6 0x2140068023018a028421281810cbe032c00080090325003600580070142039436280c5000a047c0c18003084a046c15e829704fe1c640ed85a91786352442a8a128017001c00580058052000c00284a30102008c012807700f2000a002c007000a003406282971b610016003800d005203941418003004600140c0827f090e02040178e7f09ca138c00e80b2801b000c0128b43000e015c04680e50006016c0af8267000a012c00a8075018a1f9c05081330306109401a8c4b1002028c25d87e90fc2249c47a90d1009a1a0c5f383350a8226ec0064029810e000a003c003010e001a000c6d9000600140128085000200e4154867d09ae4c9c7aa88531dfe37f200dc05f00010056001809f00c5001e00380150033000c0028025004601bc251810900523a4c0444015802a000c00380250046128c749802904ae025a003c0070032006c10b4019800e012404a80188093000c00a8043804a008c04d8097296e0262003c007008601240028003084a199c5228ad315922ca45658ac52a62352425d80aa8093000c0478005000e010c00a802300924c54017867d090e214c7078a6f15fe2954570826700b1018e01281a7011e466c0318077a96e025a003c0150086000c02d86630006009478f8023000a023c00380490116041a021c0430005016e011830f296e01da00ac05b014a000c00a82ac814b000c02d80a5055a199c00c8003000a008c0478049262a00bc33e8110814b000c02d82ad0cce025600180918196021624f82e10101016e02d800280f300944118023003a025202dc08500f2024402d808880af000c02b808500f2024404440a38d321254429409f8006027601281a700b9026e012882281331b8419d40018366000204bc3af000102562af800081272fa4000409183c60002045cb2f000102261238000810f2f7c000408597120002041d03f00010206587800080ff0fe4000407b86e2000203cc0fb000101de46b800080e749b400040719a0e0002037cbdb000101b6a4d800080d30df40004067a6c20002032cefb0001018e908800080bf026c000405d8162000202dd0f10001015ea78800080a31074000404fa8920002023d3c300010116933800080833ca4000403f97fe000201dc3fb000100de08280008063040c000402f96460002013c36d000100961b7800080471194000402188ee000200ec40f000100462088000801f370c00040078002023c17190110dc23f7c3c884bc800b0004002800308ca0dbc5b384112b820eac03d83a9024a208a002c001000a000c0039449053100160008003000a003c00e80072892047c050841108ca0dbc0c0801119ae057c0658008803b0004208846505062f6c2518b0f296e02cc1d884df01fe07f40ce4007800200140078003289219bc0038003084a265c52f8ac915662b3419f87790ce619d422e883c802300042088465093a1384059830e801f00040019449055a034400880050142000406280032892079408d8183052210442328145044e1d54007802280230004001944929a1003e0008465008e06ca002c0010006512404380050017028408f82270002000c2328011011e002498a815e800b000400180872892198c000800308ca023c5918fcd090e03a442940038006003c00580050632012a00ac6670505002e000800f000a0a0c001800b00b6309c0878131004d004e0678000801f003c002828300160a62007c00f002a0004002801301060a0c00183e1020601ac005811b017e0794013867f021e1bda009c0130039005600a8002803b000c0078015801601ba009c005050601ac331802e801f0014007800b00c9003e000800506da12a425a9145257600c2005c319000b000400183e100160054002800f00263d740368181014a012c331809e8027005400580130006016c261800f000a0224331808a802700140058003003a0174010800106da0f84276859f0e1e046c08f80c5028a01a405f82150e9a1ccc00980ec8043002c00e800f000a039406282bd04fe121c063401d803a003c010800f0cc61e5c022402180020db4644807724f50076000800f0152001400a800b042e06040528c8900f6160c00e930718be008410090bb0cd210da010c0150016028c2cf83570016060410b800500060f8462f92ab090e1384226883d0f02080433a888a803b024c000400f802a0014001800f0096030433783f514bd003e00080050016080410b801500060f840a2800f01120ecc1b680190e1e13b42cf801d023e046c10a80db017e3a246068542803b0004001800f000a002c100801501120db41f0801909da06f4331857d0fb24b2441e844d0199006610b826304621a2433782bc801f0004002800b0402060410b801500060f840cf801900b6198c04b8c3b0cfa02543d7800f043206f4398832d05361dbc93380b9061200ec0f081c2801f085c0079566803300040058005002a067c10b800307c20db4800848710a6214433e87af003206f4981872e80330004005821700060f841b69001090e214410c88492acd001600c8003002a00140308f5c803300540018005005a3d72002c001002a002c001801900d6001402d82b11a520392002c00100060f8400a800b0032040ca6c825300d64ab410b8663000a00742618e892afe19d46068d9f17a6082a00ec00106da0404291927a800b)) (q (ReplayFast.packedGroup 4 0xcc003c005063200340038001051e0bbc00f800700020a3c00782ef0f620244005400f80060004030820e801700041c88b21060d001e001800106ed000e000800502ca0004003800b0e76000c4d2804500f60354177807f072201f400782b7002212ec18a4011800e002c39d8003134a011403d87610231003e0008391009e01ac1838a350629002e03a800505fa000400883c7060e0bbc00582b7001e0e441f483d50026470c18a401381e2001a007c0ef000d002e03a8001001e0e44027830700160bba008c0fd000d003e00080110062001c013807100d200ac0238e3f00424bcc009806b263e0f6c17783150a5e043c086400780ea003400a800f000d005600480070f1a1b4c02080930a4215fc0418ef8801b198c0024007800a198c000800502ca001c021809d000f001c004c001016d001e0008007087e0e4418382ef051e00241e380d3056e002e035800a801300040038391060e0bbc004800b99060c52004c06b00aa00740048067008215fc0298d2f0f9618c42a2849b008a53340f3803e8013000400e81cb00ba1e440564007800a00040b28001051e00b401d802700ba001c00b803c800f00040e586c500d601a40288229167d00160008156800700dc03987a300c90006000800f000500060028019000e001408f800b0006) (q (ReplayFast.packedGroup 1 0xe00082d10006021c003400380060004004819f05de002c0038001062a0c1c0778c830721002e003800900da2d0a004c00d000202dc003801b0012) (ReplayFast.packedGroup 0 0x1c04380050cc600140008165000e000c36c81270179))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470805 : (runProg 6 (evenMask 217) (s2470805,get4 s2470805 0) p2470805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h96 h100 h105 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470805 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2894,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z787 u112 112),Z3980,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1405,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z286 7),(R Z3311 u112 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z935,Z4059,Z935,Z935⟩,Z1525,(R u48 Z2384 48)⟩,⟨⟨Z460,Z3581,Z460,Z460⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),Z2583⟩,⟨⟨Z599,Z3904,Z599,Z599⟩,Z1269,(R Z1900 u69 69),Z2768⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2943 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1421,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z4079,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1563 96),Z2419⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,(R u7 Z1129 7),Z1727,Z2621⟩,⟨⟨(R Z631 u69 69),Z3922,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1301,(R u7 Z1965 7),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z872,Z4018,Z872,Z872⟩,Z1471,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z998,(R Z4111 u100 100),Z998,Z998⟩,(R u96 Z1615 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z525,Z3703,Z525,Z525⟩,(R Z1184 u32 32),Z1768,Z2678⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2003 71),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3258 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z902,Z4038,Z902,Z902⟩,(R Z1504 u32 32),(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨Z428,Z3495,Z428,Z428⟩,⟨(R u117 Z1045 117),Z4131,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1635 96),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z556,Z3821,Z556,Z556⟩,(R u57 Z1226 57),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u117 Z2733 117)⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1375,(R (R Z2063 u100 100) u112 112),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2902,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3984,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1409,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z945,Z4063,Z945,Z945⟩,Z1545,(R u48 Z2388 48)⟩,⟨⟨Z469,Z3598,Z469,Z469⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,(R Z2591 u122 122)⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1280,(R u6 Z1921 6),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3096,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z845,Z4004,Z845,Z845⟩,Z1440,Z2205⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3378,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z4084,Z979,Z979⟩,(R u96 Z1567 96),Z2424⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,(R u71 Z1144 71),(R Z1743 u100 100),Z2627⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3210 u110 110) u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z4023,Z878,Z878⟩,(R Z1479 u125 125),(R u46 Z2277 46)⟩,⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1002,Z4116,Z1002,Z1002⟩,(R u96 Z1620 96),(R u57 Z2497 57)⟩,⟨⟨Z529,Z3750,Z529,Z529⟩,(R u96 Z1194 96),Z1784,Z2686⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,(R (R Z1348 u59 59) u155 155),(R u48 Z2016 48),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z911,Z4044,Z911,Z911⟩,(R u96 Z1510 96),(R u46 Z2337 46)⟩,⟨⟨Z437,Z3503,Z437,Z437⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1639 96),Z2551⟩,⟨⟨Z566,Z3854,Z566,Z566⟩,(R u57 Z1234 57),(R (R Z1876 u5 5) u53 53),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1383,(R u57 Z2074 57),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3988,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1413 96),Z2170⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z4068,Z951,Z951⟩,Z1550,Z2393⟩,⟨⟨Z477,Z3606,Z477,Z477⟩,Z1105,Z1701,Z2606⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,(R Z1290 u154 154),(R u70 Z1935 70),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z4010,Z854,Z854⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3385,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z984,Z4089,Z984,Z984⟩,Z1572,(R Z2430 u112 112)⟩,⟨⟨Z510,Z3666,Z510,Z510⟩,(R u71 Z1152 71),Z1748,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2811⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z163,Z163⟩,⟨Z886,Z4029,Z886,Z886⟩,Z1487,Z2317⟩,⟨⟨(R u65 Z402 65),Z3469,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4121,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1626 96),(R u121 Z2516 121)⟩,⟨⟨Z539,Z3773,Z539,Z539⟩,Z1202,(R Z1795 u100 100),(R Z2696 u100 100)⟩,⟨⟨(R u7 Z695 7),Z3950,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1362,Z2023,Z2839⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u96 Z3294 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z921,Z4048,Z921,Z921⟩,Z1514,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨Z446,Z3521,Z446,Z446⟩,⟨(R u6 Z1069 6),Z4149,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,(R u121 Z1251 121),(R u117 Z1881 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,Z1390,(R u57 Z2081 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z826 65),Z3994,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1417,Z2188⟩,⟨⟨(R u71 Z308 71),Z3351,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z963,Z4074,Z963,Z963⟩,(R Z1558 u32 32),Z2398⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,(R u7 Z1120 7),Z1715,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z625,Z3918,Z625,Z625⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z863,Z4014,Z863,Z863⟩,Z1462,Z2253⟩,⟨⟨Z368,Z3412,Z368,Z368⟩,⟨Z990,(R Z4106 u100 100),Z990,Z990⟩,Z1578,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z519,Z3696,Z519,Z519⟩,Z1158,Z1754,(R Z2646 u123 123)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3938,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1333,(R u71 Z1997 71),Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z896,Z4033,Z896,Z896⟩,Z1499,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z417 u105 105),Z3473,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u117 Z1037 117),Z4126,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1631 96),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3816,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1216,Z1812,(R u117 Z2727 117)⟩,⟨⟨(R u7 Z704 7),(R Z3956 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1371 u123 123),Z2040,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3301,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z928,Z4053,Z928,Z928⟩,(R u96 Z1519 96),(R u46 Z2348 46)⟩,⟨⟨Z453,Z3547,Z453,Z453⟩,⟨(R u6 Z1076 6),Z4154,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2571⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,(R u121 Z1258 121),Z1889,Z2764⟩,⟨⟨(R Z760 u32 32),Z3976,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1400 u32 32),(R u46 Z2122 46),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2896,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3981,Z792,Z792⟩,(R u96 Z1406 96),Z2158⟩,⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z937,Z4060,Z937,Z937⟩,Z1526,(R u48 Z2385 48)⟩,⟨⟨Z463,Z3582,Z463,Z463⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2586⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1271,Z1905,Z2770⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z835 65),Z4001,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1425,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4080,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1564 96),Z2420⟩,⟨⟨Z496,Z3642,Z496,Z496⟩,(R u7 Z1130 7),Z1736,Z2623⟩,⟨⟨(R Z632 u69 69),Z3925,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1303,(R u7 Z1967 7),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,(R Z4020 u100 100),Z873,Z873⟩,(R Z1476 u125 125),(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u1 Z382 1),Z3424,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z999,(R Z4112 u100 100),Z999,Z999⟩,(R u96 Z1616 96),Z2488⟩,⟨⟨Z526,Z3742,Z526,Z526⟩,(R Z1187 u32 32),Z1769,Z2680⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2004 71),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3259 u123 123) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z903,Z4039,Z903,Z903⟩,(R Z1505 u32 32),(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u117 Z1048 117),Z4133,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u96 Z1636 96),Z2541⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,(R u57 Z1229 57),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1377,(R u57 Z2067 57),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3985,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1410,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z947,(R Z4065 u100 100),Z947,Z947⟩,Z1546,(R u48 Z2389 48)⟩,⟨⟨Z471,Z3599,Z471,Z471⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,(R Z2592 u122 122)⟩,⟨⟨Z610,Z3909,Z610,Z610⟩,Z1281,(R u46 (R u6 Z1923 6) 46),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3097,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z847,Z4007,Z847,Z847⟩,(R (R Z1450 u61 61) u157 157),Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3380,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z4086,Z981,Z981⟩,(R u96 Z1569 96),Z2425⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,(R u71 Z1146 71),Z1744,Z2630⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1318 u122 122),(R u7 Z1977 7),Z2797⟩⟩,⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨Z880,Z4025,Z880,Z880⟩,(R Z1480 u125 125),(R u46 Z2283 46)⟩,⟨⟨(R Z391 u137 137),Z3443,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1003,Z4117,Z1003,Z1003⟩,(R u96 Z1621 96),(R u57 Z2502 57)⟩,⟨⟨Z532,Z3756,Z532,Z532⟩,Z1196,Z1786,Z2688⟩,⟨⟨(R u7 Z688 7),Z3947,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1350,Z2017,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3263 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z913,Z4045,Z913,Z913⟩,(R u96 Z1511 96),(R u46 Z2339 46)⟩,⟨⟨Z440,Z3505,Z440,Z440⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2560⟩,⟨⟨Z568,Z3866,Z568,Z568⟩,(R u57 Z1235 57),(R (R Z1877 u5 5) u53 53),(R u117 Z2745 117)⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1384,(R u57 Z2076 57),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2909,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),(R Z3991 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1414 96),Z2181⟩,⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z952,Z4070,Z952,Z952⟩,Z1552,Z2394⟩,⟨⟨Z478,Z3608,Z478,Z478⟩,Z1110,Z1705,Z2607⟩,⟨⟨Z618,(R Z3915 u100 100),Z618,Z618⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z4011,Z856,Z856⟩,(R (R Z1454 u61 61) u157 157),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3386,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z986,(R Z4102 u100 100),Z986,Z986⟩,Z1573,(R Z2431 u112 112)⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,(R u71 Z1153 71),Z1749,Z2643⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3935,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1322,(R u71 Z1991 71),Z2812⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z164,Z164⟩,⟨Z889,Z4030,Z889,Z889⟩,Z1488,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,(R u96 Z1627 96),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z544,Z3810,Z544,Z544⟩,(R u96 Z1204 96),(R Z1797 u100 100),(R Z2697 u100 100)⟩,⟨⟨(R u7 Z697 7),Z3951,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,(R u48 Z2025 48),Z2840⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3295,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z922,Z4049,Z922,Z922⟩,Z1516,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨Z448,Z3524,Z448,Z448⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,(R u121 Z1252 121),Z1883,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,Z1391,(R u57 Z2083 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z828 65),Z3995,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1418 96),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),Z3352,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z972 u148 148),Z4075,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1559 u32 32),Z2399⟩,⟨⟨Z487,Z3632,Z487,Z487⟩,(R u7 Z1124 7),Z1718,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u46 Z3178 46),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z4015,Z866,Z866⟩,Z1465,Z2259⟩,⟨⟨(R u1 Z370 1),Z3413,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z992,(R Z4107 u100 100),Z992,Z992⟩,Z1579,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z521,Z3697,Z521,Z521⟩,Z1163,Z1758,Z2674⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1334,(R u71 Z1999 71),Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1500,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨(R u117 Z1039 117),Z4128,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1632 96),(R u121 Z2528 121)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3817,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1220 57),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z706 7),Z3957,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1372 u123 123),(R (R Z2059 u100 100) u112 112),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3303 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z929,Z4054,Z929,Z929⟩,(R u96 Z1520 96),(R u46 Z2354 46)⟩,⟨⟨Z454,Z3548,Z454,Z454⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1661 u161 161),Z2573⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u121 Z1260 121),(R u117 Z1890 117),Z2765⟩,⟨⟨(R u96 Z768 96),Z3977,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1402 96),(R u46 Z2124 46),Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2898,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z3982,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1407 96),(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z939,Z4061,Z939,Z939⟩,Z1532,(R u48 Z2386 48)⟩,⟨⟨Z466,Z3585,Z466,Z466⟩,⟨(R u70 Z1095 70),Z4164,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R Z2588 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,(R u46 (R u6 Z1914 6) 46),Z2771⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z837 65),Z4002,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1428,Z2201⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4081,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1565 96),Z2421⟩,⟨⟨Z500,Z3644,Z500,Z500⟩,(R u71 Z1139 71),(R Z1741 u100 100),Z2624⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1312,(R u7 Z1968 7),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z4021,Z875,Z875⟩,(R Z1477 u125 125),(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u1 Z383 1),Z3425,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1000,Z4113,Z1000,Z1000⟩,(R u96 Z1617 96),(R u57 Z2490 57)⟩,⟨⟨Z527,Z3746,Z527,Z527⟩,(R Z1189 u32 32),Z1772,Z2682⟩,⟨⟨(R u70 Z676 70),Z3944,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1346 u59 59) u155 155),Z2005,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z905,Z4041,Z905,Z905⟩,(R u96 Z1508 96),(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R Z1051 u69 69),Z4134,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1637 96),Z2547⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,(R u57 Z1231 57),Z1852,(R u117 Z2738 117)⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1378,(R u57 Z2070 57),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3986,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1411,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z296 7),Z3322,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z949,Z4066,Z949,Z949⟩,Z1547,(R u48 Z2390 48)⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,(R u70 Z1102 70),Z1696,(R Z2593 u122 122)⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1283,(R u6 Z1924 6),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3098,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z849,Z4008,Z849,Z849⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3382,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z4087,Z982,Z982⟩,(R u96 Z1570 96),Z2427⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,(R u71 Z1148 71),(R Z1745 u100 100),Z2639⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3932,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2805⟩⟩,⟨⟨⟨Z161,Z3231,Z161,Z161⟩,⟨Z882,Z4026,Z882,Z882⟩,Z1481,Z2289⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4119,Z1004,Z1004⟩,(R u96 Z1622 96),(R u57 Z2503 57)⟩,⟨⟨Z533,Z3767,Z533,Z533⟩,(R u96 Z1198 96),Z1789,Z2691⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1356,(R u48 Z2019 48),Z2837⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3291,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z916,Z4046,Z916,Z916⟩,Z1512,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨Z442,Z3517,Z442,Z442⟩,⟨(R u6 Z1065 6),Z4139,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z569,Z3868,Z569,Z569⟩,(R u121 Z1246 121),Z1879,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3968,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1385,(R u57 Z2078 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),(R Z3992 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1415,Z2183⟩,⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z954,Z4071,Z954,Z954⟩,Z1553,Z2395⟩,⟨⟨Z480,Z3610,Z480,Z480⟩,(R u7 Z1116 7),Z1707,Z2610⟩,⟨⟨Z619,(R Z3916 u100 100),Z619,Z619⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1941 70),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z4012,Z858,Z858⟩,Z1459,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3388,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z988,(R Z4103 u100 100),Z988,Z988⟩,Z1575,(R Z2432 u112 112)⟩,⟨⟨Z513,Z3689,Z513,Z513⟩,(R u71 Z1155 71),Z1751,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1327,(R u71 Z1993 71),Z2813⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z892,Z4031,Z892,Z892⟩,Z1490,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R u65 Z408 65),Z3471,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u117 Z1034 117),Z4123,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1628 96),(R u121 Z2522 121)⟩,⟨⟨(R Z548 u140 140),Z3811,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u96 Z1207 96),Z1803,(R Z2698 u100 100)⟩,⟨⟨(R u7 Z700 7),Z3952,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1369,(R u48 Z2028 48),Z2841⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u96 Z3297 96),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z924,(R Z4051 u100 100),Z924,Z924⟩,Z1517,(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2568⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,(R u121 Z1255 121),(R u117 Z1884 117),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1395,Z2086,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1419 96),(R (R Z2192 u44 44) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3353,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z4076,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1561 96),Z2401⟩,⟨⟨Z490,Z3633,Z490,Z490⟩,(R u7 Z1126 7),Z1724,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1297,(R Z1952 u110 110),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z4016,Z868,Z868⟩,Z1466,Z2265⟩,⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z993,(R Z4109 u100 100),Z993,Z993⟩,Z1586,(R u48 Z2444 48)⟩,⟨⟨Z522,Z3699,Z522,Z522⟩,Z1170,Z1760,Z2675⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1336,(R u71 Z2000 71),Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z899,(R Z4036 u100 100),Z899,Z899⟩,(R Z1502 u32 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨Z1041,Z4129,Z1041,Z1041⟩,(R u96 Z1633 96),(R u121 Z2529 121)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3818,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1223 57),(R (R Z1821 u44 44) u164 164),(R u117 Z2730 117)⟩,⟨⟨(R u71 Z714 71),Z3958,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1373 u123 123),(R Z2060 u100 100),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3305 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z931,Z4056,Z931,Z931⟩,(R u96 Z1522 96),Z2382⟩,⟨⟨Z457,Z3550,Z457,Z457⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),Z2579⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,(R u121 Z1261 121),(R u117 Z1892 117),Z2766⟩,⟨⟨(R u96 Z771 96),Z3978,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1403,Z2126,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2900,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3983,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1408 96),(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z942,Z4062,Z942,Z942⟩,Z1534,(R u48 Z2387 48)⟩,⟨⟨Z468,Z3586,Z468,Z468⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u105 105),(R Z2589 u122 122)⟩,⟨⟨Z607,Z3907,Z607,Z607⟩,Z1277,(R u46 (R u6 Z1920 6) 46),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z35,Z3095,Z35,Z35⟩,⟨Z840,Z4003,Z840,Z840⟩,Z1431,Z2203⟩,⟨⟨Z315,Z3376,Z315,Z315⟩,⟨Z978,Z4083,Z978,Z978⟩,(R u96 Z1566 96),Z2422⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,(R u71 Z1142 71),(R Z1742 u100 100),Z2626⟩,⟨⟨(R u6 Z635 6),Z3927,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1316,(R u7 Z1974 7),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z4022,Z876,Z876⟩,(R Z1478 u125 125),Z2276⟩,⟨⟨(R u1 Z385 1),Z3427,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1001,Z4114,Z1001,Z1001⟩,(R u96 Z1618 96),(R u57 Z2496 57)⟩,⟨⟨Z528,Z3749,Z528,Z528⟩,(R u96 Z1191 96),Z1783,Z2684⟩,⟨⟨(R Z682 u110 110),Z3945,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1347 u59 59) u155 155),Z2011,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3261 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z907,Z4042,Z907,Z907⟩,(R u96 Z1509 96),(R u46 Z2335 46)⟩,⟨⟨Z434,Z3501,Z434,Z434⟩,⟨Z1057,Z4136,Z1057,Z1057⟩,(R u96 Z1638 96),Z2548⟩,⟨⟨Z564,Z3825,Z564,Z564⟩,(R u57 Z1232 57),(R (R Z1875 u5 5) u53 53),(R u117 Z2739 117)⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1379,(R u57 Z2072 57),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1412 96),(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z950,Z4067,Z950,Z950⟩,Z1549,(R u48 Z2392 48)⟩,⟨⟨Z474,Z3603,Z474,Z474⟩,(R u70 Z1103 70),Z1699,Z2594⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1286,(R u46 (R u6 Z1925 6) 46),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z850,Z4009,Z850,Z850⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3384,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z983,Z4088,Z983,Z983⟩,Z1571,(R Z2429 u112 112)⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,(R u71 Z1150 71),Z1746,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1320 u122 122),(R Z1979 u167 167),Z2806⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z162,Z162⟩,⟨Z884,Z4028,Z884,Z884⟩,Z1486,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4120,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1623 96),(R Z2511 u53 53)⟩,⟨⟨Z538,Z3769,Z538,Z538⟩,(R u96 Z1200 96),(R Z1794 u100 100),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3949,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1360,(R u48 Z2022 48),Z2838⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3292,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z919,Z4047,Z919,Z919⟩,Z1513,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨Z443,Z3519,Z443,Z443⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z574,Z3895,Z574,Z574⟩,(R u121 Z1249 121),Z1880,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u57 Z2080 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3993,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1416,Z2185⟩,⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z957,Z4073,Z957,Z957⟩,(R Z1555 u32 32),Z2396⟩,⟨⟨Z481,Z3611,Z481,Z481⟩,(R u7 Z1118 7),Z1710,Z2613⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1944 70),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z4013,Z860,Z860⟩,Z1460,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3390,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z989,(R Z4104 u100 100),Z989,Z989⟩,Z1576,(R Z2433 u112 112)⟩,⟨⟨Z516,Z3690,Z516,Z516⟩,(R u71 Z1156 71),Z1752,(R Z2645 u123 123)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3937,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1328,(R u71 Z1994 71),Z2814⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z894,Z4032,Z894,Z894⟩,Z1491,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3472,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z4125,Z1035,Z1035⟩,(R u96 Z1629 96),(R u121 Z2523 121)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3813,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1212,Z1806,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z703 7),(R Z3955 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1370 u123 123),Z2034,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3299 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z926,Z4052,Z926,Z926⟩,(R u96 Z1518 96),(R u46 Z2346 46)⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,⟨(R u6 Z1074 6),Z4152,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1655 1),Z2570⟩,⟨⟨Z578,Z3899,Z578,Z578⟩,(R u121 Z1257 121),(R u117 Z1886 117),Z2753⟩,⟨⟨(R u48 Z752 48),Z3975,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1396 u32 32),Z2117,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1420 96),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3357,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z974 u52 52) u148 148),(R Z4078 u100 100),(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u96 Z1562 96),Z2408⟩,⟨⟨Z493,Z3635,Z493,Z493⟩,(R u7 Z1127 7),Z1725,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z630 u69 69),Z3921,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1298,Z1958,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3199,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z870,Z4017,Z870,Z870⟩,Z1468,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u1 Z377 1),Z3417,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z995,(R Z4110 u100 100),Z995,Z995⟩,(R u96 Z1614 96),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z524,Z3701,Z524,Z524⟩,Z1176,Z1763,Z2677⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1339,(R u71 Z2002 71),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3257,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z900,Z4037,Z900,Z900⟩,(R Z1503 u32 32),(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R u117 Z1043 117),Z4130,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u96 Z1634 96),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z554,Z3820,Z554,Z554⟩,(R u57 Z1225 57),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u117 Z2732 117)⟩,⟨⟨(R u71 Z717 71),Z3959,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1374 u123 123),(R (R Z2062 u100 100) u112 112),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3308 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z933,Z4057,Z933,Z933⟩,(R u96 Z1523 96),(R u48 Z2383 48)⟩,⟨⟨Z459,Z3551,Z459,Z459⟩,⟨(R u70 Z1089 70),Z4157,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2580⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,Z1263,(R u117 Z1895 117),Z2767⟩,⟨⟨(R u96 Z777 96),Z3979,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1404,(R u46 Z2135 46),Z2893⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470805 ok2470805)

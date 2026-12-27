import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2314427 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 14227767313) (lf 55528088969251) (lf 55528088969251)) (lf 6644342851) (lf 122610177982622)) (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 131955623329876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874766020804) (lf 66528037642341)) (node (node (lf 30238650327059) (lf 3539301) (lf 30238650327059) (lf 30238650327059)) (lf 3288703017) (lf 7583965263) (lf 69826572574823)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 14564384981) (lf 136904768684216))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 1032209) (lf 30239321546787) (lf 30239321546787)) (lf 55531042021443) (lf 59930430972003)) (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 14630764634) (lf 12550758563) (lf 12550758563)) (lf 14698520779) (lf 16175145189)) (node (node (lf 118209782210711) (lf 3342703) (lf 118209782210711) (lf 118209782210711)) (lf 837769598262853778) (lf 6107586579) (lf 1080995317645164718)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 104576584825607806998102042) (lf 141304224653533))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 116559507521576) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883331) (lf 129757943210148)) (node (node (lf 12013707411) (lf 3195219) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 14832738507) (lf 130857723052202)) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 1531270608053633044) (lf 132507192107185)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 4228341815) (lf 121510733455565) (lf 14093884496544365527102))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 136351656640566) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15637995717) (lf 131407277777063)) (node (node (lf 5704491029) (lf 3490139) (lf 5704491029) (lf 5704491029)) (lf 7449600047) (lf 6375989319) (lf 16175177933)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858475160) (lf 52232641470487) (lf 203417839222866)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 6376087583) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 6778331173) (lf 14630469649) (lf 6778331173) (lf 6778331173)) (lf 6644392003) (lf 23623090256)) (node (node (lf 1433745) (lf 3522875) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 119861129461846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1044953874766020744) (lf 13282196226605860028456)) (node (node (lf 84022336846697872777953286) (lf 3457383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 91882494582086001678942224) (lf 16174948559) (lf 69826572574767)) (node (node (lf 4093911069) (lf 12214255621) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 14564384921) (lf 8389615707))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 14295802051) (lf 55531981545509)) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (lf 14698504387) (lf 15638241449)) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 20669825044) (lf 14295916739) (lf 62129856946225)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 121510733439179) (lf 140754468831452))) (node (node (node (lf 9739988966106397196292) (lf 3375401) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 126455112319016) (lf 127005875298467) (lf 127005875298467)) (lf 13893165251) (lf 1892455)) (node (node (lf 14161207443) (lf 3473749) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 15906513101) (lf 68727060930661)) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 119311307530389) (lf 141303419363505)) (node (node (lf 14966841503) (lf 12482723847) (lf 14966841503) (lf 14966841503)) (lf 4228309039) (lf 139103053766813) (lf 17249042680))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331913224) (lf 117660227125306) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15638143175) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 14027448519) (lf 15906676909)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 11585104751533025091626) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 6644097059) (lf 16912449543) (lf 6644097059) (lf 6644097059)) (lf 105015575691422) (lf 8523604047) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 14161584323) (lf 23622975520)) (node (node (lf 1695879) (lf 3408193) (lf 1695879) (lf 1695879)) (node (lf 1342104577880981547) (lf 136353804124246) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 50033081294923) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 797232803100295312) (lf 5839167571) (lf 13503584176538181550126)) (node (node (lf 14832345243) (lf 14227767301) (lf 14832345243) (lf 14832345243)) (lf 499771) (lf 136903762026649) (lf 8255135803))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182403) (lf 13134568226422340206660)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 5167996997) (lf 16712016041)) (node (node (lf 1261025489527685140) (lf 3359091) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 14430134419) (lf 13577312605488510992464)) (node (node (lf 4228112407) (lf 1032197) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 122610245066907) (lf 1153060608667254972))) (node (node (node (lf 237585) (lf 3506473) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 11275321384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15503843527) (lf 61029808365607)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 3195259) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 119311307415701) (lf 9445818464107210014896)) (node (node (lf 270367) (lf 14362001415) (lf 270367) (lf 270367)) (lf 8523341855) (lf 995415378645057692) (lf 3187075))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 131953878499386) (lf 97318121824393) (lf 97318121824393)) (lf 15638077637) (lf 130857387475110)) (node (node (lf 954848892909928580) (lf 3514795) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040452267) (lf 14966972619) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 122610110881943) (lf 25233924200)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 4094042145) (lf 69825364451407) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 16643981329) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 945866985711370435) (lf 6913024067)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 126458467762266) (lf 12550774955) (lf 12550774955)) (lf 113813212455107) (lf 16712016103)) (node (node (lf 118209782161559) (lf 3162479) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 6107619411) (lf 132507192058063)) (node (node (lf 12684861589) (lf 14630469637) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 12765696389844703002698) (lf 1711436586065690684))) (node (node (node (lf 188423) (lf 3391779) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 5570256915) (lf 3391821) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 16107159664) (lf 11879686315) (lf 11879686315)) (lf 7315497029) (lf 15906463915)) (node (node (lf 101715094462613) (lf 3506547) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973036613654) (lf 1744981) (lf 13577312604388730732592)) (node (node (lf 10805829783) (lf 1105937) (lf 10805829783) (lf 10805829783)) (lf 138551150198940) (lf 999920078253867162) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3244331) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (lf 127008023044291) (lf 13208337187768711561254)) (node (node (lf 5704425491) (lf 3539287) (lf 5704425491) (lf 5704425491)) (lf 4228243499) (lf 6376005711) (lf 13429788193594314162220)) (node (node (lf 50029859659795) (lf 3391869) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 972894631594852500) (lf 9445818463007429755056)) (node (node (lf 88521290514576) (lf 15301640199) (lf 88521290514576) (lf 88521290514576)) (lf 69823216672815) (lf 1826911) (lf 3260675))) (node (node (node (lf 647185) (lf 3408183) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 117661971955796) (lf 128105521160357) (lf 128105521160357)) (lf 15637979273) (lf 57731273498665)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 16040845519) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 999917878962176150) (lf 136904835801273)) (node (node (lf 12013887651) (lf 12214255633) (lf 12013887651) (lf 12013887651)) (lf 175925887369248) (lf 105785658223678075989245982) (lf 3178765))))) (node (node (node (node (node (lf 286727) (lf 3326221) (lf 286727) (lf 286727)) (node (lf 6778298403) (lf 14228267092) (lf 6778298403) (lf 6778298403)) (lf 5033746499) (lf 122610177917086)) (node (node (lf 647215) (lf 3359035) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 972891882010476680) (lf 62129454227497)) (node (node (lf 47830836371475) (lf 3359079) (lf 47830836371475) (lf 47830836371475)) (lf 62125695672361) (lf 7583965261) (lf 62129856897103)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 136903762043093) (lf 1153058409375531192))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 1187966) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 57731139264549)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 126459138850916) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4093943829) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 499757) (lf 122610379350227) (lf 141304224653501))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (lf 56630687948871) (lf 127558718357668)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 15906480331) (lf 15839346858)) (node (node (lf 119307280490633) (lf 3424633) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091735) (lf 1531270608053633044) (lf 141303419363561)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 139103053766869) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929636) (lf 138550679928886) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13356277897) (lf 128108608413863)) (node (node (lf 83418980732527781374738436) (lf 3277151) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91277957943850287122169894) (lf 7449731143) (lf 16175177901)) (node (node (lf 10404369013426501156891) (lf 3539325) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136351858360472) (lf 52232641372183) (lf 1728691)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 105015844192430) (lf 6376054863) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 6778363941) (lf 14630920282) (lf 6778363941) (lf 6778363941)) (lf 97322144410151951708749891) (lf 23623090208)) (node (node (lf 1695889) (lf 3277119) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 125358687682646) (lf 1400875) (lf 1400875)) (lf 1044953874766004360) (lf 132506789404901)) (node (node (lf 84023517438318590189256710) (lf 3506535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 16174948557) (lf 69826438291535)) (node (node (lf 4093878293) (lf 12214902838) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 136903762043033) (lf 8389615675))) (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 116558433779736) (lf 30239724199971) (lf 30239724199971)) (lf 15369543875) (lf 59930430971941)) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 15301853284) (lf 4094009387) (lf 4094009387)) (lf 981897982156300482) (lf 16712081641)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (lf 169328817504276) (lf 14295916691) (lf 62129856716849)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 121510733439131) (lf 140754468831420))) (node (node (node (lf 9740061023700435124228) (lf 3408169) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 14430036163) (lf 57731273482279)) (node (node (lf 12013756563) (lf 3490133) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486564) (lf 14832738501) (lf 62129722662989)) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 117112149942421) (lf 141303419347177)) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 139103053717709) (lf 17249042672))) (node (node (node (lf 1679493) (lf 3375413) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 119859250413626) (lf 101716168335525) (lf 101716168335525)) (lf 14564253833) (lf 1071984270166769830)) (node (node (lf 117108525703317) (lf 3440993) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 14966989007) (lf 16980484301)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 11585104751533025091610) (lf 1540282755446259734) (lf 25233924200)) (node (node (lf 6644129827) (lf 16912539772) (lf 6644129827) (lf 6644129827)) (lf 4228358193) (lf 8523603999) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 6913040483)) (node (node (lf 1433759) (lf 3440961) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 138552827412566) (lf 11745468587) (lf 11745468587)) (lf 50032947060803) (lf 136905372803303)) (node (node (lf 118207768879251) (lf 3195245) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328720) (lf 6107603027) (lf 16175194343)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 16711884953) (lf 13946306041455445753914))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 126454038577176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295867589) (lf 13134568226422340206628)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 15436071014) (lf 4094009381) (lf 4094009381)) (lf 7315497035) (lf 9150666052579048063144)) (node (node (lf 1261021641035644936) (lf 3391859) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 170428463505446) (lf 14698569923) (lf 13577312605488510992432)) (node (node (lf 6375596055) (lf 1089662) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 122610245001371) (lf 69827243663455))) (node (node (node (lf 368657) (lf 3522857) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 102266795671606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503909063) (lf 61029808136231)) (node (node (lf 1677893651) (lf 3424599) (lf 1677893651) (lf 1677893651)) (lf 4228259887) (lf 1695823) (lf 68726792429645)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 2214830105) (lf 14362402902) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 1135028616763703452) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3506485) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 136351925076026) (lf 101716168335497) (lf 101716168335497)) (lf 14027366537) (lf 1908841)) (node (node (lf 954848893111279748) (lf 3539297) (lf 954848893111279748) (lf 954848893111279748)) (lf 12819226791) (lf 16040714443) (lf 132507057823917)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 118211661586583) (lf 141303956185305)) (node (node (lf 12013838499) (lf 10201735192) (lf 12013838499) (lf 12013838499)) (lf 175926021685296) (lf 69825364451359) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 16644186232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1613893) (lf 6913024035)) (node (node (lf 1187857) (lf 3424579) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 131956025983066) (lf 102816082649251) (lf 102816082649251)) (lf 13893214411) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 3211631) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 5839151171) (lf 132507192058031)) (node (node (lf 14832345237) (lf 14630821978) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 12765696389844703002650) (lf 208915598884924))) (node (node (node (lf 319495) (lf 3522851) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 10201579544) (lf 100616656707747) (lf 100616656707747)) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 10109185061857406386195) (lf 3178833) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 12249124497688531386436) (lf 16040681643)) (node (node (lf 119307817394327) (lf 3539315) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973036613654) (lf 46734814781461) (lf 132507192107241)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 1135011022429847708) (lf 999920078253801626) (lf 1720444884832075870))) (node (node (node (lf 630813) (lf 3260715) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 125356540198966) (lf 57727649128487) (lf 57727649128487)) (lf 127008023109831) (lf 13208364209916567142438)) (node (node (lf 1946361877) (lf 3359067) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 7449747535) (lf 13429788191944442740780)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 990909030104334484) (lf 1007715)) (node (node (lf 88521290481808) (lf 15301927012) (lf 88521290481808) (lf 88521290481808)) (lf 69823216672799) (lf 6376087639) (lf 3285391))) (node (node (node (lf 385031) (lf 3424567) (lf 385031) (lf 385031)) (node (lf 101716705222793) (lf 119860995244116) (lf 101716705222793) (lf 101716705222793)) (lf 15638143185) (lf 66528037642343)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 972895731106496662) (lf 140754200363224)) (node (node (lf 801734203301724323) (lf 12215001142) (lf 801734203301724323) (lf 801734203301724323)) (lf 1597507) (lf 122610245099727) (lf 3195149))))) (node (node (node (node (node (lf 548871) (lf 3162383) (lf 548871) (lf 548871)) (node (lf 3020234789) (lf 14362001425) (lf 3020234789) (lf 3020234789)) (lf 5570617411) (lf 122609909481630)) (node (node (lf 9961593105864873607174) (lf 3391803) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044949476048404616) (lf 66527500738601)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 7583703085) (lf 12396716465226540220432) (lf 62129856897071)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 855787295844221098) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 92369177608216) (lf 30239724216359) (lf 30239724216359)) (lf 11953868503918561476612) (lf 59930162520133)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (lf 13893198019) (lf 16712016101)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 20670021668) (lf 14430150867) (lf 62129856946281)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 499741) (lf 122610379350219) (lf 141304224522429))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 119858042454056) (lf 100617059360931) (lf 100617059360931)) (lf 12027664488512300269574) (lf 129757741613220)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 14027432133) (lf 15973564586)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 186922681532436) (lf 132507192074417)) (node (node (lf 12819095703) (lf 12214255623) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 121510733455517) (lf 14093884496544365527102))) (node (node (node (lf 1679505) (lf 3244337) (lf 1679505) (lf 1679505)) (node (lf 10920940888539839889416) (lf 12214845494) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14564335815) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 7449862223) (lf 16980484325)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 1540282755446358086) (lf 1720498)) (node (node (lf 6644080675) (lf 16643981319) (lf 6644080675) (lf 6644080675)) (lf 105015844192414) (lf 8523604055) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 193520355377184)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 126458199326806) (lf 25841543503907) (lf 25841543503907)) (lf 1663051) (lf 136904835916005)) (node (node (lf 84023517546408279781031942) (lf 3539303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030849705) (lf 1080978823360118928) (lf 69826438291503)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 16711885013) (lf 8523833435))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 117657945423896) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 57731139018789)) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 1679437) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3506545) (lf 18143619768341) (lf 18143619768341)) (lf 169328817504276) (lf 14698602707) (lf 62129722499121)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 121510733373595) (lf 140754468700348))) (node (node (node (lf 11342651529) (lf 3424553) (lf 11342651529) (lf 11342651529)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15503777987) (lf 57731273252903)) (node (node (lf 14161240211) (lf 3539285) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 15906480325) (lf 62129722662957)) (node (node (lf 7969822190145161576596) (lf 3162491) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 121510599237829) (lf 141303419347153)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 8523341879) (lf 139103053717661) (lf 17249009904))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 15637995657) (lf 127558852591782)) (node (node (lf 702645114753925252) (lf 3473761) (lf 702645114753925252) (lf 702645114753925252)) (lf 11745452199) (lf 16040730831) (lf 16980484269)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 11585104750433446215706) (lf 12617996332616565440534) (lf 3080313)) (node (node (lf 10699552938607316860963) (lf 1032199) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 4228358177) (lf 52232909938767) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 14161600707) (lf 6778806339)) (node (node (lf 1695903) (lf 3473729) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14362329174) (lf 102815948431523) (lf 102815948431523)) (lf 1486230763086635074) (lf 16175145191)) (node (node (lf 100615985504407) (lf 3309933) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026295952) (lf 5704933443) (lf 16175194319)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 1117012018962530456) (lf 2072701))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15369609413) (lf 13134550210374361710628)) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 5436448837) (lf 16040960203)) (node (node (lf 1261025489527685128) (lf 3424627) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463505430) (lf 14698569875) (lf 13577312605488510795824)) (node (node (lf 6375858207) (lf 139271) (lf 6375858207) (lf 6375858207)) (lf 103916332482716) (lf 120410684874907) (lf 69827243663423))) (node (node (node (lf 630801) (lf 3162411) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 118211393151171) (lf 13208364209916567371846)) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 5436465227) (lf 68726792429613)) (node (node (lf 1269787) (lf 3309947) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 990910679573217476) (lf 9445818464107209818288)) (node (node (lf 270365) (lf 14630469639) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 1135028616763637916) (lf 3219847))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 138550948364346) (lf 128105521160359) (lf 128105521160359)) (lf 15638143173) (lf 62129454243941)) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 14966972615) (lf 139104396091597)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 122609976533143) (lf 141303956185273)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 175926021685280) (lf 69825364418639) (lf 3293449)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 1026915284316102788) (lf 16912449553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 46734412128323) (lf 13060754226330580041762)) (node (node (lf 139273) (lf 3490115) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 136354072559706) (lf 11745452195) (lf 11745452195)) (lf 120410282221763) (lf 15638257833)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 5839151123) (lf 16040911055)) (node (node (lf 14832607389) (lf 15301640197) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 12765696389844702937114) (lf 1711436586065690684))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 16644030584) (lf 12684992683) (lf 12684992683)) (lf 14027432139) (lf 15973843146)) (node (node (lf 101715094462601) (lf 3252619) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957927) (lf 186922681647172) (lf 141303419363565)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 138551150084252) (lf 990912328639266970) (lf 1720444884832075838))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 126456051843126) (lf 26940786647049) (lf 26940786647049)) (lf 8486466157489704943750) (lf 13208364209366475784230)) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 5302214727) (lf 16175177957)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 101717040758936) (lf 990910679573102740) (lf 1007699)) (node (node (lf 88521156264080) (lf 15435874311) (lf 88521156264080) (lf 88521156264080)) (lf 96114251522628260181950494) (lf 6376087631) (lf 3293443))) (node (node (node (lf 647175) (lf 3473719) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 14564335753) (lf 62129454243881)) (node (node (lf 47830836387863) (lf 3457381) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 981886983818403986) (lf 1089553) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911276715) (lf 999917878962077846) (lf 140754200363192)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 122610245099679) (lf 3244301))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 14362484822) (lf 55528357437477) (lf 55528357437477)) (lf 6644359235) (lf 6376005665)) (node (node (lf 1302673) (lf 3440955) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 14228111444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1044953874094915720) (lf 66528037642281)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 7583703081) (lf 14027448525) (lf 69826572574799)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 16711885015) (lf 8523849851))) (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 11953940561512599404548) (lf 59930162520101)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 136354743648356) (lf 3288703019) (lf 3288703019)) (lf 14698537163) (lf 136904835899561)) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 20670021652) (lf 14698586323) (lf 62129856946257)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 1024061) (lf 122610379350171) (lf 139104127525053))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 125355600674856) (lf 127005338427555) (lf 127005338427555)) (lf 12027736546106338197510) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 3424597) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 14832771277) (lf 1941613)) (node (node (lf 119309428072601) (lf 3473785) (lf 119309428072601) (lf 119309428072601)) (lf 105015642841239) (lf 119311307530437) (lf 141303419363537)) (node (node (lf 14966579351) (lf 12214919222) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 139103053766861) (lf 141304224751857))) (node (node (node (lf 1286277) (lf 3260721) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929608) (lf 116560715481146) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14027382921) (lf 130857454854342)) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 14027448523) (lf 15906676941)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455803985946) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (lf 105015844126878) (lf 6376054815) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 13624713411) (lf 193520355377184)) (node (node (lf 1433735) (lf 3375425) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 131955757547606) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 43435877294147) (lf 15638257893)) (node (node (lf 87421443301523) (lf 3309929) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 1728595) (lf 13503521126143398363182)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 14564368537) (lf 8523833403))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 59930162274341)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 5436448843) (lf 16175145129)) (node (node (lf 13745439023113) (lf 3539313) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 14430134467) (lf 62129454063665)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 122610245066955) (lf 139104060407996))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430101703) (lf 61029808365639)) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 15906611405) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 121510599237781) (lf 9445818464107210014928)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 1135028616763703500) (lf 3162371))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 126456320278586) (lf 101716705222823) (lf 101716705222823)) (lf 14564335813) (lf 1071984270166769830)) (node (node (lf 954846693886673028) (lf 3490145) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226795) (lf 13893198023) (lf 139104396091621)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957843482) (lf 119311441748167) (lf 25233924200)) (node (node (lf 11208532131) (lf 1106046) (lf 11208532131) (lf 11208532131)) (lf 4228259873) (lf 69825364451415) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 16107315312) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161633475) (lf 6778806307)) (node (node (lf 1695919) (lf 3522881) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 125358956118106) (lf 11611234467) (lf 11611234467)) (lf 1486237360290627659) (lf 132506789404841)) (node (node (lf 118208171548823) (lf 3342701) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 5704933395) (lf 16175194287)) (node (node (lf 14832378013) (lf 14362386518) (lf 14832378013) (lf 14832378013)) (lf 8389107771) (lf 1794139) (lf 208915598884972))) (node (node (node (lf 73735) (lf 3359011) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 136349643374616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15369674949) (lf 13134568226422339960868)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 7315529805) (lf 16040960171)) (node (node (lf 1261025489527668744) (lf 3473779) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170427993604118) (lf 8043744303020015894674) (lf 13577312605488242360368)) (node (node (lf 10805829787) (lf 1187847) (lf 10805829787) (lf 10805829787)) (lf 138551150198956) (lf 999920078253867210) (lf 69827243532351))) (node (node (node (lf 368645) (lf 3195179) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 127007486173379) (lf 13208364209916567371814)) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 990910679573217428) (lf 9445818464106941382832)) (node (node (lf 270361) (lf 14630838362) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 1135028616360984732) (lf 3227907))) (node (node (node (lf 385041) (lf 3359031) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 12483280954) (lf 101716168319113) (lf 101716168319113)) (lf 14564237449) (lf 66527500755045)) (node (node (lf 30238247673875) (lf 3375461) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 16040714439) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 999917878962176198) (lf 141303956054201)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 175926021586976) (lf 69825364418591) (lf 3326217)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 16912621692) (lf 1368103) (lf 1368103)) (lf 55530505150531) (lf 1876069)) (node (node (lf 270353) (lf 3178821) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 138553095848026) (lf 12550791339) (lf 12550791339)) (lf 13758980291) (lf 136905372803301)) (node (node (lf 118209782145171) (lf 3309935) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 6107586627) (lf 16040911023)) (node (node (lf 8117414157133615939732) (lf 15301910628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 12765696388194831515674) (lf 208915598770236))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (lf 47834057990211) (lf 129757943210180)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 16912466044) (lf 15906218155) (lf 15906218155)) (lf 13758980293) (lf 15973843114)) (node (node (lf 119309428007063) (lf 3375481) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957911) (lf 186922681647124) (lf 132507192107217)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 999919527894007962) (lf 1720444884831944766))) (node (node (node (lf 9887797121271134814212) (lf 3522863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 131953610063926) (lf 57727649128485) (lf 57727649128485)) (lf 14564253893) (lf 131407277777095)) (node (node (lf 5704458261) (lf 3440987) (lf 5704458261) (lf 5704458261)) (lf 7449468967) (lf 7449731147) (lf 16980517101)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858475176) (lf 1761367) (lf 811091)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 8523604059) (lf 3326211))) (node (node (node (lf 385055) (lf 3506487) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 126458065109076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15638143113) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 3506533) (lf 47832447000599) (lf 47832447000599)) (lf 7583703087) (lf 5436465229) (lf 1957999)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 999917328870719638) (lf 140754200232120)) (node (node (lf 2751766563) (lf 12483436602) (lf 2751766563) (lf 2751766563)) (lf 5033730115) (lf 122610177982670) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2314427 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c3c089b117de0c5c194898d10d60f1c651c7ed12ca31325f7c0f517de0d3a650c029004e0ca443587ed12ca326c4d84c9f92b6212a64ecc03130200a4013835906b61dd44c48985065221ac3f6896513620f345e987bd043e08a437f86691341326e2f28c94993326a46018981132a162c64c87810ce600a401386a50d3226744d08c6111fa1f9c43883289933300c4c0858b01ea00a4013835913120ca443588730fda1fa44b288cb0056009c64c8b530af2264428785429933176464a89b0992f0e9c3cd4c95879a1efa649cb6f0ac932464a288d2991f1794646cb130ac9322e4b388ce9913164c3bf4c878b261e02600cc0104c931b601480250cfa0c1c1344bef843e19cc352869918da2fba642c6730d261a7c640cc81134131b64d08c6d1339320e35687ca990331844ce4c7f8dbe1ea263ec5270ec92eee0148027177531ee36e8640985f1364617480f8056009c2a247e1810a1f844074c798f8631de1fb872b0c1d31d60bb85be98e723144ad88e898e31f8c462854498df075c09b4c6d98923182635c177071931a6378807290a71fac4294c678e161eea426c945109931960e482f307cd318e2f487c298c300ac0148b8898bf10dc31f4c298dea30a256acad510dd317618b838698b72b544634c598e02315e309865498ab184c32c4c5397da2642628c6130e0219d432b4c4f848619a2626c5e50f7d312e0158029004a1dfc3bd83570ce61aac34c86a5130a26944d0899d060e184c1348635189330ac4254c47889e2d92622c4530ccd310e5cb88e6988330b44134c3f85e6026261ec7e511d530ee2ef860a98731a4c3bd4c37887a195261acc2d112130ce41587e912921db2618c5e90c1e30be26d87ba97df00a401286730d622fba616c95b10d9305660a87ba9857256c47c4c298dee01ca613c33315de2122612c8f110552e6e56287011735308e355877a984310dc3214c1f88a615f260ec4330aa9306e43b8c1992ce223a60bc7e5128530565cc8ac498272184417c94f105d30464a189451125300e0eb8027004a300c09b4c0f83920fa2606c7bf09ca1ef2605c3cd066530261d383f4980f02140b08807180b254c4184c03904e1f8c4368b7c980319cc0148025045209a44d083070d2626925ffc6c90cea2d525f9cbf310d52ff62f28bf897f712a42de4bf98eda2e643df4bf78aca138c3dd4bf58e0e1eea5f9c7ed12ca1efa5f8c357062e0d325f7c26513092fb6015802717cd2fae4a38be9966a195a5f3c5110a81213e3f3884e97cb17ec25385be97c71bec0394be18ede2f7e3cd8bdd92822f6e4ad895897b3160c3c04b678056009c5b34bd78a4a15ea5eac5870ef52f4e014802706520ccc5e8caef10d52f3e2ef87be979b17642bc4bcb8bfa15fa5e4cbc310ed2f1e37f8668978b2ee41924bc38fda2f0649f876c977f12a42df48758fd621d25decbb711892eee1948bb990da2ede3f18bb592821db25d9cb990ed92ec63b78941175f256c4368328975b1fa44654bab8fc623e431a4ba9887a15ea5d3c8fd125623225d2c3291747232c5d0c8f110e52e7e4ad88c4973b2c944384b9b8f7a2e6649f8b9792ce25925cac65517272d5c49f4b918c6a2e3e59d876e971b250c4a2892697171f6c0b04b898c2618d25c3c7d110aa0a3a5c2c31b06320082422c93d10892e0e1c8836897031c4c33448838fda220a5bfc7ed127e1dba5bec029004e0ca25bdc45316c92de621b848a96ef1a343bd4b758dca1eaa5b9c58d0ef52dc6221856509ca19525b7c8d3128a25aa5b6c4530cd92dae4048b69927a22aa2f6c5190bda110c2b24b678a2615025b2c5250b0215ea59cc76f10b72ce443647db906a1f6c42d828e96c7114c5b0c6990cd92d7e41a8b5d923a216a5adc39d06492d6632c886b16af259c4814b558c2618ca59fc4c1167d2d4e29285830af12d464b2896b0fda1f94435888f10f60c9c1fa812d06692d3e3218641099a1bcc0394b4789ee2d1a5a6c2a10d892d2e11e869b0cd92d2638986c4968f0bdc04c4b45898616f25a1c6750eb60c1c11482090cae098c481896710912d061a9834b06b2049259fc4c30f512cf63b183790b712cee47c8b3992b6250259bc107020a2b7259ac92b12112cce0fe86449663031c3b24b2f81a20ca2596c19d070d2cae1c381c90b712ca60bb85b8964f10843184b258fce23f2591c0ff06692c861148332963f03fc06f85670a7e2c4e58988ce963b133c35e4b1b8fc621b41934b198fa6003258bc7e3118a14fa58ac0d90a7d2c4e3f688c296231fb4587c8cf0ac92bce006820b15e52c3629a853300412c2e2e3807296130ecc5744b07863a0c7c0104b058d7e1b1416484c300e52c0e17981fa9603087c0fe81fa95ff201c57ec05f0faa1fea57dc7d101b22be63e7800c95ef12a43614af5801a2bce02f87cf129e1fe2578c333127e2bbe4b3887695db1a043194aeb900a253c45d4ae98dda1bac0394ae787a61ef2572c6c915c70e9c3cc4ae188a615da56fc4490946106256ec22f04622b6e00680850fa6254c4034ad9900e021256bc79715ab1f944ae4ad39262259c49f4ad1881e1af2567c23d0cd92b3608c857a9597114c564c2430cd92b1e340876a958b19ec3b44ac395862a9c557867515692b0e5618aa30cf62a92561c6770d022ab2560c02f017e06340bc808700e5) (ReplayFast.packedGroup 6 0xfb43054db983ae27ca6dbc41b0ab135de1048b548fcb35e46bb85d900ca018451185d10a5a16942d387e5142e36e46db4dbb841218d26dbc0a901561b7c3aa86ff1b6e36ec3f689650f860f1c1e689ff1b6227ea6ddc673127e1da43558a1a9b7336dc36f87430d7936de36f80ab015236d437f87590f4a1f1c50d8bb30f761f0c3c783bf079a31764ff8c5d13f536d605580a90eae1e843a94d99815602a43e386930ead35fe6ce87548fcb019403085d10b4a35dc2968d791afe27ec6cc8d771af2019403085d10a5a16946bf89fb0fca286c50786810ed224fc3f689651446176404480630eca0c5c18c89ff05461e3c3628dab8dfe1eea3f2ca230e46176405580a501160224032897f0b0e369450987210e02366450786750c2636ac21d8483087a195448387e512d61eec3c78db393fe36c618b87649b570224031801f0d8a1d9418b82a29b33022403186e50d861d9418b8319054535fe5118a030bb235fc6d58a1b14461e3c4ff875d1406369450987011b31367636386309b3336945098587015602946ce84830912106c6cc8db10a7936764dd897f089636726d8cb57118536ae6d5876c9b5f114c5094dab9afe1e3c4ff875d0eb6157c4db809b127e25044a187ed0fc61f944818965118a23ac29e8609083614046d58a130e0219ec3e186570caa0b741ed83fd1b5b11145b5cb6b010936ae4dd897f08a610646cecb070ec935fe6ce8d7f143536a661e87689b3b36746d3ca131b4b02ac0528da388a61a642c384889b3b1c043dd896512d61fb43f2893f120e36745628a1b1b3236862c387809b3f353c4f94d9d8e021eec4b587e5120e25943f6893f10d602a40528ac5143636646ca821f045227dc1ad828313e607f46cdc0df0651366633986a50d62283c4fb86131b2f08a432b4d95879a32546c9c3331b2325ac43dc94510f5363e4b58d8d928a241a6c5c96f175a14f26c4c0ab01521b7c3ac4d87977a14fa6c2c78d11b625942cc87bb091a360e37f86bc9b031b7c3d54d7f978235f63f68965192935ee08c81509af3019403085d69aef022c04386048fd3164c3f44b11887a2c426a2c06312fe07cc10b47e99406281c4f9851119d6037c46188cb0fda1fa446788731a820c9c4fd83171a8935d646b88f110fd35ce468895b126535c611489f69adf280c5038d6d8b2635ae6a989f29ad31f8c4628ce89acf075c3b6860b187b30f44a14d65877e1efa6b1c38f0f3535863f488cb1a592e26339843d015602943528483141e106c1048b889abf0c1c1334d5d887a120a6adc0ff03ae35662b388cf0fda355e473860a9aab03043b24d5381be34b446287e31aa323a46a7c1d70c1535362888d4b8ace2f0e5e188ce9a9319cc3b74d47991624fa6a2c39113fd350e0438061019b03340bd4d4181fe159a653cca711ad34de69b83269a7f1b7c3aa4d3d860e1cca69dc38f064934e6288853c99b302a4052835719b134de645886a9a6b10f42424d3386ae0d3a698c38f0f5d34be2f28a229a5b144429f4d2b971e18ca569c76115a61dba694c2490ce1349e124866c9a4b0f1c5e74d23878e34860eb83f48fd71fac44b4d1f8bca1eea68ec0a9014a0d5c1444d1b8cee1da268cc6571425345e1998d1584ae0fca689c0ff1a230f0419a4d0f8d8e1eba686c2290cb1342e28a851715e9097612e81369a131a4c3e3877c9a0f21dc4b388249a0b074c06d81309a070efc1a947d392a61f4a58cc1d707f11f563ea8421163134060ea8aff95fe021267fc2b3055a0fe267ec1d107960fda67dc0db064d2f9e06f8be699f3075c3074cf787220fd267ac21f0cad33ce1c8832499e32cdc4fd4cef8d3a199a676c7f900bd2b5e56b894299d7161c2c98a0713e633a62888af981be14fa3e8c7d115f1339e3b480df12922eb429f4ce581be0c9a5f2c52d17c9338e042870f101a239448f47c1878e1f02457c94f115d0ee620784bf08750ede1dc806d076d338629385b899bf1eb43d585cd185133763098713155d336e063812299b3090c1434cd78992131431f4cd58e36091c3344cd3967e12aa65cc45b19713346265843a999f2a542c18a86999b14b42df85b70afe03142e48178999715e4232857e961717245854cc988a2199a64fcc9f10d92f5e2c28bd6998f1c4c3334cc58f1a3252661c8c50fc623a43054cc184760d3a65fc763069932f64b58cbb982e1da265cc7190ccd32de363863e996b087c3384cb384920d3a658c5db0c1532be21e8670995b0f4c6264cab973e2502654c8cb194f1dac3f48948994b0b140394c85829e1564231857a98db0f343de4bef8f5a1eac5e9c5c915d123f63f488fe8fcf26a45f7875b005600a40138bd30ce60ca443688710fc61f9c42588fd190a18d44d2899d0d1a1a9c4d08c6d13092f4e5e989a91806321c4c04bd39352300c4c08029004e0d641ad8989130a0ca443587ed12ca26c41e68bd3043e08a44d0866d0cd21bfc3e185e508a62652650c21f069d32763cb8c99972e255a629c58b0f01300633986a50d3232025f7c9a917de300c4c08c99132a3224014802706b20d6c4c48985065221b443987e30fd2212c4658c010ef616446294c99980626042c5877f180626042c58029004e0d641ad8989130a0ca443687e310961dec600c029004a19cc6004bef9352326460189810b2632844c48c9d0052)) (q (ReplayFast.packedGroup 6 0x21c4bf89bb0eca14b42bf811f062e0c6466684a9004138be29687649b5f0e9c1934d858eba325a43bc8071b5e21dc6c28a130a5a287c562894112b625647038db29b971bfc35f4d8590ee1f94403852d0af2047c2bb897f137611646e548779b5e287c72c88070fca38bc7248a130ed214b42bb8459128224fc4ad896712b221dc07a89fb12fe26ec51187870f360e3c70389ff066a2c1c1df83851b0a0a8408980209c9336bc50f8e59144627ec3c387010ed2250c4a2896b18d938be403852d0fca15e26d7c8070a5a1f942bc8a230fca201c29685c3140639643b48947125624244a0895b118a38bc08c857713e610f46d787010caa1d7c57c4e2f944639643b4893f12ce21dc4fd80f5066a367e1e689fa9b0b021c4dd812319b635c60628386915703d4418c1d71013037c098480780c201942e887e51c5e282c7248a0f1ae2286c4038a1714461a042ef880914261c0473648098c92388450385190bbe1e344db809b1cda1da438487071282250c49f895b128a259c46e88eb12d6233c30587bf034e0214404893d115615942cc8403088d201e71787e51b0a201c7108a06900f35c450d8d851446282c3c68e49141e26dc04d85190bb6367c339869713ee39b43b48941128624fc4ad894512ce21b446e88eb12d6233c2cc859b0c161efc2b384df016a06ac0c082e1010a201c4a98831041233cc0af4e6d8f1a37726cfce6d1416176c28c8e2f015602946da86ff14461e343dd896b128a234c2b2843d091136167178d851b3e3952737c5650caa395e59a88d49cab02ac05289bb01161224245842908b9367e7368d851b6a1bfc6b88a1b1426392450786130cee38bc3f285250aee10f45ca4b7f96fe240a6c2ca131b3e35c450d8e49141e19dc7368e2f14161f943d287a11446177c72a8a071b0a352272aca0b0f1a395c6dcccbd0f7d367e6b88a1b1426392450786771cda282c511878d0bbe34fc6ee4d71944639b450585df0f1a36e47248a0f1c5e395450b8d3f1872284c30987bb12d625944a28967120e239c6c48d7113f6367c3bf4d718ce61ab46b84d9f86b2367a69fc0ab015234fa72aca0b0bbe1e3472a838f1cde27ec1e68c9512ca259c447877f07ea0fcc0eb830713e60d6c4fb4e6f8efe0d641ab89f313ee075c18383f9112f225c44c88f30c15395650585df0f1a283c3d586c71caa0f347374e55815602947388a130cea1c0472a87bf087a25b449589290e660c1c4fb86b1091139c634c877a9b7339b47248a0f1c5e282c3f287a50f8e288c50b878d0bbe36e450385251cae15dc21e8da71cab19d462c8d8f0f7d36e67368a0b1446177c3c687c7142e1e9471785191ce225ac4b48965128a256c4b388d311ba223c2cd815518ba395405580a7014a120c24485530d6227dc18383f70eea054c6dc4e7194161e346268c9b1cdf0f1c62e89fb13fe350c6d84e6d80c201942ea4e619cc22572735c0ab01521b1c38987529c9301840328e490ba939a63f189409ccf25144a1876c9ccb1a343344e639c0e32ec4ae4e61928a234c2b24e5f8d4a2de272ec701142d31761df83cd078e317272dc41b1951396605580a50ce619ec6d784889b0b17bc28c893f12ce361272bc3bf010e01841e683c713f627fc18b838702f6350c062857896f302ac0528b789cab10f42b24e5392da394639b8e4f925624a26b8cd710cad393658382a29c931b947244e4b8d1e18fa724c06100ca1744031897f086e18fc32286a9042e022c032801f03e212ac3614e478d42317a722c6ef015602a43e3869f0eb1390e29285769743232c5d083269c83106c29e4e3f878e1ef2654cca90a7938f607f8d41079a35d419a45378036007c29b4e3b87220c9a71cc335166e0cca71bc80901092e565ca87689c6b12c424a4e2f9416018403285d10b1e38ba69fc6ff1a7d38be717858d143538c63898d989c5f27cc2a68581140e14642ed8e2f128a38c2719c5db1a9d38c64758d4e9c5f02ac05288d31286159421e8d49090938b6467896711ce353a715cc430c1538a66c883349b53075c6d4860a9c4f2f2419a4e258c2223be47888ee9c47176c6b34e218a4a2b8270fc9bb12fe1adc3b28e1d160d2f765ee879e9c3b1d8c2548af7070616fa70dc2a10719386636486309c2f03441934e15887a03d42b54e1391d21f8e3f18959192d384628787649c1f1d742b34e0d8d4a1dea705c3770d8538261d3879e9c0f1e2c64b4e059916239a5dbcbb712b1380e3f189590f2d380634a86a11426184c5074dff8e021eea6f4c787015602a46f44dfd958e1b2456b4d0d8c2634326fdcb5712ad37e63cd8df3841237664b1887506491f966ec87e50bb237ca6fbc9651beb259c4914df39bde287a6f8c7210d7937be4fd8a230f0e37b664a87ed92ca1fb44ab8c969bd732643cd4de98eb21d5c36386ff1bcf1e5c6f2cc990f75378e3e487549bc32b5c3b54ddf8e0230526eeccbd0f75376e3c0877f0d561f2a6ecca230fca287c3c385d90116021c0318061077a0e9c3cd89570fda25943df83bf078e27fc18b86030b4e0e1a6ebc85304d137560eb8dd3874e3746305879b1b9f2f6c4744dcd814e029408c835902a11f963f2808b010e170c3014dcb8042372618c87649b8f0cfc3b24ba981ea2ea26e2c1550b35370e1c78dc18d8e1eaa6dbc0d11b6d36fe08c8bd69b7b) (ReplayFast.packedGroup 6 0x1e5c304860b18da31340c482b70d921b4c61782e100be1c3c3fc894f123121b650f8a1b0ce61a0450b87c91bd10a362d58a1b141e0a34509886d0ce61a046668a1690db20ac40385c3140614442d58a1b0ed232a44a08943127e106c211842112b625144b388c510da23ac467853f1a5e284c4db80ab014a026c4bd85650c12182c21e84d7030e1214223869d115227dc3fdc9530ff6017c465c2050fd30e8c192428d9056201c2e18a030a22157c2d58a1b141e26dc04d897b0cee184c3f4859502560a3468d8ca91282251c49f842112b624ac4b388c51212233c29f865516e219642b4856505be2cdc05785e710730214084880b123a208a146c5ab1436283c33b8ca7105610f440385c30b56157c50d87e90b2a283c33b8a030a2202ac0528d1b1952250420d842312b61214462853f1446034450d8a0f1a36250c4a288eb128e24ac484894112b620e422084430c2619dc32489b7014e029404d897b0bca159c304860b01ea02bc0e881d502920a3450b86b30e020d546788656851b184c4db809b12f61c8c357850513ee22ec45e894f12a61f3c40287fb001a021402f822304060a340f648778a7a2e9c31a47e9941e280c51186770a22179468d8ca9127e106c4b38b41161d16ae68f8a170b56284c3f48d5d1056201c43b85c3141e280c51186750c26144405580a50bca1c04737843d1682122420d86b10a7a27dc46588fd17111fa66ae882b0b56157c05580a51376022c3f44d61872234826aeca23100e21dc41585e50b86157c6b74d1f90ee1f1c3558d8890ef35e42c68877142e20ac2d58d790abe33ae3558e5498db1e1c68f49658f0e1e5a43bc8071af2149c044806312fe26ec032872312ca21dc37f8e5f0dfa393247cc3070e7121de41585ab1426287c6bc89650abe31b473e8e550d62283c4fb86130d9221dc5a0841b0c6223e44ad89251a7921de50f85ab142620ac6bc89650abe31b443b8a2298db19cc72a4b41815602946ae4b0d8cea18c2583c3070e6d25962c68d7891a7381c06f8d6112c11fa6352848b091210ac22e45ab900e2c1c3f4876312fe26ec58685a90b561e9c4ff89650b860194299843b0a6a20ac50185110d32157c0438a230bca1e3c4698cad0f7e27ec1df82491681234e05580a512d625144698d350ac91e9e15086c30f4e0e2a3f4c807160e170c4b286991056157c3f2876518da12a42df8e751c3a1e843bd8d2f0fd131b6501897f00ca10ec5c289fb0a2202ac052848b090a164c675843d13e6230c07f8967119e15a2583c965100e20ac3f2806100ca287c2eb85270eca2c1c5c28a230bca37ba583c06300ca12a42df8e75070638745a486fc92cb1a64403882b0112018c4bf89bb1cfe287c2e186e5140618fc3208511083614f44618967119e259472486ff144617942b287bb085610f43c7866d13fe07bc5838c6c9c9319a47248e4c9cff018403287950bae39f62c68e5e9cf7316c29e48c7928a231a73cc3830ec939663c38e029c9307bc58648fb928a23ea636cb0d0ec920ae503882b1436161c4038a070a5a1f942bb8c6d1c921d92414c945105139267248e7b170931b65118807140e20ac50d8c6d1cb21e843e38e789cf7104c2df4e798a5a0224031897f1376022c6d287211c9939664fd87e5100e281c296882b143631b42bc8577079a1dfc3bd8da50ce627ec21e80f5010e26ec5098b3102460d6c4fb8229066a21f449589090cb634fc72e4c6d98da20ac50d8a0700c201942c185d698db31b450f880713f61f94503852d0af203d451187871c430f346da4e1f9c5e281a700c35d0f0136d66da8c969bf72514437832698db281c4158a1b100e14b43f2806112fe01942eb858316a615dc6e6811f01da15642068e5890ef1e1c3648c591bf61e5a415ca07105621da62ec5811c4121de7008c6d1446287c3c38877142e201c29687e5015602a43b689411286256c4a2895912d61e5c3cd86c7071e1d5437f87bd077e381c62e89ff1c92387c1c24c6d9446287c43b8a1713f638043b68787015602a44a0894312b625144ac896b0f2e1b1c3aa86ff18d939ce0c4860a9c031d9c3e44db592ba21ec19a482b940e20ac511880713f614b43f28db50afe03d46cf8e26910322644404db5900e21dc50b852d1ce6284c21e88070b86280c5118db50dfe1b7c70083cd0eda25044a3894312b624ac4a288c5121225ac3de875b0eba195429e8677083618fc5074e01942610f43398769128e24ac4848e010ca936d6509843d100e36d43398769128e24ac4848e790f421bbc69f8c57141d39e6044806312fe26ec726c7650d7a1afc25481f91c9939ce403852d0112018c4bf89bb08b21d9458386df0e261afc0fc82a29057201c503852d0fca20ac2bf88070a5a112c72c482b900e170c5018a0701ea04644f9876d03ae2524478882b101133363898db490ef33342c08876999b201c2968e730eca1f94403852d0afe333443b80871376162466d4e77879a288a739c4531ce539d60438061019605e2739cccd140621dc5098ac5128e24ac4848a130cf610f43b3858908d227cc739875f19cd39ce4fd80a9014a196410f822913ee0d841434ccd900e14b43f28ccd1cb214b420985bf1c921d92666c7e5100e35e42968ccc9cb32e143b2472b8e560fda5c2c97f13762e12724c08700c20c5c18d8178999b))) (q (q (ReplayFast.packedGroup 6 0x12a024c0370091012e01b804a813325e404c40198032026200bc0170131005600a80988043278c010493d93a6008249dc9cf004124e64e38020926f27ac010493593ce0082499c9ef004124c64df8020923b277c010491393b6008247ac9c3004123c64e5802091cb275c01048e19376008246ec9b90041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010488d92ea0082048c09100410106020802080bf223402f400d911a00323fbc88d0fed021647280848fbb23943ee47f591ca1fd240dc8e510351ffe48e87fe8fbf24743ef47d9923a1f6245ac91d1169219e48e88668faf24f43eb483f927a20fa410c93d1041205e49e88168fe724f43f9479392a61e4a30ec9530c39148e4a9852291b7254c48948b192a622c242bc95310ad20564a988149137253c44d4855929e2152420c94f108120764a7881c906f251441b440b928a102a46bc95b126512ee4ad84ba8177256c05d48c192b62372442c95b110920464b388109007259c401489992ce236a171c89905c507b644c81ec91132264444482d913220b2405c8f1101522e647888e0913b23c446b479392a21e4a44dc94d0f25217e4aa87928ec324ec3b0483b92721d8241bc9350ec120464988760901b24dc3b0461d91ea1872291c8c10a4512ee45c84ba8817226c205480b913a102a171c85f05c507b641d81ec900720dc0f640bb902202ea042c80d01091ffe405808480bf200c02f47fd8ffa017a3efc7ff00bd00363ef800c8fbb1f7400647d98fb200323ebc7d700192cde01c8b3695bb00ec56e47cf80521f3a5c9c613172533ae2c68cea8f831e3c3e04cad8f1e32b23c1c35b0f05397e0228e5e9e471a3c7404e8786323a1a75dc35b1d7535de33c8d76821700e4085430981420c22071c02701c52b9e3c78ae6841b00a4106410d80720432084c039021108d601d8234846700ec1194237807608da222c03d0889111e01e8446884f00ac213442580561092024c025009114160518504809700940254f218f0e1ef278fc6a51b413c6e0548f1a9b9b162c6e64cd98d363362668c03319a1336e0208cda88bb011422e450d81561432076c02f01d903be01780ee81e300bc078431181520c4218ac0a90629076e05381da809f00fc02741dd814e07725a3c045168d048e0208122824b010409241278082049a126c043049904a6020812881e700bc079431381520c4a10ec0310439076605381d884a3010c12842538086094a127c043049d10ee019843a843700c410d42198062086210bc031042d0ee601983b89e3b1a9c3c047cf8c26186430d800d041a1f3c4a7883c9e370ae41894f19862e3a3278bc19d0bae3c5603883bc9e27129c2db4f11894e1b0a787c45b0ce13c366fb87bc9e17129c38e86bc89f7129c27d4f098a5a15da77bcef70ed93c1e02681529e0b10f43364f0392961db2780c6b70c813bfe5d98c6c9dfb0c94437c94510dd3bee10a86409df31b9c35e84bf0c7d3bde4ac89409deb06441c34ef383860e1a778c6e10dc601ca777cae90f553bb614c8384900b20140424eeb8bb23ba627e860e9dcf194c1994ee5839a1842771c2b506493b861d7879a9dbf0b8416f83329dbb0f6c76dc5eb0f7d3b6606d83af064d200602f88e510013b5e2f785190ac93b563af863092571b1c3224929925224ac4764ed397b6234274bce970e613b463c387989d9f184c53e4ecd88a633ba3e9c7d30019228e49e88a29d971bfc3808c4514fd3b2616982d106653b1e14f83849d5f07f47574ec5871e0e12450c95311411e0e35885930f053b0e0fb81f507093b0636386409d7f1bfc75ec43d0ccd3aee026859302a13ae63c4879692b3256c4ac87989d6f233c3b44eb585da0e32759c6ff0ccd3ac6117861b0cad3abe363864695d7141457580849cdb177c7364ead85420e12755c44b0af53aa620d86349d4f14b42bc4ea583fa0c92751c42b0c7d35c618f8d709d430bec10f827e9d3f10f427e84829beb1a9c3be49039bea240a74ec6b11b413a6e35887809c1f129420c49438a3229ea467c93f12ce233c4a1894512d6383c3dd4e998e663a5e3cc8bdb12493a5621a863e9d270e341c2818f16093a4637286be98d31bcc63448a7929e229a747c6330c6e18542124e8d84860d2a483c945120e195a745c6831a793a261e9836a9d0f09241a94e858a4e170c3d68ce11d0716dc164818f167e01ca740c4510cd90f960e281c916a50f8e1f2809307c5306660c88ce9ce725744758e730f3539fe2fb87be92132424495887d0665033618b8765070a0e2c1f080cc9cbf0f845a34e4d90b60c92724c5cd0b9601ca6f7c5df1acd37a613c8277091536262f1860f1af3135c2b24cbf80de01c41da4c6586b2046465f815108da319265fc19303b206f40dd8cbf0af131962bd857d0ec60d34632834e972719dc3b58b930cb135ce01986429adf0f04199493392661d826aec2110c8130fe0218c3e9a5f00bc01985589847161c6114d1f8d3e191a678c52d0b71333616183b4994f14942c18556989308245878d76973b07142bf4b8998920992402c94f10092c3e5ce83249233163454e48fd805e066461448c58ec235cc2b2486d805e00cc2ad47f994460a3450f87870b56286c507882b013625ec2f2886d0ed225044a1895b128a2564475896b0f36) (ReplayFast.packedGroup 6 0x3d547c08f7f1ec229327bfcf551f023dbc4b58c1716ce25c43f58f7f110a30b429c83c707223484193836b06d20c941f9815702ba078c1028fb585fa2e1e0718b8710253df6075855c9edf3e0479848df9eaa3e041b288df1ede291c5558f61154e3cc44b5897110de21ec3f583c70722348419283f31462095c2c8833313861dfa7b7c36511be3dbc7aa8f811efa3d547c08fb5157a3e845284fb597e629343b68fb3878e328c49f4f6f9eaa3e047b78f7d952a2fcc5214f6f9f023df47b74fb181c61f6440c4faf8b223eb61ac877e9efb14647c08f7d14a23eb446b8f7e9f5b27044c285390c2a185c1e38391189a25ac4b4897110de22143f5836b1a423eae0ab815d0fa2204c07183269efb14643b38f811f563df455f8c4d12d63ebc41b4f7d8a323df428c87671f5a17342d58faf0f7e26cc7248f5d15d221ac3d58899057a166424686c29f5f185c30a86130a3225ac4b48c91118215942b3859b0b321f9c0ae8f769f5b3eb47ae8391185a1ea444886df07e60c1c55c4fad841231344b5886f1a761eb27d5c5191f023df47bc86170c2a14643b38f8111a223a42b28567007a1f9c0d88fa50c12135c7ae83c310d62b6444c87d3016a166a7d4c3c114c93e9e2c68e709f4b028c04f860e9f0f23047c385989f470d6464448b5906a22d424a4fa184120e445e24f9f9416006400a801711c93e76288876d128224fc4a48b9f11ae322c7cdc8ef0aca3e667c186089f2f26644ea8a09148a2a74104876d1eda25027cac81117813e4e1c88953860e254a7c8c427001a22927c1c40709ae14fc29e80d9096a3e0a7b3c53f01be28b42c9877f0ef60d6434c8a5716422a327b2c76d15212d9e3b68a9c89bb25ac4b488c7192220dc4608b670aca166426e8f7491bf3d947aa8f6714ce29dc4c689c913fa29b45358a691eb6144c46f8b9f118214f4696859b0b32108407080d91f0e2274645896f11ce1efc3dd860b034e137c1708f6302bd3e1e7c385649f1b1f5c41948df94ce29ac2898f5b13fa272446888e912d215942b386090c161efc3dd84d7034a0b843f087ff115a22fc41a8f8f0b36237c463853d1f1a108c38085049f1f069405a818102bd3e365338a6b0a2614f47c5c421088d3e261ac877c9ecf3e047b34f8791ae3e1630986171eed3e063c7879115413d9e7aa8f67150e29f45f98a409ecf3d547b3899d13b22aac5458a970a323dfc5cf88c111ae14f46968599080203642588f810aca13747c1c427113e229c3e8861b088d3e0644e896f1e613dc64108e369ecf3d547b885131ece29444fa898513823dfc5cf88d70a7a18a47b64f7f92d23cc27b9c8d712d13d9e7aa87671ee6144c7bc88d111d215942b386090fce028c26b803d0412144c7bf86150c2e3dd446188cd113221d42cd8599064a055c0ae84af1ecd3dd630b86150c2600f469680d91ee93dfe2898f7d8ec23dee43a8f5c9ef330b47ae4f77807a13747bac447001a22b27b9cbf315293dc67aa8f6f95422fcc5224f6d973e30b446b8329064a185430b80e101b20e643e88ced1ed7108c29e48b3892a1f5c4594f698c26235a5f4c22917d13d967aa8f691eb63d945268aa717e629ca7b2cf691eb63d547b58a67139227f451f8a6d14d629a434285130ed239b44a0893f12922e7c4608c8b172e23bc696859b0b32159c3df860901c203647b24f6b9ed23d6c7aa8f609ed33d5455e8aab136227b45108a5114ee2a547a18a871542082428c87690f2225046548b9f185a230446b8423084214fc192859b0c2e02c40c18f6787322bd25f9c3c717e63d727b2c1ab02be13541708f63980a2b627b0c76d1ebf24fc5cb8f309ebb0e444d74f5b8f1e1e345354f598f1e3cb27aacf551eaf177c2f28a889eab2a542ed8aa09ea70a4c3604f5189d613d42444f4f87823d361cb83f29e970a847494f498a06140457f4f4781fe15aa7a2c1c302f53d0e555868514a13d0617882f503f53cfe12386709e7b0a8477886be9e773bc435e4f39812e13c436282bf05453cde27a84f108313cd602280410af53cce5148f2b144d3cb67968f31878e1efa797c1c302f13cb664a8a529ae700c46b94f2b87a61efa686caab14a22acc6868a649e5313e43908601812618122ffc601012a17fa793c091011a1812792c7430e961af278dc78b0f0e29da642c5290ec93196214848298b3071c0944c498d061a1c55349ef9a9e28a24f5c01f03f212ac36249e7937e17542aa49bf8ab2066c2aa47e58fca17044df49e3823e0d324efc7890f1629aa15cc2b90d7d276e207842d13a5275e02280430ce1274e35e82bf0df9273e35f864512ab07c44aa49cb8d0e1daa4e3c20916b5270e52d8359146126fe2d285c5057e01ca4ddc58d13731a643c049af84120c924bfc58f0f02149408c8c65190925e61e083f292eb12a420c49678b1a256e3528780857f1af415f86c492ab0aec10b4953878208a41998c1b07e525461038b54929f19e462447a7863a1e9a4a6c67518b100864d38020927b265c49e493b932624ea49cc98b127124de4d78936926b26ac49a4933936624ca498c983126124764d1891c9227267c48948f5930e23d2478c98f11e123964cd88e4813325fc04c48e192fe238246ec97d11b900fe016803e806b25dc01a488d804622324a2c2e51e35013e016804e80930274024404b813a)) (q (ReplayFast.packedGroup 6 0x266e29385c311bf16342ab48b38a2625ac4b4896f118e20dc46088ef0a7a185430b859b0b321824211815d09aa22ca444c6190c362b6a40dc88912e1056e4cd88df1f02056c4d889ed1442294455f8a871542144c40d8abd0eda25045cf8c2d0a7a3db45558fdb064a0e3c5ba4fdd896a18427edc41b1f2f07f47c9c6e50c893db61048f6c90372a1c2898a5110362aac7b08a3b01be405a7b0c58b0ef61dfc346869f06b22acc7c98ab8903708247ec8a3b0b161dec3bf835914ca0f047ae839110d630b440888910c260fcc0f2cab3060e1a4c55c415b9336237c7c0815b10363d842ef85eb0bd229ec4cc89d514122a7c7cb8a970eda250449f8b9f185a2e5c7ee8e371fb6235c29e853f080203643eb81e519e53f6e53d89d51332145428b87d703fe33ca7cbc76d128230b4615876704121a147cb8f6f865214ee3af853b0c69206e7c0881b150a2a7c55d85df1e62177c289896b12e2231c3f58af91472162c5f98aa90ef61a7c1e3839107e60c1c55b481b9f02206c7b785df14f62a747ed900ca02f2be446688751c7540563808ae6a027162c3bd868d0d3e2a6454d90118e0238fa7eec3d51fba1ef2807c82d12193f6e2ef8a0913aa26642f485eb04123f6c7ec8a2f0b161dfc1ac8a591c7e0f1c7ae839110d62bbc4418811066a3b7c1b586150c2e2b6405a87d29fb7177c2ec850f1fb628bc2c5877f0af20d6407a8a59078e0cd45e8cbd11eb93f6e10480df065221c459a85871ce2308c2bb8a99153610f44a64fd981be2e9457c481b92d223041b2881b15062a7428985df0b3212345f98aa71fb61b943d587a90d86067415e82f10ba20a8c26581f10c89206e40d85df1fb2403654b900b8d4a2f527ecc96b10de3d7240dc81b17e63f6454b50038a2a145c3e8481b97e625c43f58969118222144b5886f078e0e44690836b064a0c9c1b483f316fa055c0ae81ff040a0c1c17e828f10ba216440d80e30a26166441b84090fae27644f0869f1fa5056e522815b149a3fc65d98d2482b7291452085130bbe27044c2855f078e0e443df896b12d225c443d8837110a23043f5836b06d21664690815d02b607ac2048a250fa6162c40f877f02160d6419a8a3c9ef3176407a8b52938714843eb499b9ef2266c46f8f812006270c7d08a970bbe0f1c1c887bf12d625c44378c170fd60c947f8876aa01318d456c84b915f9401e2e68ae8a00b1b6402f891693873e048028a97154e177c2c18f310efe25ac4b8886f10f61fac1e383911a420fcc19289c304ae0cca802cf8117e617642ef8a9d0b061dfc5a980f5078e3d741c8886b185a2bbc44883351a4229641ac8a2ea0073de44cd853911be3e045238a450bbe0f1c1c887bf12d625a44b8886f10f6305c44287eb06d60da4690815702ba28942c29003149a1dac33b86731fde2922801ca2507221dfc1ac83f3064a0c9c51e82ad1d92080c5c350018b061dea7ffca1113ba2bfa7fec2091b6d3de64cd8f7911bd3fee0eb81349ef329445558f79157a160c3bf8f5d072230b44488fed1ff30c1c6118ab89fdb2c644bc8a3b06b229926dbcc2b185a18d46db83289ef32aac5288f430ed63de44a04cb98a4a1614505c1190af1266e65c8fed0bbe266c5058f7f153d3fde28f88d69feb089c1118ada997332e47f6c9b314463dfc55f4fe383fa33ca65ccfe311be3e047fa8a4f157632e4558867f1ebd32e67c08ff71e6225ac60b876b0d0e2adc62e8b7b19723fb27fbc6731ebf3d7c3b54ff59f023cc44b58c170eda26ac50d8f7e9fe733cc7f8c25f07e53fbe62e8b7b188a13e47f6c1c70c053fae321863f058e085a7f4ca4d1f922ad27f3c11906993f961cc8205064908de134826703c208da7f1cf9911bd3f861838b189eff1b947bf8e490f513e662c18e0c9f273e4c5324f7f8df61eac16282bd0c8a1afc361843109e6334a46fcf811eaa237c30f8f7f1f322a144f489ad15262afc7cecf311f3714444b5896f118e32447cd88369f33187c7aa8f811fb23e6455e89b113da2a547ce8a869f333f647aa8f811f323d845484f999fb23d547c08f991fa52c46588876c9fbf23bc3044b11962224fa7cccf990ce62a743b4893f172e3f7a7ccc6730c3e3f7c28c896b12de231c6488c17106e23bc2b285670ed200f43f38f9915053f7e3dd8fdd8dfe3f6e37286bd0f521eac59f8fd09fb31a947e94fd788363f560fe86429fa71b943d487ab0c7e132c7e8c19d0ba13f3e3ec88229f572dbc3dd4f7f91be3e047bf8fab15262afc352877b0b220f1c1c88a391f9b31346908fcb8fd625c27d5cfab144626cc35286e50c821ea43d582c51c913f2618383f29f573d547c08fab14863cc44b887eb078e0e4469083f3145a0c1c2c88a8f0d3e1dea7d5c5391f023eac1e38391189a3f1e4b5896912e221bc44287eb1f8b0c9c1b58d2107ea060405881a31f870584071881710653ef61e983349f5714e428c8fbd130a27041e38391189a25ac4b4897110de324441b88850fd615941b4836b1a42101c0f58faa9f83235c7dfc9690f753ef628c8539078e0e44626896b12d225c44378c91106e22143f58325064e15942b3836b1a4200a40ff80af007a101c0ab8fb09f77204c0714fb98dca18fa7dbc68d0ccd3dfe46f8f551f023dfc55d8f61157d3dfe7bf8abd0eda25046168cf303fa1b9421b86449eff) (ReplayFast.packedGroup 6 0x30b444886df1fd12f4e1b28bd2999b305c4434bd397a60184031882b1d05332e1e383912086165c24783991ec61ef437f904f0bca17a42f585d9199a0c9443a8c2d129622441f982fb060e1db455a8a371522418c3aa852d14c204646654ccd8b2e123c1cc904f0bd617a42f283c71ec61ef468b82050bb20d943d587a90b92333482f4d178722410c68b876d20c7279450c906310d62bbc44183351ee202d41b55063a05a0c9c06c90629a2f24fc4a58aef0fd6345a831c9e514323dc483188789ee30cd476f8f710215417e1e383912086419443a894b0eda28dc82f8a60a0cb0f1c1c890430b2e40b419380d920ce417c53089c513f24192833ca3713e226f4832c76d1282418e442836b180e0da282fc2090dfe0e441e3905f10ea30b44a588910eda2a9c7f490618d421d4282fc1ff07220f1c2cb902d064e036482e888706d60da40b082db0fb5417660b876d20b72a4482cc52d20ab0464828c5890af1413e2cb8f631e61413661786089ec725ac4378fe5205a25c43f58969110a0f1c1c884bb07e60dac1b48325064e0bf47b143998b2e27d44e08a4d078e0e441cc876d0f7a1efc4a085eb0bd230b4442902d064e0dac1b480d9180d40fe28788109ecf27ec4f98dcd140d123e247904f209a0d9482a90590bb217943dc905b20a2221c449903f0f5a0e3c192836b10d621cc0aa8aef175a16e4287852d1ecd40fe5e986c70dfe0d942e483911a420fcc4a7830720ba269c81f8b0aa0bb30a44cb89831346162c61c505b86ca415437f87ab0f520e3c2e48325076a30b4161889120b61bfc81fcd2107e60c1c81f505b8d561d4282cc48f209a41444b58f30a0af161c738504d907e08241b28f310bb2179482a85eb17a6413282ac06100c616ac741c3b50f592f4e372904b151614b45e98e82a09b0d943d587a90b920ed43d582c30f5217242d5838f0f7217942ec82090dfe0d9482b8c2d112234841f9904d060e415481f50578f560b0c3d485c90b560e3c10281ff04121bfc2cb8365205a0c9c06c80df209a415481f83070e120fcc448888506d62e2c1b4503f80d228d481f8a8ea0ab1a7c3a8504d80d22a2c81f8a30907f41341eb883ea09b165c826504fa09e38fc829c96b20a321bc679504f9c7e123c82785e90bd60f1c4b5886f205a08242cb905112e21fac1c883f507e6027c1838e8513b21bbc4f0505192d621bc8168969110a08140ff85970f560e3c193836b06d203640b0883516ba25c43f583f305fa0a3a827c7bb12e21fac82783d70975413e2cb848f0f7641364b58969110a25c43f59038a0971b944cf50498dca1ea2823c5931ce141162c3848aa07321bc81683c707220fcc192832706d60da417e830103fe03645c5448f93ee261c81c85d90bca290c2968e83161617241b2848f0dfe1ee41c8903f144a410e06f8d21208330d4193503f8a5a162c2bc8577022e044c0bc85bf08263cd481ecae920770a5c35f448f930e27dc2cb89f5130a270481c85eb0bb21794521852d1d062c2c15283c7091e1ef281cc3c70f7e0e664b887eb12d222144b5886f07220f1c4e0898513ea165c19284bb0732123a81bc3c7091e1efa433c5110acd20fe4b887eb09770e440e883f487330e6415483c706d1123e4b5886f205a25c43f58969110a0f1c1c88e8507e60dac1b48325064e020c05881e302c220cc41a883f0fae219c3ef820d08420c2424786cb0a0612ea81ac511106d40ce0ea860aa05b0e6c811c0e1064d3d8e06c81e317153a164b887eb12d222144b5886f078e0e441b58369064e0fcc0588161059e3d8a5f7c15b06ca2fbc3c78a2314a22afc54385c31eda1eb43d4902315792fbe0ad8bef1d0a40b455f5031803200540215025949e409455d502f864e060c1b5502d949e2aec2cb9024a057301442b828f06da02c40b050298dba409e3458640a04b28744f48a85078e3f1462687bd0f7e2a4c27285d90bd6406c3b5867f18ba2ac2742ce8514a22a1c55e85c30f5a1ea4811c38f203a405e3728aaa9d0b3a1480b8a82a0431b2c2818730a01308243098d770e1a402280bca41139a280480b85eb0bd2407e3b6901b9282252c61688850fd63f6e1e3839120353a167ed85c30f5a1ea41c7852710da403479885d91d0a286c80e86e5141d4076104868516732ce41925019985640461048636a01b165c7e24fdb949a2ecc2e1852710da27dc74185d91e612fbe0ad859717de2a145278abf201a17642f28a930b0640045a980f51f8a3f6c554869f0d1a2adc8088ab09fb71dfc1e38f5d072221ac6168aef11220cd46908a6306b228e27e2c9710fd625a4442896b10de0f1c1c88fc497df0d945f78a231eda2a1a5f7c5971fb6280c4c98a411402273480b85d90bd617a42f28a790a5a3a0c5858bef14fa1bec1e38391203a40643de8893112221bc442832706d60da40588183180f0b6c603501d872225ac4b4897110de22143f5901b864e0dac1f98d2107ea02c40c082fd01c6205c71b4bef9406264c80b85d90bca29e42968e830b922fbc4498ae920331eac1c783c707e60c1c6118a809d071eb43d48e830b712fbe1048993140621bc192838f17dd405e2cb900d878e3f1e1c88fc70f7d3f0e0588fc29fb70d947b685c30f5a1ea4164836500c20ed27b6c5c30f5a1ea4164852710da3a144cd819900e62cfc2de80bf1e5d)))) (q (q (q (ReplayFast.packedGroup 6 0x404c528839d1c0e255c44183651e363eb4550836b02ae05748568a8712c223bc44c895d182e21bc1928fe5064e271c0ff8aab0eda2af47cc8d4f144227b44d88a3b01c63d844098819152a1f443ef8519092616627d6ca51215a2a1c703896111de257460b886f138e2aac3b68abd1f323eb4865cd4f14753e667cc8f54a027427c0ad83651e36404c52283c721e5404e84f836502b63c6c1e390f321961db454e90ef21e628244ea902f138e2a5c8098a2f21a64362809d0f31c0e255c5cb8c4d20262a2287bc5250ab143d65188a5b1516417c55150f38bbe4362878ca7f0e022a024dac495116e017c4da800ca1df21d44b18e06a1bb06ac05a8160a13f427c86e8a870a4e29440ad839d219a2af4703895d10de0c9c4e38aab01a22a1c2c690ed886e1562875c1b50bc62b627d6c5911f5a3ea2874c6130cf218d216cc2d9051d439e4378886a1c72ee419350dd8b2e056c1b28f1b078e437487150e5802e23d2871d0d9205e27044fa839d0bd617a4703895d12ae21bc4418b97064e0dac1b487bd0162301a86ec3651e364372870c0b101c5437e00b8934a17f298485f8a36a1bb4374817c39d205d43762cb839d1c0e25744ab886f11062e5c1928fe5064e0dac1b487bd0f7e07fc05882db0bd62e2a86dc76d13c940be770895d12ae21bc441902ea1af435c86cd0cf0f7d435e4e68a010b2e179470390d314f22f6c515852d0b162f3286acee115aa3b62869c5e90bd60e74703895d12ae21bc4418b97064e0dac1b487bd21a3034c60350cfa19225a2866c76d21972504864cbdb1c0d431e84a8960a18b078c154828ea18715ac2b280b702114306057851d0acd42fe2ec85e519722a4285ec5830b2228b285dca551456428453c50b98232053a815d02b15b142de4398c25026542d621b8554a167147405a8566a1632ee47f2509f82b6427c8568a50a15f069c30550ad9c0e257460b886f118e0e743b68325064e271c55e81fd01be2aac51d8f61152a34e4855c41b21531a94321509f82b60d9478d83c7213d429e4ae895710de20dc441836b06d207ac1478059040a058406c832aa14b25744ab886f110642741b5509f9c0e255c5cb87bf0bd217ac3de839d11060da416d836b12ba21bc4638597101e2c5484f89f513821ffc56c883502c20384195853f03c6422a851c0e106554286296858b1415427e3df85eb0f7a0b6c4378597064a3f943edd09d03fe1f6a84ed02d064e03640b04b158a2e2c525fbc5f517ed426e2718564a13317d46498c66a09b17a4826509792de075c84ac8ef0c15424e3d687ab0df62c2a848c80515b2422c6c3853d0846108467680d70fa5107634a8c4481ab201456c80d52116361a06ac0dd01aa33b420e87d29cb7114c2bf4bef8c2e18543e941e58bca219a0adc15b17de079455f8e5b1472423e1e39066a11b2be4845c5150a2e1f4a844c5870af137fe2f28dfea0d7201471b87d7083a33b281cc1f50545396e3c78a4f0b2e396c55d83c70722421c7ae8aa920d62a4c626896b12d225c444287eb097640e2835c58b20d61dec531869f0d1a2adc4a98ab0a10f21ac6168b97189a1efc54985d90a5a162c2bc8bcd0232298a5e6c87912d20cd43df80f51799421608287d0a107212c1314e5b8f1e28744f4876d128230b41e383999a2e33ca0f2cbef02b607943ae878f14a20e6451d80df1cb621cc5d68af89cb70c9c194838f04122dd455543998f1e29443ae875b07322af44d98a23072204ac51089ed1362164c7388ab31cb62aac1048f5d0cf2253c43888730d8e2c944278bad0f5218d4585842308420a9429f908181c2036467687fd0fa241ee3f982231ff301241324e5b96ea1b9435287a90c820b1458543998f1e29443ae876d128230b47ae8cf3155607f437286410c8a19cc72d41e587323fe40f290779476419e1c8904283cb3fe45289067157a28844f689b10b2e0e440f28a951f46299483b832503fa41ec83fcf5d155541ee532907b20fb1b94320507b8d3e1a3455c8953156541e62c98e0ca0ef0e444358873185a2bbc4418bad11220cd4199836b09760fd41f9810504420604180906902c107961c88f610b1641ac3bd8aab0efe29947ae886b185a2bbc44883331fda08a40f250718a222a527fcca5120ce2af47fc8a9520e241d651d907381be0e44837507194a2419c55e83c11f462992837cba11a5941b640888f70c653fe61c883c114ca41ac51d80df064e30b44488ff9163141ae2c58faca0cf28844f689b10b2e1db44a0894b173e30b444287eb205a3f941c88cf3064e07fc06c906920ce12ec0b0836aa0cf1db44a08c2d144227b44d88391064e037c06c8cf303fe3f94816893f19160f041e183c520ce2f4c54a85e30a22159c2b28109087e3f3a834c833106a1f5c20e87dea0cf14b43b68941185a0e4419380df14760f0453281190b1215ec225876520cb0c6418d8932a0bf04642c484530af5413e124845b20613fa604e80a104d13d8e14586be9d070b5416f826297a71db44a08b9f17a5345e3b6893f172e1efc2f485eb0f7a2504616902d110a2e7c0ff8029091e345c28a853d0802235a68bc7d90fae20d471b816105b60dba665c80519da108c2a24bd3900a38dc676841d0fae123e28b80d91b0d107628a841d0a790e662478399209e17942ec83c70722332c5e9901d1eba) (ReplayFast.packedGroup 6 0x1a7c437887b0fd60c941f9825706663e6c5318a9306b2314a798c0f510cd3b2e28885649a4b1a6462247db8f1e1f1c3ed8d25078e0e4418383f311262244447886f110a2e5c19383251fca0dac3df87bd181a060c0ff81af0bbe1c244ea8a09205534963c78a81153634942ef8513078e0e444b48bf3110a230455283690b320a2c24686e50d851f6e2cb8ecb1e6225ac4b48971110a1fac86887daa07b04642c581509373164c4dc5025880e111a3edc86f0f1e2a041e3839109760fcc192836b06d23f9417e87da9e63165c3c78f3120b617ac1e38391060e1ef41f987091126224443788851fca0c9c192836b06d202c40c181ff17153cc62cb878f1502278450a8a35078e0e443df8c4d0f7a30342ec8a8f0a5a42842c58a5f179a30b4442902d180d3b2e79891050f1e0f1c62687bd0e02419c53c8a7f0d323b2a7dac58715c13cc68478a8095831e3c29c8ac11e622a7c2ef83c707221efc4b5896912e221bc44287eb064a0c9c7f2836906d6440c1f981ff02ae05747da4f318a723cc4812896b12d225c443787eb207943461e390bd87223f2281ec8850f1e0f1c1c883f507e60c9c192836b06d23f940ea82fd01624432812cf3102b601ec3e3878f1a4a0f1c1c883070f7e0fcc2ec85df1eaa224c5178b5310f632e407a833514b134963c78d2515353cc60ad807b220a3cc27edc4e90a193cc63e383c70f1e1efc3de8c0d0bbe17ac4ea8a0915360e4488190250e12224c3ff886f106a33ec19380d302c12b0603d85390b2e0f1c5608f31143a27a429385390f1e1efc6268c0d0bb217ac549858316a603d481e8a391972298c19a8bcd210e2bbc442888f1fb540f63c787bf0bd630343de8a1d13d2165c1c89103204a224c448886f110a33ec19390d106d12b061e385970a721e3c5608f310f792b0603d85970a721e3c1b286ff22463cc429385c310da1efc62685d9217a16dc67085570aaa12fc2078d1701d6039c560817900c640f404651238b86165c29c878f1e6240943df81550bb2338288fc5d90bca447a890c58d2169447e8508a92a23b329c88dcd1719c1446682e85b680f7056c03d87950f91445e21b91158d42444e36e863ea1fb1f4c87e50ff8c8a2554361483f92aa19021ccc0e11a5901ee87f807b17662a0c55d8a4d12d223044b588c70f1e20fc1cc8a9d0a2616642468bf3154e1b9436189551c82191241fc07b21fe2ecc5268a830f1e20fa888c5030c11443e29a910186361d9287fc07b21fe44045268a9d220a1e3c50c89e50a7225c43f58969110a25ac4378fe5078e0e4425d8fdb06d60da419283270106055c0ae910d83fe2e1a885c43d1b7d442634586ef0c81441e3e6815aa20b25c43f591029f7310dc7dc5103878e3582880cbb300f53fce1c88ff2a1ff165c29c807b1e631e3c7e24d0f871e343a03dc78f00f63cc2858c8c10b4132be10f8caea0c7345c2de505d838616f280dc2450695345e0c680bf01d901ee03d878f06ca17642ef901b15762a742e18ce102aa0f1c68b9025872234841b588851121345e2ef8a9d0a4e179454885d9217e28dc2c28d17185a2f3280dc5df00f614e43c790250eda250444285df0bb201ec3c7901b148a170c670901f82aa0f1c30e501b8eda25042f485eb0bbe01ec29c878f078e407c4ea8a092035407e44285d90f1e170c67081550c39345e29385c310da155c67080d1031a02fc0bc8327010e0e3c57487ae987b1a3c6224c07864e0dac1b480d9035e301a03dc78f00f63cc41ccc5df13aa28245228a7b153a0f1c1cc4b5d8dca1eba30ec39106d501ee5ae905b0bd617a42f2807b13ea26144e08a4d148228f43b683d315ce123c4a0893f173e30b45778f7106663b7c06f8af915b20ca40f0908a80f717a42f585970f1e187403d8a01139a2a0c52a876d21620f4c5738941127e30b44428aef19f60cd41998edf01ee088456c8c0510ae058487f407b8b2e037c84e807b14c20f4c833407b8bd217ac82e83d500f518762f285e90bd61e3c61e8a01139a2a0c52a83d315ce1db44a0893f185a2bbc7b8833506663b7c0038009015e02dc1148ad90652235c104861c987b30f42f285e90bd6165c3c78d1714c20f4c573839120c5345e3b6893f15de0f1c1cc803900760cec4e243998eda2504616878f07312d763c78b5d1e62345c5268a410eda037c4a08c2d1c75345e2f485eb0f1e423c80f4cfb873633ea03dc0df0bd217ac3c7876d20ba250403d8c2d1a2e0ca284ec0a3013e02743088137105223aa82ec0df0eda42c44a08949173e30b46128b7d065207fc06a8039006e04ca5aec78f16ba29345208f31138226144fa878f0bd617a41e387bd0722123c3b68941173e30b44428cf3205a0da40f182a905b641aa5aec78f16ba3cc282dc78f1e612d763c785eb0bd22d7480fca01139a407c5414b5d878e2d7461ec0a3013e28643088c3d0ed92d765ae8c170eda28dc2f285d920b92d762f285d916ba440482d8a3696bb224c44385e90bd6165c3c7839107e60da41b582fd06022d744f28ad9180a058484e8ba316292d762cb848f02c220d45ae87ff00060a3a880c76d10b640b287fc28f06dd43f61eb83d515b143ee70389630fd642b287cc6d512a142b61e38f60a13f12dc57f50138cfe08a47d6caf10ed53e66296905e9ec30e5c69044939fea195a0adc15b213e)) (q (ReplayFast.packedGroup 6 0x16f28c5c40d08b92c6e58d8878a3130e1c15e838ca30f0e9c4a74953872e254a5c6c731171a1daa8c2c3070d0e1cda8c1c3a704123bf28c0c76501820c74022517f9d1645f66158924a2f7185c41b4af384062bca8bcc3ad0daa1e628bbc61711ad240e3c386c90c2619d438091770f7a240c32a89051b1a2f6c493879907d61cca481c7870d92380c4815175807a45d2481c7870e0245dc3dd84e1007a1ef448181b50cea184c364913f0fc222b48b984e107fa179422251778f0e1b2464e4e039c0624928bacafd22d945ce3188b2512be1e5a481c7010cea1b2416e82d318a2240c3995171873a2e8e1938ba30a7d45be0df8122a2db13840da8ad8a2d70cd416e8336a2d3090c1ab8284a2cf034c1935165809a121a8b1c6850ed5458621990a6a2bf005c00c8040a2bb17c4633515b805e00cc2ae5159883615528abc5130b35455605e80eca2a743141b450e381be438a8a8c85b064d453e3408a46a29b037c099514b81b21f5a85bc027004a1f9c5be90b71301236641688d891672004459514992ae22642cc5147975a20ea8a2cad917de2042666c369199a1daa406cb251019450e01b803b13b245061048264a27f028c0508736a27b1e3c1ea87090f792f8e37c8be2a2773fa41048a0ca27300c40198f92a26f253453f5135807a00e42b4513380be22fa851c39b21452bee57d8ceca263108c3659010a25f1e3c1e390bd1f961efa896c0df0a8143661e3878f21b10e8632a875f0ac90e7e1cf83a119da44ae367879687430e843cd501b8632406a1cfc39f22531b443cc51279922231c433812d1a59448e20d8d38a20f248438750c783ae0fda855c3351ee2429628b80af1b0d41fe3668732a0d3080406a503d8c36088c32b483f8dca1a3c41f86be938f1a3c62f415b80f6271c0ad4fe59b9e18324e3ca511fca2aac87789c69fcb43bc8668abd20fe2a1c703895d10f60e746728a3b16b607f47f285d92252231c855853c9fcb26c45288b5b03fe381c4ae88c7205a28847f289ed073a0c9c06c906912c61fac1b28f1b158240f40e8910712ae22644ae88c705fa0fbc83590a509aa144c2cc507fa19a2af45ad8fed83fa3fb281ed0c71c0d3fb63528c2082b701ec5288a2113da26c40ad8abf20fe1f1c55c8391060e449c8918aab04123d743418871185a393c427889104d2098c4bc8b1907f23fb41f9804705ba299451d81cd03aa181c81e8739152a1b2c3668afd21d544a628785110a262a54550858b214215e453280f51a21449e52887c715720c1c1c89123155608247ae868310e221ac6168b25109e322c448826904c625e458c83f91fda0fcc023821f14ca28ec0e683bf207a0d4454a80f506961d8c4338567150e1d7c28c85910c6a2a8420d85c30aa9448e52887c715720c1c1c8912307220c940fe91258dca434a891cc2d1122441e58c8fed055228ea83fc07b14a22af43b68941185a441c83f510d8c1206a4308510780f62afc55e876d128230b4883910d19e5447e28184b90e6144360fe86ef21af1a8432050d5886e156a85dc0d10ab5429e29285810aa940be057810a9f8f184c5594b2f83fa2cba7e2c5850aad3f0e29385c30aad256e29385c321690aa62c9895a80f71e3c1548795073a01ec4fa89c11f86381c4ae8957118e220c5cb83c721e60dac1b487bf189a30343de81af05b617645218ad9180a29142968155148216e42df84c10bae05fc58a8160867712fc2de407b85520e7403d878f1f860f1c8798fc71f8a381c4ae895712c621ec4418b970fd60dac3df8c4d181a1ef40d785d90676429c050897921753f167e3878f21e629ec7e2902f0f7e313486b85d921390cee01c803b13aa26f44e8833b21422712853c95711060da416d836b12ba21bc19580850ffe2b6442e8835214e145c845816103fe428a869c6a50c813f1e3c7839d219e1efc7e390ef19c93f1e7e3878f21aa43cc4e690d2a17728244f889f92142281284ed0bb14f52b5656a83269f8f280406f909c9f870aa41ce878f0a723f1c2ef85eb078e44348178e0712ba255c4378883064e3f0c1b5510da06e381a843c5250a4e3d5281bc96320571fac7b04fc78a721e3c1e390f31f8d403628d85648657009c014832a970f19cc3c04ac19c0e373c304497f81463d22459c9150dad1f6e3468780855301ec3c787db149e27d44e083c7072225fc52082a90bb2177c2f485e5148a290c2969067144a162c8508579147a03d45e68335185a2214440902d180e25c43de42a987220f1c4e089850f1e1efc4b4888511820da414582a9148a144c2cc848d0d861b944598a46855327044c289f50b2e0e443c783c70f7e25a4442836912e21fac4b5886f064a12ec154903692ff01ec3ed8a4f06ca25fc2ec85df0bca291452185270b86160c5a985b90aae06fc0628d1701d605e24bfc5390fb601ec1e3878f06ca1efc4b5896912e221bc3f59103144a2b045228b8712fe28f25c3c78f07220f1c442836b02ba055c1b48d95064a0c9c16b81e705522e1a4bfc59113ee0d644dc895b12fe29245238a430c263a1628c88d695831e3c29c900c8fb701ec3c7815b15821f6c4f48a1d150a1f2c1e3839120ce28e481585df0bd617a42f28a9f1526421c296911f0b1640b45318e8515ce2f344428c06a0570f1c8338a39072226b44f4878f17e61efc554896b12e2) (ReplayFast.packedGroup 6 0xa7c35f51bf9cd21db26c0c9b3006600c48df91db23d625046168d81234a476c26e86af06bd46960098011001e137449a8317131e473c1c88f5d1326261c8718355130536068ed80130022003c8f5893f15de47c45cb8941110a30b48d2897d12ee19a448e86131b0224e418b898f239e1e3c1c883c71c7e264c3df8c0d11ae40b42898c069b03004c0078011234a476c8f5893f15de47c4334891d12961fac0168031079a0ccc114898705060bec6c083f2a3eb075c49851f1843e0cf48f851f38026004400784dd126a19cc6b9899f0cee1a144d189870cd2313c10f91f19816262a8d2d1eb0026004400789b30dfe251c49f8b35172e38fc478831713160f348f887bd1e421d6c49b86ff0026004400784dd126a00cc0188713123a195436f8677234938fe3c78e3ea3e310f45778b97002600440078763079a0cd43e180f50bb2158c2bf893ca3df1bbc322462597b618943cb51ed8e261072312cb9f11ae189429e51eb8026004400784dd23d31db449a51e79ae6267a8edc0130022003c8ed893b23c726cc8e7c0130022003c26e8935006600bc3b1855b23c61db44788941127e0c5c5ed8b971316479449b85c3239e331447251e58f0e325a8f1c78f0026004400784dd126a0e441e3876d128224fc5ed8b970f361efc8e78936a3b7004c008800f23b636061c783a71b0224da8f0c4531345477e34282091a5547760e481c30711476e8ea89b2a3b3019c017802d037147560098011001e137449a90e31306475449c8317131e475e3c783c70026004400784dd126a25f44bb80230eda250449f894b173e30b44428b970fd60c9c192902d06d20dac3de87bf181a0fcc06c81e3055a0b6c0d7906aa3ab004c008800f09ba24d4017802d079a1db449f894b15de1fac19a83f523a703d40e68148a3a3004c008800f09ba24d43c7897d12ee008c3b68941127e252c5cf8885172e2bbc3f58e8906d21ef46068333066a0fd41f981af05b6079c05a8181054e41aa8e7c763006600bc0098011001e156c2e185df11c946fe4cf904b8dba19125eac1d716b30fd4733889289bb13740098011001e2d6449b8bd50f8e412c4c1858b237e019c017802d02a6053c08b81d8a343185430b87d0a09713742c3800f0022004c5ac893717aa1f1c7ed84dd2342264c06f800f0022004c5ac893717aa412c3e380210d4a1ac434c899f11ea247410483070652056c43888f1109e0c5c131822913154736034802d00620a1414482e70625412e0098011001e2d6449b8bd50f8e137433985871fb52f5626e904b17a947261ad877ea09719cc007801100262d6449b84dd0b0e1a9435886990d561dfc4cf88f5123a008410491c9120235dc36387ab071e412c192898b10e208a442791cb860e098a8e4c4dd2342264c42988750652037c4c1835913160c1c114826296b3004c008800f16b21a9435886990d56267c47a891d0042461e3649186a38f0c1c3c387011d3147165ed8e08a17300bc01690b896b335cc4cf84dd2342264c019802d002600440078587090e1e0421e8453123a184c8e280df13060d6c1ac88f51316082433c83a704522d6419251c5874e0c9c437895d235925e61838978a387199c8e0c66d0e3e093269bc51101be34dc6a051bb84120c1c8d3cefd11260fca825c06900ce469a26ec9970ec6019c019802f005a46f426e904b0ab2264c6a989830373054c0a781b903b1412e26e89971366003c0088013237624dc2c689932096268c8de80130022003c4dc8d531261412e0098011001e264c8de85931262412c4cf86132382470c3c7898ea24b1b7c35e44dd932e26cc0078011002646ec49b84dd0ec646e489287c70eee46fe3ba8fdb806600b403584871fb6122a892c9930a2201ac03385d1237a004c008800f224a24c48df87791ae6267c8e083211fb20d5c10488f4a387144441d8bad19d1470618b8b1f131546fe4c98511237a1d8c0338033005a004c008806b001e1dec339904b133e1aac34c8021123a1c043098e6f087a120c27e850d09ce182404a84eb11da393c2df873102f20de46e0504b8062187c82590d2a24b264c0098011001e00c41ac835b131623d47ba85930ef646fc892899ea37f004c008800f0d561a64010891d0e022d0a8dec5e5136546ee26e876300ce01ac3ca85d72373163469751b7874e18446e7879ea36b196407e8ff4a3671b2401051b18b261dea8d7c42308422bd2404c51101fe075c40488cd15f146b664b8787136546ae36386c9234b19144cf4c599022255a58fc511163d13764d989970ec621b44c991ab131614442f28e3d1306019c0098011001e137447291ad234a1d8c62c8129037e16e28d6c76303b206dc8ce85b89eeb179428889770046326c4b5896f1f36231c648883711de159430484d71ee913762f2851112ee008c3c68c9b09ba3e6a8d5c997136617943b1886d132600bc0168317131e1e3c1e3807b189a419c1ab896b12de260c64888ef10ce03d40a481cd0c1546a627885bca34f0c5c1da51a5805e00b48d1c593029520264168808a3431d8c2c18d2ea33f161c49e519d837a07628cdc6d507521e7a8ccc6e90dce01ca72bc5691cae19628cbc6ab0915465620a84e908b9464e220844315b532963d587a90c82067465251919eda170c3d687a907620ecc2668072a31f144c57c518d82de))) (q (q (ReplayFast.packedGroup 6 0x33fc1e483cb03ae25f44bb80231ace1e7c30884d9213d35660098011001e356449b8d8523e224ea6c2c3a701be0c9c439886f175a25746c2853ea3e33564835c58d22b5356600780130022356449e85871316003c00980111ab224f48f9899323e2485482183a5074626cc3e3802101be075c90980f501f603dc835860b0bb2177c2bc852d11c941ae4c5897d12ee008c47588e711e6231c437887b172e1fac194833318c60fdc0f082ff20d54856095877f0ef61ac41ae51f1a3e2262a909c00f002600446ac893d23e6264c06f81d7131604c44128aef23e20cd26acc1d71316004c008800f01fe202449d920111ca14642ed8d58901320244c54d699ad2209a5d0c0df174233a2908c77f0ef61a9c1ae515b80ce00cc017806b0ab2456c29385d4a41f2b543cc520d849a19c2905c033006219cc321520987b60cd40d987bea40f1b4c3cb52058162057a894c3ad2251480e1ed80fb066920ee36e803300621a8c323462d90761d8446b8bad10ea25042a083290c5a1dba900c033005e47fe2e191fd8a4e156a8fdc5df0f1a1efc2cd83bf02aa0e1a8fcc93b23e7160c8f5c5251a5d469630988c48cdf19bc4d14f758a263dd2857c5e7215d45c60838566873f1e2c1cf4f7581be45c25f5c811127d12ee1148beb139503560098011001e03547ba8938878b0f1425d43d78f1e0f5c76d4c638e0e318a852c7070bea1f0a6c0c3f703120fca26ec4b51a710e4e1c983f5030e34b21c9c18b1a59035685280130022003c8f5893f15de47c419a80f506660e4c06a80210ec625dc01184dd1b0246944bf810701f624f48288982a34b47c48f5894b0fd642ae0ea83a507e9360610f8069005a00c4166822504620c4c4c389a30d3a0a0a26ec0130022003c26e893523d625244778d811326429449f8aef23e20cd41998941185a2e7c85591a501aa00844be89770066008c01886110c1206a40eb81d523f23b241f8832503c241ac27285e3171a042c36391f3103d47e60098011001e47ac49f8aef128e393c8d280d5004225f44bb8033004600c439b87391dbe13943638ad923e7191457e86cb133d42968f880130022003c8f5894b0fd60354010830507460fca6c0cd810ec600cc01780130022003c697855b0b862394308860903ae176c85251f1879a26ca8f7c94911de251c727873707de18428f1c203065121b638385e90f750e4e1c980130022003c2ec80d5004247ac49f8b971366252c3f58aef128e393c4a08c2b1b0242ac8d2876312fa25dc01191e30d8e1b944cf91ef10da1eb44c9838f192a0f348ea875b066a0ccc3e183f50c6618c438381a503c2108456d51ef8026004400784dd126a36042ec80d5004247ac49f8b971366478c372899f0d8e25244778aef128e393c4a08b9f185646944be8977004632541e691d50eb61e3419a83330f8618cc472870703c2170c4c9860b0416069484851e38bb247ac49f8b97136636043d491e30d7a0f3437f87c2a3cf0ddc15151e3802601ac27885a50955475e0e8860aa3ab0bfc76f87329b03004c008800f126e36048f591c5a38a25028e8c3970f3142ae0098011001e137449a91a50ee2250461690ab12720c5c4c787630722459c193898301b224ec2c78d2ea3570e7477b50ab8ec6004c008800f2356041407b893d130642ac49d85851a5d46ae0098011001e1d8c8f5893f191642ac49d8d2f0b02265c28e91bd0acd46960098011001e035401084dd126a19cc34091e6a157004c008800f09ba123c49a50a59306161449e4d818026004400780d500421d26019803123550e4e06a84dd0f9903560098011001e137449a89b30eda24fc57791e313263dd44c583cd066a0e4c3a490a501a91d264d98d81001e00440098f7513160f3426e89350eda24fc5778333043e00b40188221045e261c4d1869705061d2433443938726267c8f189930026004400784dd126a1db44a08b9f0a2a108429e40d59366003c00880131eea262c1e684dd126a1db449f8aef172e25f44bb80230fae1f4c43280d51dba1ef46068edf15b13dd68f1899313660c5c4c7839123ad0e4e0078011002647c449b8033006247ba06ac0d50026004400784dd126a47c449b876d12961fac49f8aef128230b44d9872300621e3c47886df21ae0c5c3d7899f13160e3c1e68333064a0fcc10582571d920c2206ad1e31326004c008800f09ba24d46c091f1126e1db44a08c2d173e25f44bb8033004600c43d08645133e2c541c9875d1b0e14f40708423084203543eb87fd0a77082c3f440d58026003c00884dd126a1db44d980d511e20c5c4c583cd127e2bbc199821f044208bc4c389a3072b1abc5c04393936636040078011002647c449b80d511e20c5c4c583cd23c6264c26e89350eda25045cf8b15006600c43d08645133e2524477893f15de2e5c4be89770046413476e8f750f7a3dc476f90e301be0e941d18cca81ab00cc018800f0022004c8f889371b021e84322899f23c6264c26e89350eda2524477893f172e250461689b30f1e413406a8939234a0e448ea40d5801e004400984dd126a1db449f8aef13662e5c71f86ff23e61e3c1e387bf0bd631348f1899312822e7c615897d12ee008c19991d121563b7c1c9839501aa332c30b81e10a7620428fbc939078e0c5c47851f18f2a360426e87c8a3b70f6476f87bca39f) (ReplayFast.packedGroup 6 0x6e44c991e512ba25844638c9111de474c49e90b91b0a24c28e9c02f005a179467481e50c16474c4c141b98026004400781b923e6491c4cb8931136649440eb85e524aa1f1c49b860b1b9f373c8f252558026004400781b913664944923893123e6265c0eb85e50f964804472860b0a32094406a88eb11ce32445cb85671012494e07a924ea4a316343bf506b8f2a41aa925c3cf16b30f4457f48098f1a17bc3df41b98026003c0088935037224c40eb924b1012265c5ac89372402388c4724b5984a203541d38b59249f0efc1a6524b801e004c00881b92496238a926c3dd133e094406a87711a361a144d18e8d130d46b64a08bdb2359492e07a8011001e004c06a806900ce157c3b68125128224fc0e281bf17b6322c92488e5240224dc1de83871c0e263a924c5190bb6159a09dc25101aa019c09d81d903760d320dcc067005e00b42c781b8a48f019c017802d0b2206e285cc2510b1642e28b4c251005a00c434d9168a48b094406a834f0ce203d421e845b132e490e2888568a483090c746904b04fd2f7e5ef876ca45f16dc911c4f90d7944e60d381a90f7d412e17483129ae7093c17a922287bb44e41ee474985e6093a1eec011001e004c1ee89ab126e26cc917904b004235cc3a486730d4e1a3447a891d0e0248e618383a71d31482e1f987991e8b2f6c448492b8ee2251c7278d3c87bb00cc01883dd13461a3c321488b80ce003c2d88f449077087c1a943dd806600c449580130022003c41d88f524161dac4a587eb128e393c4a08bdb209600841838251065e25f44bb92390e660fe41f987010e061c140d387ff2272222c49b83dd0f161e6291cc0130022003c91c523f849e0d4a91ec25101aa0d2c1a9923b82320d8a917c0130022003c3c3922e9077004c0078011107648e61d3922e9e070b74781523183c20c92781c2d107e520ee009800f002220ec0108f03245f44e449b522d8a2e235a8f8c61109b21412825c0330062412a781c76d12822f6c3a4879e9317184444bc72d07f119be3c4879a84fb1f1c61c42598a2614fa128c25104b2260c016802f131648b44cb89b3079a09f419a80f5029607342f28897246109f6128866f245a265c4d985e513160f3412c898300ce00bc01680130022003c43f887b244e2274449896b126e326c3c688e52402264c43380f504fa052a128c25913060944917866f131626cc1e682591306019c017802d127e252c57787eb066a03d40a4827d839a47c40ec4251a45a265c4d985e513160f340098011001e0944781893506be1db449f8b9715de322c64d87c306661d7437f8565087a194c91c89a304fa19aa781c2590b26260a128d22d132e26cc2f2898b079a09644c18011043e0ccc43f887b110222744b5894b19361f0c3b6875d0dfe26ac2b2835b0ef210f433382508cdf262c4d983cd04b2260c017802d00260044007923b012607140dd81490cde087c126833306b6220478189348cdf48ec0dd8259130600b401781c502960524049922d132e262c4d983cd0bca01a40098011001e48f4188835b04fa24d43b6858f127e264c5cb8aef191614443e183330aca1bfc329843d0cdd48f691d81bb04b2260c016802f038a052c91c8148a47748b412c898300ce00bc016800f03b204a41f4814b02920ba41799239a45a265c4d985e513160f3412c8983005a004c008800f0062164c2c7893506be264c3b682830a2224fc34e8b9715de322c48e92378f860ccc3298564a463262c12c898300ce00bc016833501ea48c40a5523587460c94156c2ad07e507b60f683a3052148ce1c78386a46307340ec81bb23e306dc8f8522f8eda164c4d5522d84b2260c2c4922d136547c64c580d50026004400783f519ee0e3c8f8522d84b2260c916811723d6264c00780130022019c016802f029646742bc852d11ca143c0e681a1131625dc01183cd0f1a177c64a896b12d225c4437887b106e23043f59023066a0ccc0f4859922ae33dc20480b51f1a057a87bc58521ed48b612c898300260044007922d23d624ea916c9b301aa004c008800f245a1e3471788e4a45b262c4d983cd04b248b400780110026262c4d983cd00ce076412c8983005e00b40a580f5066a21ec4b587bf0bbe239429680d50ec948b62af898312fa25dc0098011001e162c49a876d091e24fc5cb8aef1dba1ef46068f70a4571e2464b51eb8b0a47aa914c4e10ca934562c4814a866325744b1886f10f61fac1928d1506611f8e3f18890a44f21e4912cbdb23c9488e17686bea44307a44228234a43f0a7c362521d85ee0fa290dc3a7079a25ac4b8886f10f61fac19283332433095c90bc3a707e548561e581070669408e1d29022a42730441fa4cf7878233da8f8c38711e13b66309891c9ab31a6c3c045f9853e0e3212cc0130022003c6ac8935131604ac1b0802d0062075c3b6893f1292252c5778c250fd63b6449b85f906660fdc10f82fb04fe23d412c813701be24ec90088e51ace177c4d945f9801e00440098ed9126e356449a8d670bf224ec90088e50bb6238e49e88098a4a160469745f993160f244be89770796004c008800f1ab224d46b381d70eda2524477861109b21ffc47183cd12822e7c4048af90a2617e284fc5db1a813b660098011001e356449a898b0eda252c3f5894911de25046168bdb03ae0e9c76c83251a42)) (q (ReplayFast.packedGroup 6 0x25046158031005e176c47285271326263c1b1402f9356143c1ee899f002600440078343132e24d468d893f191625244778033005e00b42b28567087a03d4697893b1dd2260c2c78483029613f47724ee9802600440078d67126934be009800f00220f744cf89351a3624fc6458343132e26ac2878565087a25244778947109e25046158033005a14e44c789310b2a075c774848293570d0c4cb80130022003c47a83dd133e00cc0168d2f0a7214444d59169126a346c4a0893f129230ac64588ef131e24c42ca81d7233e159474f860ea33f0d0c8de8996a33b00c4019802d0aca183c21e84fd09061de424251698686265c009800f002209440188359126234bc06f81d711ea348c413813101f203f428883dd133e19e4309890511a22dc4104897d12ee008c6a988770ac610847fa86589a5f004c008800f127646e4697508192ba4792697c00f0026004449d8343132e23d41ee899f126a346c4a08c2d1a5e23949008937201f0824775c3a7064934be0098011001e24d42ed8d2f1a2b163c6b3893093570f744cf8679006209440098011001e212c42789470ee226ac1ac893101be348a4c7c3dd133e004c008800f11ea19e4309803104a20d6449a8d1b23be08244a090e9185a263a58bc301040e098a1a1c9b3162e14b412880130022003c47a8031006600b41a18701134e34544d5835923e624c44c981d701be348c41388e9233e161c2bc8eeb232d34561ee899f0026004400788f5041219e430980310ece346c8ef83631282251c8f58c2b185a213c4c990e9131f12e48404343931e2c5c1a185fb23b2019c8ce803104a200bc016900f023234521a1c98f162e14b4128803122d247641a1844f0afd45a658b8031201e4164128500f8022003c009825107ba267c47a86790c260354498836323e6264c06f8d23104e24148cf883b0cad348e1ee899f175f08245d7498f8026004400788f5131e0f744cf86791eba30b44a087711356004c00780110722094401883591262224469189b2962f2c5c4c783910026004400788f511ca2c5c4c783dd133e184c3c883dd133e004c008800f1eba407443588111356144c8fc4eb58722253a58bc00f002600444728eb5077e26cc008800f00261e340188251201e0d648f989311326037c58b8969179d2c5e2898b16a01f004400780130f1a0f744cf89351a3624fc5cb8bce9d6b003c0338649201e05ec009801111ca0f744cf88f50cf200c41288eb510e630b45d689410ee226ac1ac91f31262463c4c94eb58026004400788f500620f744cf825101aa082475a835923e624c44c980df24660cb275ac64901aa004491e8eb5049d403e12880d50022024c090923e994317d46334c89920600820dcc51923a504ee27e82fb0ea500c64d980130022003c6448935201e04ec01091cd11ea0f744cf86810ee2251c7278b35037210f4018894d23c224f20dcc033005a121427e91850dfe1c0433389a2806306e44c98511002600440078c89126a04ec01083dd133e1a043b88947166a24fc645825101aa10f44a68569134603d4228834d23b200c209dc13b131e004400780130722322449a83dd133e06e44c9825101aa3284018924d069a0d2c4a08c2d1eba0c9c4c380df047e45a44c14031931e004400780130722403c644893507ba267c0168031077e1db480e894b130e1fac144924185f60fca650d00f002600440078c89126a06e44c98033005a1424242843d089e11444cb891d0a221db46a38ca08277403c019802d00260044007813b127a49048ec8509089e1212920c0130022003c64489350372264c12880d5249a0d344a48c25233d476612883e107be026209dc1b91326004c008800f191224d43b6893f19161444807825101aa04ec21e8569194203d44d1834d069e092c22883e1013104ee2af8993006600bc01684870b2a04ec0a480f503ca26ca650c3dd133e094406a8569172603d465051d38bde159a8cfc2510026004400780f5023220c44985169822a026285cc75d1951403e0098011001e322449a86730ee2251c4278941185a30ac0dc8993201e269c85c86af130d42e633983dd133e004c008800f04121a5448e90e90846420621083dd133e08244be897700460ca446580df2101403e0098011001e322449a86730ee224fc6458947109e250461683dd133e06e44c9825101aa1c8c80788f50d6608241838f5d04c623c410f834b07c20f7c04c871d2489403e39180130022003c64489350ce61dc44a38b3504a20354807891d22d20d2c1ee90b9133d45a6009800f00221c8c807891d128e2cd41ee899f00d200b4018904b04fe42e610f8c511365403e12880d500d200b40189240991326cc008800f002609440dc899301aa403c3bf877d191224c485c834d069e1ac434c8748a173075c06f80130022003c07a8131104a322c0f2919e99133224807d00f1306164c8ec500fa01e265c2f281b91aa6264a807c0130022003c8e989370f8e008412881b913260f744cf80d5217224c406f81d7201e23ac47988291b1a1fac09880f5069a0d3c1df821f07ee314418389a322d2261a807c013001e004485c893103ae06e44c980df23a624dc3e3802107ba267c019802d00260044007860b0c2217642ef84fd11ca14b42c3848b090615e434c843d01ea2474098900f1299474e008800f0026) (ReplayFast.packedGroup 6 0x18c4808861311ea247434e866c95e7003c470854f15d205fc37580410ec601142bf893d13061c8c4d186c7007e024401a88dd111a163c3b489310a1a25044a3893f129230ac6168e4f191630944d9855b090a03440c6806723c60ca42dc82090416239447a85db24921a742b280f9123a11048c987d10e0a408467649b3801e010c022841b08ea18c43368ed89327003c30f87231346153c3b18043011e00fc47087ad071e0b24574821b17aa06644c9855b203a11d414188f49347003c2a788e1200d153e0078041008a153c5b2893c8a9f003c4d98935134600844c18af30ed2252447780910b9614342e188e50082011401f85db0c1607342a791f515eb163c0a549b393662bd449e49b3801e1d8c4d94af5801e2bcc2e6808d0b96076404889a30a1a170c47280210082011401f85db0a9e163424486b111ea0c1c0a5893103ae182c47987eb218e269c4994af38f5e2bcc00789330ec6023402088e10b1a155c2aa8199086601cc0ec80ed07623aec03d88f095e7003c04787af19562bcc3b18091126a2bd42ad86c319bf12fc2554cab857a479a5eac2c30625260e0078043008a19cc33d898295eb2ee45ea4993801e1d8c02180450aae2f546168941158a264c3b54af3801e02343d78af30f52268c57a4bd5871e385a57ac00f0ec6023404887cd0c0a26ce2c18f349347003c0468041008a02444d187a90f5e1f1c1c78933126a269c4d98af30c0a2f5c5ea893095e71d8c2dc8b3d031e05e24d9c933134e23943c685df17f1269e1e691f69347003c4708763011a01040228091006a23744468e490b860a9447289a319be1f1c4998603126a1e342ef857f127a14643b68941127e25244608b9711de166c2cc87bf209a182430581ad095e0f3c0c08afe9347003c04885cb0b8612ac4708e49133f0af4361454f833617442a9854f0905265e15d82a292fb003c4be49938ce6260e336891c92fb1bfc38089d71239222e2fb83d10f850f762f286088683108c2108af284a3003c02180450ce619dc48e80d58e2619aa017c613006200bc04c80d4835315a42708566805f2d544a8802e81ab3fd456c826305622bf204cc2271d06195a033c0fd0ace06a40984031840e00be1008af4805b0824194402381fe04c2009ccab0a8100468778b5a801f003c009801107ba267c1288031005a260c1aa88f504120d6449a86850ee225046168cf311e200bc4d180230682476438e84510ce1008e007801300220f744cf8251006200b44c1835511ea08241ac89350d0a1dc44a08c2d19e623c44d98bdb185600bc4d1888b00ce008c3638f0b12ee035404c49778e3e473a06ac02f1346094401689830026003c008803106b224d41ee899f06aa23d43428771128230b47cc89971366082467988f1129223bc08a817503960734035c5e50c15008e1ee899f0d0a08244be897700260044011800f12ca18cc31b89370c2e185490088cb064a0ca44c983a508462bea033c00f002600441ee899f04a200c4016898306aa23d41048359126a1a143b88941185a33cc478802f134626cc4a3884f17b60354033806b1a460e1c0bd8095022a12ac1a9821f04c60c1c4d387130d7a1b1c36f8965126d348e1c783dd133e004c008800f04a200c4016898306b224d41aa901d11e931be616832493571af424685989117004c008800f04a200c4016898306b224d41ee899f06aa23d410486850ee225046168cf311e234ec06a838711161d924c3c77112822f6c85c879a80d31e643ad863280670eb45e2402d801e004c008802d127604ac01789a3006624dc0348c1723d2003c00980111276261c2c686991fb5261e2c6827c80d3003c0098011005a24ec0958033126e23ac0344343837e0492034c00f0026004449d80d50eca14944cb92011c662392019c02f134600c4019834312ba01a21a1c0130022003c60b906b23d101a64b289b280671e541ee899f04a21b1c36489a70e2600cc34b8c4e80671c4c128806906c61a4c663866904960c443a9846522b500b606f83dd133e004c008800f005a0e8c4718c2d112225044d588f506022c62016c0df07ba267c1a18209174a0d0c018812b04aa0d8c01789a3005a33a44cb402d8d3200cc01684530b0e121a1a1c987135625044a48c25068526ae0098011001e0944018835723d10d0e06f83dd133e25f40118c2d204626ac638402f801e004c0088251006200bc1ab893506aa24c41a1899307ba267c12a8d1b128225246128c2d01be238c8118c7107ba267c4be80231357108c57e87f1009631ba0e9cced0096074c09b48e38746082c19645ed8a32176c2b243438026004400788e3001e004c008834311ca00c4128802f06aa24c41ab8e2312690d0e1ee899f002600440078251006200bc1ab89351a3600440078013240246b449b402f801e004c00889ab1a4624ec29388e507ba267c47a803104a200bc10483591262143c1a189970cf225f44bb8033005a008c0eb85db1a5e17b4924856501f203f421e84411fea46742c688eb090e21343558263060e0082697c00f002600444d58d231276149c4728343132e176c1288031005e0d6471689309a47004c007801104a200c40178359126226ac2878343132e23d406f8d2311a223a40eb91bd2339263e07a8352805f26ac1ee899f002600440078343132e24d468d8947109e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1675e85649683106c31f48cf82a6054405e81288cc7106c65b87968a971b9450f44938926284c4db80ab014a25ec2a58a0f0bca2d04339869d0d2a1da44fb8a17128224fc6158c8b0cc615ac2b388cf087a1d7c28e851b0e0e120c223841b115218d410087d28cc7124c2a58b410ce61da449f8c8b172e25046168c2b01ea284c34e89f7141e029c052866313e6052c068802c8cc703d450985e5141e02ac05280ff01fa03e44fd86631afe120a331c43d0cc611342b28b850eba35941a94d7f8d2a285c34e89f70ce6106c6bf87bb0eb636ea6bfc9b7013625ec384870715b22fbc6dd4b418926152c2f28a0f142626dc05580a9014a026c4bd80650912122c21e840d083610ec3b68941127e30ac5cb8c8b0aca15ac3ae875f0a3a146c07a87bb0f7e1bfc1df82e103622d044f98f4713f62e141a9824313ee1a1431886350d8e08043a987d3142e1c1c56c4b41814e02940a580e72062367a2a5c493142602ac052868f16f21224501843d178614442f285648927157c4db80ab014a026c4bd8d7f0bca446c4a08947127e2e7c59a8b971916152c8ac8a030a22219c2b2843d0882110c5a0848908361aa4350854113ee285c86087010f761f0c3ad81b10925152e507854b051a42bc50f51598c92157c72a86a1086e285c5a087010741446e2af87691aff192405580a5011619cc8e9454b8bca283c68d893f1916251c59a8941185a2e7c615855f0cee184c32480a7014a026c4bd8767223627cc8f0854b22b2155c0688d7f01ea05448f191d90882110c5a0841b1caa18d410489f706aa46f459b89fa9aff346c49f8c8b128230ac33b8613015602a42b58eb716821bfc380841b1afe285a2a5c0a7014a143c7788567168203d42a58af4a2b3184c8ac86350c92157c10489f71caa1abc3e651d999162e5c4db809b12f615942b5865907421d7428e851b05be1c2c62687d7036238da88dca0f1a3624fc6458941173e157c043808b0c0a47848ec812b0112021c04591e722363e7a8f4c05f15fa22fc56c91390a0a183a8f3cd1b1282184c3c68e84a3c3280c28885651c822d028ecca0f0aae346c49f8c8b172e19dc4db809b0112021c4bd808b0a1e14ac29385291de2159c4708f9f01fa03e40ef88091cda0b848c950af8bca1e1c4db809b12f6346c4a0893f1292305c5ed8b9711de39cc4b28c6d1942313436a86d30e1a42bc57f51d38912462c24551cd88261af28dec6770ed6251c59a8c510d5e285a217c6e7085e1af427b8418a0d71a4483551b98d5a46d61ab877c9ff324fc5778337020a03fc19981b10eb6251c59a884f0cae3b7c8c9880504021fbc7fc500d97b62e7c3ae853d162a0384806879e8e930d3c3a4834ca35b0a8436149218fc224828d4c5e50f761594271844696071ad41638b031611467e18e831f127146765ab8c8b074215942b5870b0ebe146c28e91b487432d5c64583a0a33322e44b751958a4a160c2aa5191899e067403949c38a3e270a8c0c8c10f1a16648ab87bf09be06b405882e115b22fbc46b4aeb8f1a177c3b48941127e25247368ca911822e5c477842322ae1efc8268609035a0b84575516987621eaa8afc7ad0f520ecc579515b8d2e09061208668a1df113433650b993f6005c00a80191271424e62e8b7b038e048a846c7bd181a44e416a8ad8a0d71a5c37e504f805600a431b50318cd2199c2268249008940766168bdb173e325c1d38e09162a2f1485c9023201b0ad41a084b9116532d619986ff1969401e29391a919c13f6e070903318e634b27ccc9f3002e006400a89309eff140c1ee4f4b8ec60d2c1a781c502493cf62459195090d3cee0cc80ec9e6b0c1457f4033841600ca793c3fd20193bc604480870116143c29385650bb63e7a007c00f23213bbe007915e97c7003c5f14ee9801e4662772c00f1ddd32960078ca49db3003c8c04e93801e424a724c00f209d38ce00790309c5b003c7bf4e23801e3cf2697c00f1e95023e007808e9a2b003c7934c69801e3cea3f2c00f0fc90236007808c8083003c0204091801e0242021c00f008530a60078f34808b003c02249d7801e275a5a7c00f1c912c2e0078c689613003c7494b05801e3bc2579c00f18512ba60078b0a9367003c5a74073801e01ca4d3c00f1609268e0078ae89327003c5844983936e25ec47ec0df03ae478c09b908d0fe2012a3a5c19d03220e222a7c00f0ec6010c022803f11c2153c36389a315e6244c4d3874b0cda24742c689350cee260c0108d1b128230ac4d9855b090a23f43a687ac9307003c5798913008601143a5866d123a269c2c689350cee153c363803f1326346c4a08c2b136612142648d2e8e97269c2c6800f134e268c2a7876311c21d2c3d684750ab60664574474b934e24d457989130a9e1d2c01089830bb234524d3c00f0a9e2384574800f0a9e1d8c4d18555099a2bcc20d855712261b1c022803f01d6066449887ad1a5e1224339874b0042388c4808b250fd6251c3b489350d6224cc47a8307134e431a711c6730c62404430988f50d3a2472697c00f0a9e02443a6850c95e71b942a74983801e260c0208763008a15fc49e89a30a9e1b1c4708af30a3223942dc85b715d21ad40c689d70ab6155c48e89b31676346a691c78d0bde1eea579c00f0ec601144c189a30a9e1b1c0218af30aaa106c3b689411856) (ReplayFast.packedGroup 6 0x241e044808701160a363de87c31c7e1e342f289ff1f3e281c07bc3171c5d032e4db809b12f627ec1e680f713ee241c3ab8a13051a286c3429163128e24fc4a58e4f172e2bbc3f580cb0f86302c50b85e90bd608941838e8b204220146c089098d9a33b23abc3cd0c2619e411489090cad0a363ab890713f603dc4fb83cd051a1a0c50b8da504fa281c2c9858d0bca27cc50187c301fe25ac6488866851b1d5c7188a17120e27ec1e6828d111e2e5c3e185e51b4a281a146c0f713ee0c1c483861f0eae0a344fd83cd07e60e3c3d786c70e663c34493875b11f6082431949078eae03dc4fb86ff120e25ac60b9163143634fc5098d99142e1a0c6c14d3f8e02285c3e38d3e9b071d5c4fd80f713ee241c4b58c1722c6286c4b887eb12da393c37f861f051a0f344db897b1b32285c1838709248a36041fb83f311f20744678c3a312fd241e30f8757051a27ec0448087011632bc7cf89070eb6326c64a8a070bb239d2483c9071426021c044808b13f632bc7cf86ff19e21d5c6cc8a170c3e0a344fd80f713ee0f34044808707d2056c4ff8d8323761afc3d782a106ee4a3a8ddc0890f4646f47a4c6990cd1360e3d6838f237533c650d80f713ee1a143ab861f051a08248ef8d0f16712bc636f87ae920f27ec3ab80f713ee0f343808229142e34fc3e38a1b15e21db23abc9fb01ee27dc1e680ab0152287c3c3890719e21b243ab8a1699e3021c044808b13f6287c9018f9f120e1e1c07b89f7079a187c9488a1712061fe478686ff1b061afc2548cc51e92326c64a8a070bb233c2786cf0d1d154a464fd8a1f01ee27dc4838787079a02ac05487578eae1d4c3aa86ab0f91241e4838a1e99eb1db44c1ce591281241e07b89f70d8e08241d388cf9bb225923abc6ff0e261ef4509896b0c2619e4114890681ef27ec05580a901ee285c4c186ff19ea286c35687570ea61f1c36388cf143d4a3e3b292778a6a14cc4705203995e3d2664c8964919f0f34467895d12c93a9e05480a5051207bc1434d5585120a1c0f7821a99eb03dc50b89830dfe1d9c3578c78998b021c0308cc500360a840bc4cc58112018c4708177054532be2ef8cc498f302ac05487570ea61b7c3e44b2f8a621d924c1c0f7142e260c50d8bb3019727ec1e68089010e0fa430f808b0f7a3c843e18e3f0eb61e3450f85d90bca27fc7cf828d0dbe281c29685b70b7212a40bb80cb11c20a8435f83850e260e3c50986770ed62ce44a381fd166a33d40fd498381ee285c4fd83cd0b56260c3de8787143e1f1c63f498381ee285c35689fb079a25ac467c87b10de16ac05480a50666233c4c1821f1406281c1418b2f194d260e05480a506662c8c10f89f306b60a1a467c87b10de02a40528333043e0a0c14381fd06b6366c4f940f78e4609544fd83cd0c3e26dc04d897b119e286c3e68ac70d0224fc4a4894b172e2bbc47787eb18c631e40eb898307ea0fdc1c782ff1c6e2b644228caf0e021ca419a8c0b01ee08d45f781e11a5532be4fd83cd1e42287c14687ac98f3286c563893f19162bbc5cb83cd13e635545018c79066a1f0c07a85d90bca421c50385850af131e637f8701142632bc63c8a06995f179464d875d0aca32bc6054d5594362b1c49f8c8b172e355450385e50a2215943e1843d0dfe1c046778a129aab27cc563893f15de2e5c3408089010e022c2c48c79066a39b43e180f51f3e17647534c798dfe1c047668a1293070f342f581d118f1233e6aa88cf130627cc1ad858b24f5260e4678d55140627ec1e689b7013625ec0eb92030bd6260c44988eb07ea0fdc15782ff0c220e947a4498390de20a446382551305480e0eb83cd251e25ac4b7897110f623bc3f590330c1e0fdc2818501240649da947c3cd0112021c0458c950f861e3c3c686ff0e0227fc7cf8a130a5a1a6c33487650cce08f418f845911c1233e6aa8a0313f6281c2f28511119e38f44f94f47992225ac64d48cf86b6164c4674d558b5627ec1e680ab014a01842c686b109121e0421e835b13e63d1c5038525194e35540764f478bca2c8c6ba8f4696671b1c599528d94064a2e2928db0a51305dc67049db8862276a943c2a3250b1c8435f52838f7e4a060d88566a4ff1444654527da436325293dc0a7014a01840a98151017a03c293cc3590f0149de4db809b12f63cd617f8f34a4eb1b441828732977b2ef469c52738dba283a938c68d0ef918963128426a4df0fa40fa838ca4db14cc3b24b1b81be0e9c58d9260a4d71c241ec8f20a4d342341fa526781fa17dc2b3509b89ca426a5fbcc8b172e2fda594c535165149964b58969118e2f6c331853ca4c7316c12c4e758a5a16e42db84a90eca032e0658e75063a23828e8c78b23a1136626c84e50e6149861e68b22a4bf12a42db525d8d222b2292dc30707f1496606f89f2a4af1a1c69e5255989e27da928caef164549360e7860aa48f0ac41f952458d8e1ca43d7838f07e548fe2e18806a47b02ac0528437090948ce0bb838aa4030ebc5e251f9830e44ce8998504a3ef22f428251738d9245ca8facb8f0c6147ce7a283f4a3d705dc2de51e784a60a0a8eccd8f0f79474e28c8f73101146f6761824ca2b30324598511b81a2361a857c4931445233e05380a5010e233a75ec43d198d367e18b8c850eca14ac4704d7f87b21c243e14d658442302a65bcb1713ed)) (q (ReplayFast.packedGroup 6 0x35f66be8956a48b1644901c35b0f01478618f8764a39739f450d51bd83ee1d925e3c21f178d3896712892c80c7018c51151bb86b63a6a6f9c3a71be63822880c58b025141a661b84829fbb163c2ab4f0d85421afa778c75b0c613b568e2876c80d30e9c104918312ba2e3c0344db3973e30ac6d94eb784760d2a73ac6c91c1139761d38bc49cab0fd41fc82d306113736298852f11c136ce76a853c9b3f30b46cd4d838a4a3bc450349218c2e0784319471192421c426b5c0d123f933663868f2105ba36ea63cc5010e0e2e3213ec41b0c61097600e80ec819737ac3de406384ba032c13e8a071b9a16ac0308063194e03b4292910080c709f4503825d00c6187c05580a500ca31e45098701142e161c35591970912103421d4c7984ba09f450380630dfe349213ec55f04ba018c37f80cb18f209f466c86990cd2056c1248d9f13fd31e663c89f30bca354c5014c798196097463c8a1319d70d644dc4cb78bca14442b28ed312c931e612e855f00c602ac052808b0c921c0450b85930d56465c8c5848884fb284c6758e5c84bb097450385e5143609f450986770ed2252447780cb065e018c385870d0e02285c37f8c79128e213c49f8c8b092635ac3058677136e026c4bd81d503ae074471b8805104233b486186530d5e32da6b5c6770ed22524477860b03ae27cc2c78a030a220a362118ca884bb286c13e8a130cee1da44a488ef128230ac309828d13e6075c6c186311fba286c13e8a130cee1da44a587eb051a27cc0eb89411856360c5aa8cff12923094031870d0e161c044db809b12f635ac2f587b9010a20141fb83f510d233b4184818b04b935ae50d827d142619dc3b4894b0fd60a344f981d7128230ac6c18b5519fe25244778e75127e2e5c031870d0e1626dc04d897b1b6635ac6764db384fa284c50d86770ed225244779032998b0224043808b0bb2177c7cf8cc50b71360e50d827d142619dc3b4894911de0a344f981d71cea252c3f5893f172e018c3808a170e1a1c2c37f89b7015602a404d86c715c21d543e487951a3a1b644888d6b9ad6201268ec2b1056e0fe2570c4b70c210a36031827d14261c0450d80cb0232162433b8769128230b46158613014e029404d897b02960544068835511c627dc10491df21d20cb425c83a5074e401213eca1b00c61bfc065827d0ed2251c427828d0e12285c63c869713ee0824741428d851a281c50d8d1d0196018c37f827d0ed224fc5cb8089010e022c6c18db30f7e17642ef8f9f0a5a2b826d9ce310195366615783089b070a345038a1b01960f1c4ff928d07a2018c06586ff04fa1da44a3884f1b06032c03186ff04fa1da44a3884f12822e7c4db809b12f6114c622841d0ce21a7450b821f13ee1c1c58b82012121360e2298c45083a19c434e8a17043e472c4fb4d1d851a281c68e8a1a9ad7032c1eb8db29a3b032c03186ff04fa1da44a587eb128e213c4a08b9f136e026c4bd8453188a10742c085890ce21a7450b8a0313e6087c4fb87070e120c1c8638b1704c60f44834428d943617941468a171ace124c2f280cb00c61bfc13e8769129223bc49f8c8b128e213c04d897b13e6163c501851120663dfc2b2843d0cce19c434e821f13ee0c1c58b826715972bf43fcc7f100910a3603186ff0d2a31e213ec6730d0a4952031c0cb051a19cc0318a1b0d0a19dc34089f71426285c3898c4e80c7032c1468acb140e17940318cd913ee360c3418a171a3a280c3fc858d0f7609f44b48a1f17b6366268ec0cb051a2b2c50380631a3a0d644f98d438bca354a68ec5e51376280c4dc8d6a80c7032c14686730c3e018c68e4acb8ce6187c0318acb1436350c68eca130cf227dc1ab8d1d1d4e086a6a1cacb1b4a286a565c6730d0a19dc4fb8acb142534666e68061062e0c6c4ff80ed078e419c6538a02851b032c14683bf078e27fc18b8d4314361da44a38b35127e2e5c68c8db0998b12a46624dbb8c26195a68cc089010e022c6dd8089010e022c2f28eb70f7639b407a875b1f3e0d4c93b821f1d0e34626a1c28d078e27fc0658317077e0cbc30f8d4314061d94786896b12de32444778e550bca079407a834d06b235aa786c3170eca0224043808b1e1a36ee5038e310a5a36ea786c3170112021c031808b0bca31b43dd8a1f0f1a3e7c93b82a1071a16d43618b4d0dbe1c8466c82491cd708740fd4e55940e3d9c0eb8e749a87032c9458d429b773e7c6b6c5df0f75350e06583170eca0c5c04385270a5614a46a188e1071a07d41a5835306b204923fcc089010e022c3c687650a4e3e7a146c7f91426184c1468a1b1cd6281c2f287c312d623ec4638c911b1a195421e8a071426184c05580a51ada280c2c68e5509061ac420d8dbb13ed35b62f285391ada4782735c28d1436032c197855f1ece075c735896f12e223bc3f58e751b62440c4ff4e758112021c045852d18763e7a718c089010e022c3c78e309cd70224043808b0f7a38fc718c78d13fe03dc7cf428d81960224043808b05191fe60658089010e022c3fc89f719b2286c146c769127e2e5c1464907997a3c823fcc0cb120e25ac4b48c1717b6458c50d87f9143e36664b286c9142e1a4c73547f98c3e032c483896b182e458c50d89710fd625b472786490ff236641c78e311f92285a6ccc7ad0f5e1f1c3638e8b142d360e18b815b13fd) (ReplayFast.packedGroup 6 0x323e0e28b4698e308247ec4c3f85ea021a5f9cd851459021e030808696f3460c5244a178646285a511c75f1f05287e12a807a93c70c6c4f145d380c2063403945cf8b9e01bc2e94a1b8a323e1a50bc0272019284e3c78bf2806300a4018434180520d0225dc67f0975283e01e9192940f1b7486b4a038f1643ca24cc03b1fe910be24c842e93ff26847ff49fb86ca3d624fbc6832261254633c895093e7100c7bb49cf88123e124dbc4f91e71265e33c90f88e371c6c8ad49798f1a4572470c03d22d920ae3c78f2a900f1e3c74445ab85da40e22b9c1f91955152e0f88996892703148b7434389e21b120a5c061002e005400c891c8157332405340a9818a0d0a053c061002a006400b89d6814b29341218aae8117039c067408980c230fa043c0171c6501965428abf03ca2a4a030c0611445018e10b864480c3018c50780610d4a286c3508a170d1e284c354808b01122b142a5893f172e056c38087cd0e4227fc4e78a1f0f52124c4154061814e019450f808b0112021c0318a0f015602940308a1b0b5639f494c8a0313e6037c51180a9140e161c6d28d191c5e38c42458a131f3e106c69f85df18e23efa054c063141e018450d8e7d1406029c94c89f31a86288a04dc307185a052a030d2731c22019450f8063141e018450b89b70c7e106c3b68941173e30b44708d39105501860548bc51c221d9c0538063141e01841c7839113fe0c5c3b285730136006c10881f103de04ac06683631c5e3d2a04dc0a7072227fc18b838f1c2201842b981f10136387c0664573814e0e444ff831700ca287c3b2838f00c6283c93b880716b9026e3b689471c9e019450f83a3074a0e3c3918e110152018c507821113ee026c3638fd48297224458c40a980c6369c50740a793f6286c053876d12822e7c0a58a030152162450391230ae523860318a0f03fa18f4698457393f6286c053876d0296280c0548589140e305c0318a0f0c7e1b1c4bc414b93f6286c3b6893f191625046168065143e018c5078437247a48fc321843d03fa360c85d8328815327ec4f98a1b0eda25046168063141e037c6cd81fd0c86106c63840a793f6286c05580a50912029c22990af140d029e4fd8063141e2de405580a50916106c647808b0112286c3b68941185a10ac24480a9014e01848c58dcd06c215cc0a580d101e20ca400d81fd23cd15ce089857311c24a4c3b24c8f9436280c3b6894106be31c493d925893f727ec0318a0f1b4e323a6cfc131198b20b44664c8f991e018c5078e7d1406029c052886f10f60ca46cd80d113e6164c0a580f51cee0cd2647c063141e39f450188eb191e27cc06f81d71b3e3f6430588270a1e14442ec8131140e03d48444c8f80c6283c73e8a0300ca287c05580a50b2649ec245848906b6106c21e89f7198a284c6d28a070a2234e46478a22998b018c5078e45142e0c1c33e822904c621245118aef181501960318a0f00ca0e9c3638cc50c8218fc50181fd08360c94439886f175a25743cd875d0a7949ce501854b19893a9e3ad87ba9b4f07f46d34dcd80c6283c35480a9014a02241438ea704a533160318c5f141d273e0328c6d0f0e1b1c503882b0f761afc35e8cc505423732249c063141e124c23a854b139d483e1e98332931f263c2b44b41968234e28e5d22512d146ae1e68b209a6334c419251a3871e2ce2880c31d0ec93f563d787ab0b561f32680c1d11a013d9e62183dc9c23018c5078da78c82152e031854b141d351600d80ec936f018c939454b8d8e01942a5497980ca287c4a08b9f136e285c69c841b124e25e40328a1f00c6283c4fb8687060e1ccc37286ff00c6273c5074acb92aa1afa4dbc941173e34e420d8063141e1bbc4bdc6a10c7d026e4a3884f12822e7c04d897b0d0e0c1c47c826909ba2b2a4bcc941173e34e420d8063141e1b940318a0f0d5218fa3cec7871935019603288c702510196032812992ba3822032ced5143601948e58a0310de32443ce8a0719d234b469c89f301a2106c4bc8765140e280c05380a50a6a04a40a480f503ca288a094c063141e029c052808706b204a41d3814b064a1de47ea4979940e018c50780a7014a0224043808b1f3e492407a814902960d6c3bc8feb0a6e1d923cec0652396280c3ce8e1115f11e762af887b10de3b5450d91cb014e02944f98f670b1649ec1ad89f7074e0c9c068814b01ea0cdc1148da680cb019450d876d12822f6c4b28a2289ff1e2c8d543318f160e749074065a396280c03280c1063e031c4ff878b073a1e744ae886f066233944f94331814e02948d1413f872e25e2032c06513e6472c6c28a0280cb38244ae88c710de472c03080f1252a35144fb8a0300ca1e542eb8063141e029c052929922020e9c70488cb20460c9419381ff01b204fc0a5858b0ef2281c8918642827f258447789fb136e026c043897b01ea04fc094833107920f2c1e089ff063a23841fd87d30fa22b6467684ff0c121d8c0448087011617642ee85771f3e104c2db510180c203c405380a5010e440294cc063141e4a5e1ac82a8a52b4a540318a0f0d4e472c50183a715c62574437929706b636144f95297815202947528288a20349ec8808148a52b1e1c51151cb80c6283c76a91caa527018c50780a9014a08440fb8282a5231a9c922528f879a2d4464a528d95ae1db292ac5e918cd))) (q (q (ReplayFast.packedGroup 6 0x1ea2998c3b300e542d661090b4a65f1b1c3cb4add95ba0cca644cc8912254cb603984a118d14cae0e281bf07194ca62e28ca6a64f19dc5bf8dbaa4bf14cc92f52f9802e4be2992c6c91a553fe61148947166a36ec271893f15de3fe419b83331dbe11140d88b6aa093170c8244f879f0e0fda991c6910cd14ba622992e8a6430bcc126531f88a6331a98ec11106c54c6e02f89170db54c6618d83190a9d4c5e34791e6a62b0c64046531382ea052a988c3a507f104c60688327188204c2987c559137e03b2986c69d089a2b22985d0671465045608a8350a6131164022530788b6397c1ef83e1014d4bee97a92faa60b30fc33653038d2219b2980cdb712814bfe22c8670a5fb31742c084eb18c94bee0e484f905ee4be600a801912654bde0e392f0a5eb13e40e482f7002d4bce298852f12654bc638f871d1c614bbe254923ea5db006400a801712793d8640289df8fde012a160c3971ec2277c4484285850e0a141608312a5d72f6c75c52e98d3a19aa973c1f703e60a0a6dec243069d2ede2f28787176e1e6c3b6893f12922e5c4778dbd18994b9665391950332133403952e1a5c216e2971c52719c24b862db816f094201ca85dc3a71e060fcc192923504ae08d485d820c9c7321ec41b86191c714b7e299853512394b7661a8324a5b70d641ab804ea5b3160c7214eed87623bb296bc6b10b1a0d5c3c04f4b9e9608ec02152d58422190a4efcbdb13bd4b4e25f86c29fe30c1c863429d853a005a610c5250a4e2a246108a690f223fc454a4ccd878e3332968c7af259f0ecc966c3b100e54b2e3d687a907662f8a964c3cd14ad4b165a686bf13260b2426186fc9843308449f8b970a4a2a542938a890f1a14ac294893d0ec63d545e787bb077e1bfc6974b0196020cca69dc6c91d713086292876b0ce64b145468c210cd234ec5458ac70e262a3a69dc76b0ce614949628a8d184214a469d852b127a1d8c21b89c70c8607c41088385071a290c0c789cb16162a3a610c525258a2a34339852b0a5224f40f7823d14861a146108a8a9a770efc292876b258a2a34339852b0a5224f42938a890ec619a433686ff168e070454a878d0f7a25ac43792c703fa07c469d838aa58f0a840fd52c58ce614942958529127a19fc33b8a43151608446104ce38f7a30346715247856e491a156c2b305594b0e0bd807303820ec414a8384a583268c3d749df8b2e277c3cd52bf81ce3f728c8caa90d0a293a030c0612321457e030915e801f01840074be380c22f8a774c0611dd13b960308ee4994b01846524e9380c23a4a7b6c0611ed939260308e489c5b01847164e2380c2388a697c0611a5d31a60308c68802f018400b401580c2005200cc06100312d3e0308b4e961701845854e5f80c2397a584c06116112c160308b0495e701845794ae980c22ba24d9c0611365013e030804e968f01845a3407380c201ca4d3c061134d268e03089a2932701844c94f958a223e5295ec5150a2e2b7295dc325065218d40c584b90ff94ae633b820b16aa0adc19252b7953e202455f52b580c2021c00a8019002e011433552b38c2619dc3184d7b86aa35ea958c0610b8a17040394beb97d62b12957c2c504354ab61aa8fe6a1bf018400c90dea5570f3455c52a98a62048a953d0ad1e8a4742899c609206644ca952c0610d3212142408593009d4a8e03089a30d7d1276030853300e62ba424e85b6a54301841d983b106ea01cc57484a10b754396030801921c9323e030834f0cda323c334529f8322391294ec0bd02453bce0e48ef297132e2487443eb845219e430982090c6a23dc4808aef10a621d4199826307d60c926c7c7c31b1e36ea94dc3cd0f854a6694985350a6624dc3c38932a52b1d742f28e3ca52749ec55f8789154149ee3c3878d153d49de55b8787157149ce3ad92598d0234aa91fc6c30d7a0bc4151507f860a41fa91ec061002e005400c88f0a40b205440f51e780c210dc85a863f0c8626fc26782c700e5469627784130955464e34e8b6ca2df047c1a9516d84223d028aec01d02492bae33b8e6d0a261c045754e45837e39128adc5bf22630e04361512385ee0bbc35f50d78392435a87cc68b0cd143ce3478668a1af07042dc50bb908220f2857c3ab0f3d422667691d5100940e62cf8599035e4812806c1c5019d3ffe2f285110f0e25ac4b4896f118e32445ed88ef1a7234b42b289650f360f74211818b08861b54899427b80c209ec0274ff586b63c1a6f3c7871bcd35f63c38d7d12c93f56893860a9f0f07444bf4f859c7e32648e84f83849619a27bbc8d712d21f12581c061095212840b7817700e62c0c0474f5997b6474279ccb9711321efc3dd859905c2137c6714f2b8bb61822777cc590f2d3a265368209147d39f603685d69cef29c43648a6c9c8b03140bc4e3387823d82718c061002a3bba708c6131c212c363098b0c9c3f36145194e118caa19e433a8a4a9b9b139c25e850c9b4f0ee42df85b70322132c2eb4da5839a3aea6c1c1d719862be269fc23f069523160ec81db032601340a7476183320ef20f6c5110c2646943b088d7118a110c220887511a20f041e483cb10ce38dc0428105166e1f5c42e820303da0c92698c357071a07d412748c58a2223143b084430882220471c4d1980c2005c00c8015126d33262438489098a10ea655d0671471) (ReplayFast.packedGroup 6 0x1b247788dfca7b7381c538531586364c529eccde3083619cc9b4d36926b6056c4a08e7714da3a246158636a7af296c4818a5ea7ab2a044818a7ea7a7149c63f83b91e4949460ad925127a30f3452953cf90360da29e6c39d06d94f2e2bd80bd18514f1e14e86bea7830a5c3614de38d5e4f1a0b9d1190942024c0b98ce1038e033c9e08de282e705a40b993c100e54c761a9834b263a01029e3c695278d4f262f28ddca78f106c339815b14e629b451f8e8914de1dac9e2cb3b21d14ef62db93bd0b794f0e2dc93970ba602fc9e0d03b01194efe1e98a54a77b070c9ab4dab972e36aa9ddc5fb0bfa15ec4f18e31203630a29dcca7507a6298a9dbc3c714d94bee1e38a7487c7170c668433b87c64bec19d43758bb216fa19dc375067618ec869433b8676132c1ba86ab07c610ec958869922b50dd61f1837525f7103c29986c322462b441c085bf03924bea483c2990d850dd619d8375120e1abc1f1869d22b64ac270ccaab1572386455f53b58f0e37f2483c375086e241a9d9c76527630c7c18e8c28920f0f8c1ba89072752149c359897707d21d9418f831d01194ea62938db0920f0cec1ba83e3275218ec9588527120d4ea619d83752562149c1f18765120e4e9e18e8218920f0a643b286bf0e8a241a9bcca9314c62c8c51c437586760f8c668868f0d420dd28add12305321afc36184a70e410dd61ba85350b52448c8d686bd01221c821bad12327560dd4253915aa5a70e042df4375a2460dd2788c1c51c6126de57483b11d25241e1be837105950f8e19d92d30c76448c48390d307c5241e00f8907136e072400c43e3a5a60cec20d867308ea0f8c29385a327510f8e19d847522464e9c95883e303921f9478884f926f218129d3c33b08ea4b4c891841b0ce6118434786a90d424e9c9d5c5a50d7a13e439043e3a5a60cec9d5855307c54ebe6368a68a75b056c91e53ab883619cc23a93a988c21aa49d3cf0926e1241e2998906a74b49fc49d4907803a12a448353a199ca28ea9cfc15b14ed4e765438d8314754e66542851115254e46533807b150d4dc650f815b14ce4d3c654535f83f6023a97dc4f900314b4e19d92d30b4a4d7c9cf52d386764b4c293855308520f8e1f192fb22460f9a788c2971e22005a928c15b26d229a45298a2924a224fa97dcdc9038a0704046831b019d4b4e1dc8cd1003a14cc48352bf94c62ac455d9013149d2f7e1cb8bde920f241c2df513191fe2c945d689471e271da45418d391521241e0c881c102f10cee789833b1e9a241a1bac72106ea1afa7a6cb5d07620ecc1b992d300e5241e19d91231e263d341df8673120e07249c686a5085624cc49b87872721241e19d91230c763c4c7a683bf0ce6497c594939d012224cc49b90d30d1e1a8486f814b00421c04483437586fa1d9219dcf132262149c95f87af07620ecc1ba833b00e54afe89893711e264bec95f938d1e9a0efc339842912260244499893727321aac34c80211206052a9ccc933126e1e1c04885d927314afe97d913126e2149c7898f4d012e0f7c9d0847508c24afc2ab929d16ca181299ed33d157149f63c3927ca5f744c47898ce106fe31f2898cf131e9a0efc1dc935d23d644c49d086bd25f613e400c93a50d860dcc3d753a58bb219cc04889370f0e4e3c9d1c6ab0d321c829d0c2f715a2023a898d1310b754e4e00a93909e273c4c21b93929e27448c789939f83920f9a9cdc52d26f13c4e9c991231e9a106c339925f08ea1184352939d1e2601042be939a9e2714d47898014a73b070404685350b714e6e49d893524fe24f29c9d1231e9a4e4c9b883e6a73336e486f53978a4e16e49ab84750aad4e565598ab922a22b1299bcaa7157a2aec99b8aaea7270ee49ae935f27264dd44db85b6a7270ee400c843b00e248fa9c8c9330bb236e449a538f926a36e4499538d802a13c48f5c53523d542ee91890baa7171dac55e53898afe15dc2c58492943f29cc55e8a1f14994e069c08a74a70f2afc5588abb270b2e6c55b538394de1c045385381943e293a9bfc36b14e54df603d8a68a6f7300c4c04987874e261a9bcc5fb00320054614520d8d3648329bbc01500414dd6299853501214d5e05f9356a6e714cc29a808ea66f240c55a4f4da66e3d349b89123002d4dc60e481c119c14d863e5877e9e9b4cdc7a693610c764dbc15086bf0d1e1a84390536f863a0bcc9b6c29b03f54dae8b18a509e9b4cdc2308475083619cc9b0868f0d521a943509123002e07248918017038207142be85b90a1e3d329b4c15b0ed629ca7a6c3bf0f9a1ea49a4936726ca25ac4b88c170fd61dc455a8a4d14e62aec1838f4ca6cf3c6c3c78a74a6cb1efc3de933b0e024cfa9b1ca7314ce438c5145361a66e0ee49ae801726bf0bdc35e535d839207042dd5359a6b24d6e0ad8a74a6b3056c53b8a6d14de240c5385357831a05e2911c4f12445004e009876881e3053c0a8819301e14d565378d6114654d4e538906714694d465408511151d4cde99b8095012e0f9a9a7ca690a22299a9a6c475269711842bb5349957a32a454353478ed22aba5dbcbb715614d1655e8a51155608245c84de38622378a5dbcaaf176e2a329a1cabf0bca2a4a9a0c5e515154cfe2f28a8ca67b2944555918715654cee55c85e5151d4ce654a8d39150d4cde25391aca66b179454853338f9a)) (q (ReplayFast.packedGroup 6 0xc7c1bb808f250950be2ec93970b6650bc1c353e38d424f8aa18d1eb286e1af29f1d3e316ba00c4917863b0bb22eac149833b0ce64e5c2d98e1b28614f8e31d803105260cec339837b097e16cc70d92cf0bb21d949d3c31f06ee24d44998937286a1afa1bdc37b0b794d7e967922f272e16cca198e1b863a386a3a2c1c7019d18ee5d5803105260cec20d8b290b6e16e4970943b094e05d414c863b0e8a1abc9af8385063a24d404793a6a6bf0a640ba8b29167a0b149af53a7829600849f18b3b15891d1631d829300624b8414c85b902ea16dc2538bab0676106c33986b3287a0e1435f93a70e8a0b2aa1ecb29167a0b149e28d2f1e82005a9e2c9351226247447a877104124f1231dc6a9052600c497082990d7e18eca1e82cb0e8a0bac18a543d852600c4a16cb3d0ec909e611d834b04f207ea5d5c29306763c2c4bb869517560c741508017203305d41c64baba85a00c41498673203250ec2ec869d0836478449a8021126623d4489897d04121dac6ee89410eb62eaaa1dc03105264b84a1cc3b10f5d406634e9018a86f24d44998937286b1bfca115019a85a0a4c018841b0ce650cc5949018a85b00c414991010d164ccc01882930d1619cca1694338bb250c293ec5d9271a4be485c8d1924fa4392a18c765285f0c7c49a8021126624dc4be9422a85b00c4149867316524b840228935008224cc49b82990ed61afc49f86ff172e15fc636893ca85313d427c8670a84f0c749b68247002d11e614a81fa80630a4c19d841b0ec6149c29a80310d3211e41dc86b1235a3cbc02180411226024404692df11ea0d4c1f590b8a7a72aac52883eb14c911e6352803188f200c49e994288063509c2938479087612b41dc85350526106c3398031285150ae1048a4ea853509c2938479077214d4a0d8292a84f1a5499984790a4e1a7434a83b90a6a0a4c20d8673235a406649a8913126e008447a87690d9240644a0447988ea11e2a12d2ab14bd367e1e68a5c926303fc6cf42398ec608e223cc5270d5211e429a87630a1e0cec20d8673284a24d449d804300820d4c00980df12620d7c078542585260cec8d687630b6a386a9eacc291a2908e600b823926d900c635791ad126a24ec47a891d011e244c01a88dd126e024404686130ed24f544a08b910eba145428b8b9f17b600c42a2818b0f354f9649a808f012202349f2536da6da005aa11c7871bb9506e8d68091272f1af4797872087c716ec1bdc37b0d850a4e19d841b05264fe4a0d83e30f521ebc3b987750f8e32fc230843b0a4e3f0c3588699277a06649cb84f100e6508c0ad8a6d147e29bc1f58a52a8474eec794860520764c540e38748a8430794546541b85261a6414986ab2835180604b8600a83f149c9de8556a83b023c048808d1911506e14986b127f24d62a0ccab115522adc5278a63282f1c043ab5415920629b24a9c953157d504e14e8748a7f74fec528541192d63cb2a07ca5f217a28f2a06c7010cb537c6797922f1be1254e53b8ab3157229444a98a64a8170f0452e54098a2221da9fdc6c91d694fe63528292930f0d641a642938ce60a4c9fc8475130e1a3c35486a1143e170c20d9371273e14b49fa939102b628fc537870119521d7c9fd876506320c6c61454078e022aeca02ca731c0e326471f54038e0238faa00cf1b0f360e5c8f28a76a7ff08a46b753fd950a49fc54953fb8976294a98cd3190ec94fe614989870f521a843e653f7810e38c41a84e6394ee398c55f53c98a6a4f229fac07b14e1031606280409f533ea453b4bcb8a5a2f2a9a4d07126914fce1e38a6ea7e3071c9f85335a66a2af29f8c1bf0b7541c68388a86a7df0a8c3dd53af9c7e4ebc53a53ed833e01ca9f5ce3f27a21ef29f4c0eb0aad48be253922ea7cf1794534523da47a416c97c49878526106c33984370d524e449ad8987143d4d7e35f8c3f26be1c829e4c76306a6021c9e48042a7b71cdc1588730a4b728ac7f08a4086db496c52442d986da0b641b553cd8f164f329eccd3914d14f5686f8017195224ea9e4c763048a0d4a79fc3c114a9378e0538f3f13ad0a4e14983e31bc64cca9e1c23126d3041450751518a2238f2668d1510ee10a7605e80408527378c20d82930a4e14d4668843b077201bc03886bd0d863cbc91f829d012a1c84339869d26d10a760bc829d09f216ea7e3ca7d27aa2a12797c6bd05e21b0a149cde3083619cc9ec869d27b60a4c2fe9337278617643b48941127e30ac5ed8b971c32416c73b89648527378c9ec869d083619cc9e48de327b21a749ed8293266d0a8e151870114be20ac53842a394de20ac52e42938d3a17ec644847508c20a8c219841b0ce63cbc2ab92b10b4a0a4c3614f2f8bf632247e38f2e991300546444fc78bb20a4c35f86ff0ed6250461592871c332aac7e38e18a50f4d9c6ee4c899a32052c00b8c8925f13cbe03980eb01d23cbc047876506324a742bd4f2f802e4a1a151ccd108760ee403780710b7a44647228f2f003615ec79486050d82025c15153e5971e4f8e00a8d190296005c48980210d924aca9f0ca93150a2f9c51c53db9bc64f6434e8da708c211d420d86731c864f2699b93db278729d455b8a9315622afc3c7870127914e5e2db84a70aae4e5c9e193df81261c829edc769128230ac5ed93daa7bb1e7c3cd878b1ced4f6e9ed8e0714da) (ReplayFast.packedGroup 6 0x3ba4374816f271e0c5c07b86a9176e4a641c79347155e2ad455e8abb238e29329a3c77112822f6c9a3879f157d4d1e4a38e4f12822f6c7688ab1149e2adc18387010e652ede0b7819d070e0efc5db8771268e2ad455e8abb149a0e9c8e34bb792822f6c9b8893f172e25045ed8965176e2adc9a187010f854a661c593a50d72176494c538f8b5e4b3436386a9271e1b1c339876b12822f6c9b8896514c60f3495f538f955e2ad455e8abb0e022af43c3847119394a668f585bd0ec614cc1c5838705420efc94c938ea74b4b842dd876327471ae41c55393a71a49dc3c38ab114c61c0494d538d8f7e1eeca1287011b3d4dc67048abea59b1b742d7447188e22af2919d2b119c1468e9c68b2889470dfc25185be8b5f00c42d78645136e3b0c966837715d22d741d98073094247aca0d4377858a456c1bb8b5c9d871a8c3a18aca936f26dc3d44d4987c20f7c00b4745863e48ca2d7c0310ce61a848d18d490e8a4b3449985351d86488c2d7912303924be2966c53324f935266a492230b5e448c0e48ec6a3470c748d682a1233e128425386bf042601cc390816f2246386a6a4cd490a6614d449a4d49a4fa3b0c49a47458d4219cc6a49223272e12a42d783bf2246072400b8d190f0e4e4a2d7d223272e12a42d985af0b4a128470d8745285d352635080310ce635244a391a3166a1d6c93b878715621c0432b821f259a14cc29a929928360a8425385b526e14b3693e8ec3283624dc25084a7063a0a8496681faa3471a84018893f172e19148d1927d1d8639a449b941b15622adc150821309421c0497080730f7a0efc3a551a38a6614d4a0d84a70b6a468c15093719c361afc8918720a34714cc29a941b0b6a1d8c0fe8673123a008438087bd077e468c1c352cd84261afc97080730e42448c3a54ec3863e05dc7928b290b7e456c89184a1094e01cc7618014a4fb12a420c86bd09ee4e5a8cfd1ad054207ec25386bf05ea1c8264ecc9d0f79437e22584189e4b05dc5949189070e16fc958819d0982175a56fcadf01213b0e0e28ec29d8f005486f4ec38336033a73ec317233d391638b91ce9797448c76345a3894e1c5435e43ad875a1e6a2a6d189256107fe0ff8223100511d60388e7c85cf3b0c173433b858a0ef2018c43b0d3200c2149c533003205d42df4031887600c419d85c30d3a11d4149840d0b9214cc2d1840f0b7e391400e81791796106c339937088eb00c419d85c315d211d49d1433b8b4611d419d82930a6611862148da6867700c423085a3067619cc79285270a9a4ac42bb927d081e4b3293ecf250062241c9584f25a74a11d6347843ba4fa11d41dc8031099610ec29985a3274e16fc2e4801d278a05e404a939724fa11d41dc8031099610ec9d38ae915ee0af479253c5a4fa11d41dc8031274e241c57443eb955e29341f58aa6a74b00c426593a4a74f00c4265927d08ea4e9621d85330b46369a9d1c3b9120d0b9e173824e88eb11d421593f8a6bf0f1c7d4534ba80a2af223ac6a524fa168c01884cb0676106c339935f00e605bc0ce874b070e1d8c18e831f0b7e12a4253829f08ea30a4046934aa6bf1a84018833b08560dda9a5d0df002e4e949765285948208a452a527d8b4600c494285c50a4e49f4149801d081e16fc0bc8095272d49f6018928506764ac493e829915ed4a163559284a4fb4ac41bbc907053216b4253927d23120ddc1c452858062153429385a326964a129a4c045008215f2942c42900620cec3399284a59b0a64966528585264a14966c5c325621b0c2d6927d23120e2418f93a7127a1794499528585324ac22d1c5a30062169494292cd0bf61a649cb4e5198e634e2476ce5111d94b3694285a30062180434c93aaa50b1aac2d142e785da0b9a91fc1d115b10fae1f58a609e27460c4ae45a38b46007c01885a50996106c3398ad115ee488c79786ff1cf24a14789923f00da0af42eb8f25272e1a7420d93709e4b3c943d54f138bb20a645749349259a1e1c3dd896b118e305c78952cda7fa2aea942c4290b4549f618e82950719168e018833b052611d42d285a3083619cc9e2927d063e1b0c49a8c29053224f495893a4a4fb168c3b24e798bf617f400c40318062103c0b94bab8412290231dc7af085a4b32173c2e7059511c61e68a6086f7325452d42f9847e0be20b9c533223248bc7978018806300c4149863b285a11c431d829300620dec19d8293278a05cc01884f10d320ddc3b2463b82e600c4149833b1d5a1ebc31d8b2925c2023c048829927461afa31dc47106760a4c7568173006218ec5d585bd1cf21b0a5d5c5b3070e1a6418f941c8c7711c419d82931d5a05cc018868d0d4e48bc6d88df10b660e1c1c4831f053e023493e44718d5605ce5d5803105260cec339863b02e611c41bd84bf26bd11c65d58173006248bc9cb8bab27c605cc19d82930c764f1420d86730b661ebc1c3831f27c905ce357928506760a4c31d93c527c62eac018867308e205ca9e2d1ad0b66386a0b9c41b06f612fc1dc92cf06f616cc2ec93a7071a0a6414f86bb00e606649e2817327194a16149833b1d5a1abc9424ead863a3ab2942cbab27c618ec149833b0ce61ebc2ec841b286216cc1c3831f27891d161bd85b31c3648bc2ec8377071a0a6414f807303324a143a2938ca50b24d448e8021126624dc380942286ef)))) (q (q (q (ReplayFast.packedGroup 6 0x26745068a7d0ed224fc5cb89510eb61d743c78a6d20b22bc69678af0a0b31da44a488ef128e2cd44a08b9f1952182425a90591d0525463df83bf06f624749db49118e4619cc4888a410ed2250449f894918562e7c5cb88ef12a21d747b591f8a1cb005487251f98ed225244778941185a30ac4fa89c1130a1e5439190332572200448a86d925662d54247834092a327d44e086130f76319c386895092231e543918673122228044c88bab2123184c8ef9163128230ac6168325119643a41d284b92009416638584d70ca93a0e574853f0c16182415291f89223184c8b18941128e25246158b3511de31849f28fa512212d6636f84a10a16171c26849518c16182489c88051176141421184b70c61244630987950e46244248ec31711eb095c77693308447062425d87230ce6088c4ce8a0d13b22aa43c38769128224fc4a48c171ce62f6c5cb88ef12ca1e6c3dd8c670c120adc38684b723d1088e0c48223149e19cc4fa89c1130a1e1c3b58ddd128224fc385870d17b62e5ca1982010f7d0bf645d85048447184c0c487230ce6458c4a08947127e25246158bdb166a2e5c4778c6127ca50bc7d28223150a1e1ca19940518ce1efc1e88ad9100a22ec9974223a2c6251c59a861327ca25046158c610e46088c3c389108447458c3918613128e2cd49f289411856318411189971221095e1c3838502de50b2111c947166a50bc30993e5128230ac630893f172e319c3df891104032f6ca028b5883131c8c33985d9271e06241118a4914fe4cfc3b4852d128e24fc4a5884f172e1fac17e8a6f0f1e17ac4d089dd1422176412b8e3f0402338c1038e8285fb1b7c9f1829907622bdc3a2891d063a168c5e593130715095e1df93f320b2367a100c5eb19c61ef417e8e8305be3604863820104ce01243f787f120060a3457e42238bb2088c2f28a430a5a095c03d8a3e84af1b7c9f1829907622bdc3a288f5063a168c5e5838b02ea4392111c6730ed619cc11185e514f214b450087950bb21c8c84892cd12a2095a848c3bf078e0f345338a5520b30c5c77693e292a3179453c86130bb2228482c8a2b0b124a1a450c94911de250461581d715c2184425a92b284af17ac4a38b35285e184c9f285e915b2236c4508941185631844a587eb0db22bf49598b5503aa10941fe86550cb21ee412b83f68447252447794350ce6088c4a08c2b12a2184c4a38b3527ca31844a587eb109e2e7c95d9246844719cc1114189a71e1c8c3399091142227744d08a4914fe2ac43c387691282251c49f8949173e2f6c4278b9711de25942f485eb0f361b4c36a8189287a3a0c79082d305ba098aa1ec2010c5e1514654818b1a1506264ee8a11100a06244ff5091a71e19cc848943b930a27044fa8a4f0ed250de4a08947127e2f6ca028b35172e259466c86d5286150ce36a83a91da14246339876921224e3a82cc5d914aa28ac2f2905914f1062645d81890a0a1842111c947166a50bc30993e5128230ac6308b9f0bca17a42f5926b044638da848c673128e2cd4a17861327ca25046158c6112961fac49f8b97109e2e7ca198a1d150a17a484892bb0f664b3481e926aa86725244779433286b028c04f8610a86725046158997280a19cc4a38b35285e184c9f28c6117b650c63c385e90bd62b647708afca85f089c3868dbaa59b252c3f5894118564b32a16c29900e5508e4a08bdb1dc150165ed93fd8da625929f2c03d007619629c7c5d909764e3c9a0852d27ca4fe60ad8a6ca7cb1b7c9f1829907622bdc3a28913063a3ab42d18e450716070400b53e395d24b829e2c70d274f0f3c3de53a5894213429c7caa926fb19cc9b8c769268f305c840422396d2088a6ced1390c1d10ee339841b1b3a10ea997cafd0a0a07543064b599dc22d62848c5eb0bd2179495d87bd0e1a38dc5b4822321224b369238950a57717ac2f487b9079e40f49358e3712a2081c15882b70fe609a458c8048a50f24fc5778947166a08a432c8339087a03d42be526b8bd64242111c00b0446111432c520188461b4c318514b83aa1842895c6d9122a4024400491184121dac4a08c2b0c6a477c25c8947166a213c04c894b0fd630b4895870b12220f4492386d9122a408c4004911900a244495c86d8a25708243b58941185618d42108947166a30b48ef903d11964aec8a58328a01303841d2832c976f1c2c8044b338b023c2242dc11f089601122d7c85b19e512ee5db84bb0dca19142d786e516660b1457493329d872ba43d74e639c7e299a599c7cd1d2516be25d8bb70dde191476187a91d260b1457444bb897616bc55e86731cc512ee25d8aaf0d422ad438085af14e62aec5db8e3f166625a26d6c1110081328630c8654897716bc35086a926b6056c33993670d524fd45db8a6f0e024a1c3b5893f172e1ef40da84ba88d315fc234857889774fd4537876b127e2e5c4a08bdb13fa27244c684bb259a4df46508dad0d8e25926d6cbdb225219140fe895524021afc36184a70e420b3456c912b15f912ee9fa876b128e24fc59a8b9715de01ec4e489fd14de28fc5298701097608a493592090f76186419b865b0ac613846d64b33985a2f6c8e88b3316b54b36296876506320c6c478932f24f9372e443896b06d21ef41458dcaa533301486e51c782b629ba734ce690ed52ede31c843a8b5f19cc2d786c7259a) (ReplayFast.packedGroup 6 0x4e4c3e183bf07a20f3c100849d186e20148198cec84030c5c29385810446435c61482a104f1035e03484bb266e19cc48884bb00d21acc99b8c7504aa19cc30986f504022adc3b487011282251c49f8c2b173e30b47278b35172e10ec5ac80d70f76176465d40d784022d6455b894d0e0240849938a1d13d226b4309875d20464ae467680d7268612743e18c3711160f3c40240d78abe035c07b939281af1c0481085e90bd6035a65dcab70e024c9c50e89e90f762e6c43685eb26860efc1e683cf010a14b482c8847044650740ef823298eb2ab455193b51561035e29f8ca90842111445488ad114e1f8417f822d0e661f4c36680d719d908064818787142a26944f08769128224fca1b8b9718ce30ac6308bdb0c261eec3df87010e1a285455b92bb04012d6655b940314e9265e514940314691bd65408903150912765478903152501a6357806909762af424e89970bb22aac55986130ce61dac4a08949185623bc21d86f50a4e170c2aa858f21951bd6034939f00d212ec55e899714a219cc3b58a8715562acc3098941185610ec61687951362288439193450412477c37a84b9062e2d6489583bf25992d665ac88f4816702cc07149978d5e12ec0348a51157e2aac55e936b128230b480746f5955629441048ab30c26250461586350842251c59a89ed136228845328d0d1ff23dba24ec069197631d44cb8069259e1bd41d983b1093a2ba4594900d126531d663a806919771abc9cf4c75932e01a436f8cbb15d240ec3a187aa932f01a425d8aab18ea265a23cc31d08f131d655e838f0ce61dac4a08c2d064a08243578a50932f01a463a895d132d32ee594925f12660a8418e8ead071607040b78b0521bd265e55f8abd0ce6381c4cb8a7698eb01a465d8abc932f2afc4f689b114421c8c4cb86e31ad650ca4cbc723132e50ec86f93c71266129c9ba8c74a87705d4a1d923305321d141c5831d126550ee55f89ed13622884a19ca870ed240744a053c7a1be4be4499829f0e894e3e18e838aa0770a644cb903b0e8a24ca998cb0f0c694cbe1778386a627170c63f52ef8a2229527a9cb050e2e3d4a7b7cc2b185a3dbc46b52e395d2169448352d387220fca95dc6d51a560acc7684eb786323ada65dc67319754a2611f8086a50f080c16c5251a272182a16ecdbb05ba1ef2685c5450a7a038468551f98a4e155286fc5a321be005a8f4c01f25dd437e38b93c6841f083c14b82ca857f12a415f50919c0e29ba034c6af00d1403625091ac9e4b12840cd807294270c7c792900d0029265e25485a31c8a0a4a49ac16f0b7d01a603486df21210fae45e899680d342440188069149a12ec5538b59126a0fac2e187af23fa06645098073076229ca1f5c0690976424449a8a4d154e0fac5098a7287d701a484884bb00622d6449a872307d60c5c47a83df07c2168c76343eb949a2a9c5418aaf143226a4530847107d608a43ab833308461c2c43c887f185a23bc4659132926b176499a852d0062088c50f93e307620a643a289351d5a0c7481d90df071605d490e50df87c20f7c76384a70e2a4b4c36050d78a5a05dc18f8f2517ca0e342fe829f002934be18e8d2ea12312ec03490909e770e9c79d509195762a9c7af8a4ca0b30c7c7924f5f874e082479dc32510de420261bc70b08861952578c3e107be3b1a4cbcad90a0a06260e8860c80d301a425d8189186e265c2e18af127f135ae95892e2932f12ec339806912231dac4a08bdb23ca2aa2111c4a921bd01a60c48c370a4e19cc03485c30dbe00c43d78555214e47f42c78d1703320d8c79d85b9200e01cc00d80bd0c0a18041d890d7049e0d4492840698e4619cc48882230d8e265c52480691561265e25d8996844724440c4867300623d7c5248ab10f0e056c53782090ed637744a086ff185a088c1d38d6b06593d7e48884bb0e46265e339899697bf01241344997932e4dc452749979ebe184c3b88ddd1282251c49f89490e161c34615884f166a2e5c4778c6122764f943df83d115b2201445d8bdf185650144cb932e9ebf1e1c4d68a1d149e2f7ea1590909667359c51c4911831230dc29385d916664cfc2c089110dc64ac491985d30aad24460c48c3716662ac43c3891117be29ba488c189186e2ccc55886730ed225045ed9433127e2e5c60b8787134227745088911079e481ca184c378dc2128428584330b821342599c1890bb219cc59986e3256248cc2e98b8f0c2610ec8fe4b33831219cc59987870f66293c3099163128e254459a8c36966719cca1d8673197a19cc3b48b33182e42049ad4e73813e02841fb4b33928e213c25d8673227619cc4a38b35285e184c9f28941185631845ed8c17031224443dc8655087a25444cb9405286125462ec8b33268524460c485d90f7a1bfc111925f25124b8c81d9081126d088e95882990d7d062625d87230ce606241118a11134229245518a7f12221e5436f803116b21da44a0893f173e30b45cb89510f7e1d6c3ae8f6b0412477c5e282b7225525461df815b14de23d418b8d9e922326844ee8a110e4619cc5588787122212b43b48941127e252460b8e7317b62e5c47789650f761efc826895092232ac4339891092a31b5417091e892231e1c8b18f5f128224fc5378bdb172e1efc1df8d9f062e358c12b4223831212ec391867304461b7c0188b591222)) (q (ReplayFast.packedGroup 6 0x3ac2d742d1966a393c3828dbb05a21cca06bc7050e4e443456c40b9853213ac57b893280d302e425d8069157a035c35987cd15562acc3098ab913da28843398ac5128230ac21d89970d8e268c23d9259256605fc2e48a7707224e540688b6b23fa2a1a5b5c0d90681265e55c8ab3158a25246128941185a2e7c55589ed136209544cb8a3b11fa2a1c2e187a8932f265c54385c31979265e55587a915722acc5628941185a2e7c61589ed136228845748163091e0a9453b902d19e60d0413f8203128b1b2c685462da77a47f205cc0b9097601a406b8aa3154a1c0455387cd158a24fc5cb8e3f14da11ec0b19332817730ac5cf8c2d1b662d5458a9023068102e605d8aaf00d202e406b427f8c2609fa23dc9a30b920b4e4c987ac84ff2d541a0863083a714b418d811f08d2169c06740bb8ce602ec23d8a330ed624fc5cb8941185a01a455680d703a609fc36389a302fe265c53f852716d60b4c3ad87bb0bb24cfc2dc85810c590b4e339876b128e393c399893f172e2504615843b19f6429c169894496d7035c05d806903a619cc23d827f14661dac4a08c2d127e2e5c55686c718f2265c53f8527134605fc64589dd14221c2467d875b0ebe18545b58a8d0b02155c0cc8ec496d746a49338b6a99f719cc3b5894911de250461589a113ba496421d820b214e47f499f8d1719c2401c30281a1199b25fc3044997955a26844ee8a1101be478c4cb8ccd14dd18b668b8556817719cc25d80690d66035c0e986c704aa165c4d1817f0c5a346c38086131282251c6158e4f166a31845aa92b3227e1ccc398911f27ca2534628820304160b44280805f10021ff41fe897f114a22b442387d70bd61094222823301b202ea316c06901ae11ec0e986c71346184c339827f142a26944f0876d1282251c49f8d2b18562cd45cb8c8b040610ec959862d0a4e47f48538d1703324cec5478ce1200e16f47938c370c0a1ae48ee8a710f1e3a849b2851d21f918b63168ccd93263b1213fc6ed15d1074e33984bb00d21acc12a80d708f609fc3b58941173e30b44a48c2503a64cca4cbc78f07ae44f467d886d21c6366c1598bd283a728cc4d089dd1422170c5748a7f054a037c67391e30a8a422c80184230fe2074a316ca1513c228d45408a710eda037c3c789410c5a3dbc6688b9f0a2e0e6c1a0854484ff01a406b933308f6035c034867304fe1da44a587eb127e2e5c4a085c30f9a058c4cb8ccd2206299a666cb9f19d2440c53444ed9b9a143427686bc89d70a643a2427f81ae170c23d80690ce61f340b18ccd0e0213ac23f8769128e24fc59a8b9718a2265c10f827f0bb2416c3dd8a6718eb1d746c1427f81ae01a43e684bb0a5a2ba435987ab04fe0d846e3846889d701a427585fb0b4a4e5a275c4eb08da3c22275c0690ce6035c2e187cd02c633342e384eb0ed5058e2e392cf0f5502ee21186130a2231d46158b5504160d043ef8105017620d40f28163192206b44b587c298eb1e3c7508fbe89d714b44a0894718562cd44a68c75087a143427585769d431e3c46b4cbd8a4e163c2aa4983879e25fa23dc0d700d211ec55780b9956a260c1c787cd0172264c65e40b98e02184c4f289a914e61e3c1e38e3f12d625a44378d8d106e2214628894d080a4dfc1b480b903ce0b5c3ee885d218a0c9265ed2cf0b8e1ea24c1c06901ae1f344c189a30b921eb24c1c7ab01ad11ee06b86730b2e260c7a5838f1ff2432c36389a3132606642d7847b201d16be2938fdc88f712ec03486b30ce616bc68d8701009a19cc4a38cbd1c9e2cd423d873318a241a475050cb80d21f344c187a901ad09fe16282c304fd41a6380804d0ce60d543b58941128e24fc6158b35172e31d471f858914a629a481dc5e52535403e50889dd14fe4fcc537878f0ed633444a0893f01c230b44428b971c7e1efc6068c069ff33d2c4c180d700d219cc55686130ed62504615843b0f9a1ea44d18993033247f46664f4b9306035c0348ec58f9a1eb22d7c1fd1b9629bc2d787689b97184c6954ccd9d8a0e445384cbd8e0219cc4a089471856393c59a873109fa31d633986130e0210ec834498381ae12ec03486b30ce6170c57485c9054a31d46e5838f07620b0c7628cbd06aa1dac4a08947127e2e7c6168e4f166a2e5c5be8ccd130532f6026827f197a3b146668f4b1c7e29ba7a5c21f16ff2dfc6284ccd999a3b1650a89a513c22ab45408a710c261da43c783c7128224fc4a58f6f11ae2e5c3f58203211649a49694dcb80d2035c3e685c91dc9260e89f8e3f139229bc5338a531b760f34758929b0462260a4a2d33f0f850c2e376894506164a8c36184f30e41333637f8701254629bc145878f0722333265dc78f078e0e446e54c7580d2035c3e68ae90b920b14772498398c649aa100c52d04010c8e36487691bfa4c944a0875d173e2f6c29f83230f3d035e06b8069157212ec5558abf0d922acc99b91c5158925466a08a6492230efc762427983fa2f12100c5330a6a3d2a06bc06909764cdc359867301ae08045528aa315521c043c38ddd0e022aa44ec8a0d133a1da44a08947127e2f6c7278b9724ea3c841e794310d9e2592100c67304022ab455887690d92260a100c6730c264df455b89ad13d228743808ac51282251c49f8949185630b47278b35172e23bc21d9021129a2d6421e92b912a2) (ReplayFast.packedGroup 6 0x414c90185932806255435f86c30dfe13cc8c58489008e4a5c0ad8a69147e294c2f2830725362e5c8e3867d109209a2829d1b128861e3c82994550e020f1c98550538dca19040fe90531c7d437e6d28b5b1a3e11a48de920327f2500c0ad91c7147e19d49ac90dea37b369468f91bd14de29fc5469073146546f68d8908f28861c04309878f28aa40d63c79034a36341d45384da588d24e7c90191b090370f1c71f881b0c39342e43d8a551a16344467b80f51b493f765198a27146219d47ee8dba90b7161c2bc885b0aed46c65438e9314ed40d61e38e3f206a50ea83ac3c726a53a4e83a8a949a3f2d6c23487c718462fcc8dc8f8928892fce3e391b10f8e31fc36f87ab15d20b0c3a887170eb20b143be877b06ba11f41418253227a46f2237c7c71d261bbc3d48ae9058a0b0c68f846f0eb12d6e5f984690b0e1dec3e58bf30a5a161c2bb844b16b611a429685790dba1d9432080c703e64d22a2dcf45150d3fd62c98ff4a8af037c463886f17ce3f5c1964f9d8f961e0a5f9cbf3150a2a4c4f489ad14ea2d6c30f8abf26864d9c7ce54499e5e512295dcd4f14552fce78d8b5b28b2056ca2b87cb0f06515495d940117e625743af88c715f1516678d8a6714d229dca0085e512ae354c5cb8a29252e3cb2a2bcb5b08d2056ca2892038b26480aa28cf1b28aa3c6c5f986dd0ebe514431f52bb945a4aec51d545594f22a1c51583c728a7440c7e58c4ca8a3106c73d544f92fe184273dce7b192d511e69c8c5b192d51061ad82a8a53f306c689526b887a13f42405091a4d63fc270fcd8514512d7e70f8a7e96b72d6c848944116be4a7aa20d44114ea2a1455f92fb289e4feaa20d3fb06ae0d6ca19908f12065102848cb5b0f9611a43be5035a06a25aa37ac6f514f92d7e2968ab115664fcc8488b5f1e362f6c850858b288d513e833835b1471513641b9080a897037c6fdcdfb2101511e5e68a5ca88336d4543543f8a2250f682d8ea112d12d6e5ad846915624a7c53f91c71c3e40ae2c5920296b740ac234943d0f0214b42bc80f516b550f62c3902a9fff51044c689fd14d229dc53a934f14da17947ff9367192e1eec626895d0e1a0f444638c9122f62c548a8ca0f0ac940ae3919447288211a4a25902b0f020d5c0ad939f287a29a2815d441287e51048159150a8971c8ca23944108d2512c4c689fd14d229dc53a8a6d0bca3ffc9b392791e59512ea25835b02b5512e2348780a893152c36154478b265104847861317e72fcc7a2cdb5157d2fce9b38bf3206d36d66c28a3a96b7165c7a28b5b14ee29d49b38c97074e25744378d8514520d6c744832496b73d140ad835b06ae423c3098b5b157e29947d48f1b1b693d16533939106b63d12a20d44114cd40de54993431957354c51c4bf3992e257441b851117e52d7e5378ab115664fcc519903721212d6e9b383c719560f1ca00839712ba255c4378837172e220c28b83d70f7a0da41b58b5b0e1a43148168b5e9e8b2a145438a2b28023d14881544582b64e7ca21ca6914ce50f66a18a28a2a32afc55590711e3650f2815d02b14c62a4c9a19151147140ae1e390d91c0e17944b1902b145951065428a87257629e2a1fc98d13fa50fc534529f94de2ac494f8ab2a87f29dc53a8a6d14a63ffc3ce543d9c0e184c62c52bb8bca4362234c069257611a42938f6d0b861dcc2ab8ce10aaa06344d18030a87729a453c906714594d4e9a98a8088d301a43528468a86f047c3a4446980d21ac42345433950250949a9446980d211a435593f9273e50c60ad8a3f14a6471c9acd417280511a603486b108d1423e5368aab14fa423c5184469a6b20cbc03492bb0ce6492c29684690b0e047c8d985770826011418c8e2ea4974fe48e390df8e46184c9c8815b273e26344fe8a69269e272451f8e890e0217941838e6f088650c4925838f0f5e1b1c86f917d1aed492e18385e50c2650247ed8423129e469c366924aa863179457494091aa63f6c15284230ffa1fcc410804904d2212c4248b9f172e322c58a888b021207929acc0690d6201a43559402a57701a4352806925761ac49ac541584062e2a7fcc3c31ff14feea01935b259a01ec9fd8aaaa8074fd455c53df85e6094a9e3cab70e022afa9dfcaa50e022aaa9dec09527bd4ed653a8a85272b2afc51c937da5f6419a9bbcec514714dae26786fc97432a1c54a8ba114754d1600b93769f0b1c047c252cda59a29da609c01518254b36a0a8a70a5771aac034529fa67e4362935cc1b27fd49a66c88338a4cf07bc02151fda77e299a8d9c5b7253e16fa89ecae90b521bb49e051338782419a898c53f225703845b5510da26209fa87ec4211a7143ae81a8a90a1c71bec1098644a1bf29c469e8a3ea1972ab452f93ff149541a616283b4a0b302c45c5c3f307ea0b3c0d18b8a96bf2d7c0b0500f94aa2be451342bb85762bda7fcc6190c361f4c50790eb0ac93f762208b368777269c15e83ba9f7f06ec0e281509ec71e5c3cd83971ced3d2e00a80172366244a58ec4a116393b165428ce9152532f665e8aae9b8f14d482c4d0ba50a0ccc52a46f795d21bdc8b44cfb960a168a65ed3ff14c131e61cb878b17b622148e883690d8e3d8a609c0170032244a2a6c5a70a99265e0eb802292eb0584609830882e712a40b946b38a6625d2275cfa52265044e08980408977))) (q (q (ReplayFast.packedGroup 6 0x288e73d815b0eb62b043098a2320ea056c749908f0d4e414a511c15b0eb62b0430985d920ea288c8394e7b8c261d6c73d846f0f8e3ffc9fc4e7b9582056c3569075211e51449ca4ac194ce056c83a945494471d7c3ad8c971cf62b044ae802b118e32445118564a587361468c4b5b84f62d6c5468a7f0a2229bc2ec943d1565492e6748a3a92a3254451d51b9a372056a685c01500324bf25adc27b0bb22d6c9618d0b14d24d3c538932514ee4d4c1978359055229c453a8a6d0cea41d492553538e0227f44c68a53079a4a6c4b5887b1922485419983350aca08c41179368a64b299c2ec934f206b360c5144d0b84f64b0c685815b206a41d62c9804d0d623d4430281c7037a3aea81ace9320ea1c0481a530b8d4a1b946525073952641cc51c4d0b8bb22a04543878f078e416ca2a896b12e21fac68590bd0b260d6474d8a40a5fb005c49d4fb1864a0c9c1018fb0a58b0e44520925b186a3d728dac6b123694b0e13d8b5b0bb24b0c53a87c725fa4b1451452fd94ce354c53452c58d564c2a961c27b258a2d6c2ec815b0d5a4b0c97e87c726173e245f952fd952650fc55f52c3a5864e52972cd5314614b165ad92c3150911be3e3869f08de1dea961c7c702b63ffe35691b917e52d6e2ec8fff16b629a45338fdb074e516453889fd139239dc53693dd0cea257447d88c723f32c5413f44c9899214327ffc7950e462d6ca2c8ffe96b717648fc8b5b24ff436454a51f98bb243645434b5b8a222d6a8e9cf6b237a2bf48e3c0e10a7d46f6366820b16a909ee063827b14e54606289918089d7009c2754bb78cf22eda8a8c3a728950b061b282c09e1345447844f4d8dca3d320bec01b02f946ce3c691d2a21b006c886518b8bfa4e6a8b7c6ed120d337e0308cdea0930c6c8b74e2da09238b256ec335020e041456e5089a09e4222017c679005d46060139180980f1394603480b813e202a79cc78d1e71284e0bb8a12a11b02848464a23807a288a747d04f1d1d454629693ba82fb4b0c0be4b898cf22e22495c68312554266221909890371e3c40d510d863650da644c019191143ae15092c496071ae45814cd98cee33627a5c0191e952b7e9ba8adea1bf19e4a1750d38b92457a822c53327913fe618e936c9fa7113c97e4bcf8f1a2f3a7d9c68126493d4e00f91c29d5f38b47e94e4980da3d4a111c533044507fe30d81fe99bf0b24972408b8a56022a65dc24b1c9131661b2935e97fb170c8fc4b6b881e337a030c2c900c108b657e8ced15b208b43e84b5b8f1631647034427a23e109a5a0c73710e7181c1fb42d1813e02841fc427b84f62d0406384690b2e26a44f28a19155e2a0c5488511072222bc168875b0c26186430d8aa70dca190431f81fd08360c944358873185a220c6458bad112215041e280d90fb220d40b08ff926fd22be070906e9017074430391508c5f179c8eb422d8e0a08b432b42d187222a0c548859705a21b94205c6410c7e07f420d832510e62eb469c42d1956a0e445418a910a222abc50c89e513522b0c553840b01b20c9c438886b10e630b45928b3519162eb44488b710a820f141688b550d9a125c66542d1841618bc1688cca88170e44288840b10e221ac4398c2d164a2cd46458bad112209fc5b88f6b078a1b346768805092f1c14781865688170e442888327064a082c1018b6b08161b2c886440b872233b457e88af0fa211042058893078a125c48586590caa3c0c3818ad8892f227440585650bc6125a205c441192236342058b71092d2d060638469168229bc5398a6714ea29a453883a70eda19ec4a0927f17b6106c9ee879f1d5e39725a0c0c70b2e2d040638bfd219a2afa5a0c9a913ca2abc5418a9115760e9c2888e070f1625744ab89611cf6231c875888311de100458a853f0c26186c3ee87d9001a038442e8835114a109c02e84b505b218440d1816084f7031c234872304f61b7c65d8a6f14e6299c534934f14ee1db42f28941127e25246158b9f185a2e5c64588ef03ca159481984431cce27244fe898d0f2a2d6c5a08a6c96b72d6c95c800702062f4a733c3cf0e1a1f0a65dc0c704f61b7c39184690b2e369473387950b2e0e443b68941127e252c60b8c2b173e30b44428b970fd633cc5be8327205a07f406c8cbb0c8241147d98ab2a08b40b41c8878f078e416c71f8f95181a39cc4e88c069f6727b4510907116b62aaa65dccbb1566184c3208aaa9ccf29e4543876d0f1e3eca6d2c9a913ca2abc5418a91157a4cd428883910f1e0f1c82d896b12d225bc6488837110a23bc0f286190c364dfc81990dd21663e3213dc723018e09ec6d24bfda6ce0f1c7338abb17fa2a4a733d40121b2257473393349b4b27f45398a6714ea27249a78d870eda250419fcbdb192e285c72e427b818e0cfc13d4d1f8dba168a19fc72308d20e4419f876d219a250455889ad13d228745498c2b173e30b42888cf3064e408c0fe80d916b631ec5544b5b8cee3dac95c900504fd0cfe2348aaf15222aec2888e070f1639ec4ae841b21d6184c8898aa684f72a0c8668a84827b316464b40c788d22d6c68f8da50a5a161c2bc85770f021dec8d9844b1b9a0cfc1dc904525b604f41ae849304f616e457487a50f42083c9a480c71c5d0cfe37290d31c5e031c19f81f3064136966d28b5b1a3e11a486f86e50c7e190421a81fd09da) (ReplayFast.packedGroup 6 0x249c37b898b0bca1c047ed8fa50a961f9c46c89809317095430985110cea203c4d88a211476037c0eb8e190bc6179c4c5870515b220143f7804b026e209c6158b9f23a5262e2f181d70c26144433a880f204202ec3668d69074a262a6b4c1d701be2bf43f8804b1ad204da05dc6750e660bfc05d4e198a224e7246cc83111b2219a494c2550c26144433a880f0ece07ac47d8c9118c21bdc70c85e503ca1c0407a85111922184c33a8d8d16e2095440786551b76087c6998f611f4a24a489f4f619b1a261c7ee4d33862e34ca70cc9871475328e56e849d027a1d9c0f58ca314964cec7ed8a15134a2ae455687951c32224c475896b1cae1f0c7b09247200a12dc1ee4f618cf208242888d77129e23dc47f89010746322c5d6885310ea15947b58d9b0ca62bf43fc91409caf0efca1283171dda23d49368ae90dd6128480691eb0041386633c82090c2628544d2851111f6231c426886f10f632446c686351ed600b40f28c370842037c07a89310ff628d452f87f106b20c5c024834f043e4502651c13d15ba328c475813d26761bdc6a78a349bcb08fc8d14ca384aa27844d289870d62480c51a4add827a12743b381eb14f229fc4c88a01139a29f45438a810cea17943808add14822eac1838b790d9a1094449892712d61cdc4458e6712fe075498844258e022de436686cb060e19d430988fb109a363431a8099129a30dc1fe8425113e2294402805f07a20e948d34b79a2fe35da56eca810e02179433a861314022644358847b12d620a443d8d8d129a30dc6288441043e24c452a831706ae1e041a5834f0b260f7c07a8a2b050a075c023813492630f3456e447ba5361f0c52a83bf062e0d5c77688f524da0d3475b8ae9094247ac020416388f6058a06ec1d70c5e25fc06e89311a5902ee0eb80df0176182c4138831026e06cc7b04987918e20a443788fc926b0bfc399480f807a00e401d8e5682c7058c3d4449d827a1f2c24e8a9315622a144d689e9143a4f1c5548ab7157e4d0c28886130cea3f6c737854b088611044378c911b1a01946288b371cf63e8c8da8a392856366a405d1e50f3f326463646f78b2646ea149c4a90525180625486c48a97184c28886751cde110c475892712d63dfc733888b100a41fc676449d8f96152c3c38fc7093a2a8c9a093bf1bca479224ec49d151a4cfc6a991e5146625743c18b78893b202c24e454b95662a1c4f68a2120e22aac55c83a70d9219d43cf895d11f6231c70c913117fd136e23a936a827b1d9c0f5813d07d71f1c37b915e827b24d409e878707d628144e8880f14f10fae09e878709b6152c28883eb2682325c6a9895d1462231c6488d390aca106c35585090b2610f424043eb89a61c8c2888787192e25744ab88c722f62e5c1f5454b827a1e1c26d876703d63ca42538715062e2d34936809123d605dc78b8c97070e255c1df8ca289b71d9c0f584db0c0218140e181c703922b042ec8723130e2a4c55f8ab1150a26b44f48a1d0a96298a698c31f1de646243b080ce95830c5c1a68d3106a5261e09e8787158229e464b8957172e361464a8a2d14ae0c5c4c34ac18f0e1c8c560851125fa14443c38ff49583386c7948317069a0d4c1ab824e89b7136c49aca93157e2ac45429343158224d45314ac1943a27a44d687230a9522ee43d8c91242a0ccc19a93c30ac9152e1e685110a9623ac4b586090c5e399c3e1870b100a22ec28284dd11862bbc560800915b9152e28888c710f6324458a921506661594118854a926b24d481b44db827a1e1c26d9053140a2744407ca8d1516325c309895d12ae21ec5cb8d85145a203c49a8a56901f1e1c1e6880f1dba0cd43de8c0d016e3dc2829c4db027a1e1c288905326824bf66c18c97146225744b088c7192223bc69c85650c12106c355859324d5414e28887870e463fd664b895d12ae231c8bd8b9717ee0fae58a8c4d079e0faa50bc7bf0f760efc37f8d2e901f1e1ca26480b8bca14443c38c9712ba255c4b088c7192245ec5cb88ef101e2c5473386091016182a26dc13d0f0e1d9c0f58a791e520c5c93687ed0f0e313463683bf0dfe371c697893a827b1c8c5598a871556184c09e8d851476414c5438d8514760e9c8388a2113da26c454a906f115e49fc475895d0c5e1e7c8cd84db0da633b42f1880504620f241998879185a285c19244db81a2184c304860b096e07342758ff509b6135c52886791cdd49fe5438a9520de28844f688c710de4ce4839d12b064904f6838813ca0a7299449ac35916b51f56253893519f50fae2f2851123ca25744b088c7192223bc7b58d3917da44d47d287d507d53ffe04981750b7216fc2608f170bae0e2c0cd8a131f1b12a4150808c9e5329e45428a55150e472c3ce4e93893a2a2a73dd3d714c51bd637a8a869c731e2c3c78abe8cc72e7c5ed86631a71369671c896a990f38cc5164b5b8d56321a0f5c1eb14e6165c6d24ac195de322c90a83330aca152e1178a0e84f71ac43bd41eb84f617642cb8b5b0eb61d7c2a589dd14fe26845468a6f07222acc9f9905b1fb625ac4b48c91110a07942b2836b06d2101c85990dd03d63e32511cd751645152e309875b0bb22b042a589c914d2263453b8a6d144629c43808f9b0f75288e237945914e9152e30086130bb239ec794815b144649fc5458a930d4e1b9483e854b0d7d)) (q (ReplayFast.packedGroup 6 0x100612a85110402037c0eb8401118623345ab8c8b105a21d42139135180620c409b80f900961fbc3e8861b0cae07846cd440199d2080651d85e50f860f3410043a188f6100433e813d192221ec4638511005a187c5f6898b14a227d42f2856508861104498889719d20e8224cd29714c9100609e847b005a262c30f88730742260c200442788823282102c7ef19da012410282688803363444b903d060e14446489135118e2fb4426861f0a7a2c54200891d084e1f443ec805503a21fbc41180490212099c0d484989307187c43983a10a22324489a88c717da363429e8b150802247402a8503223e260c4968a5111de0f72439c8c719d10e8646383a117da28ec4f88a250bca21ca4c5c13d0ece07ac37b88c719d2231c5f68c9110f6144451d89f10bca15942218441126208061008a26884f1f4444f8f91084e140c712491d8c3e3e4481e8eb1112f4a5c51e44018882100432a479f923a34e223dc13d192221ec4638511005a2fb44c5879f112e324443d847a8f3f231c3ca83a71a72106c476927715721e7c3cd498b827a231c01683a1131611bc6748a349317231c55b891d27c1260e6c6903d10f608a490a865b06660f24507493d82ea2b0248ec41b11db1a7c889489788de285455c933b0aca110c22092971262297a23dca1d157e4d0c2b29297088611044988a62874336144058a3a827b00b43b381eb14fe225c09e8893124e25ac1d0889708f6290433e88ed252e295481d8a8691db290418387370a0634f430f925b07460e941d3893c88f72a1c636847b150904f60168a7f112e04f41d0c701150d04f6437802d112e04f41d0876703d629fc543867d148211ec4b887eb12de23bc2f289cd13221cbc37b8a2a8e5f075c307872f07f20fdc1d183a511370f444c1447b8bca11ea1d0c02d0ece07ac53f889710de2a1c09e87950d4a17946c6887b0c3e226c5208307207a24744769297074123b652a928518150e862f28a01132228ac0eb83a1074623b41d2893c91db140c476860a8743459c1fc888f172e0e844458e67141d247669e8923172e1b9494d87c30c7e29541df84351239226e016876703d621bc543813d0dee226a49eca0113224c6a44dc5e51456075c30588e7172e11ea09ec6a5150e2a141d38c6d12d22f6c4b286c7027908066d883570401225e540846f150a2a1c8408a8108de2a141d387f98d3e21bc24ec6dd027b3a94320402d827a12743ca876703d62b740168aab154626744ec8a0d15164d049df8aa51fb61fe4523867d060e21cc493896b01761ccc4458e6725361f0c363897f14b60efc152831711ea2ba493684a1201a47ac4894873860e19f47ed8511118e21bc6488d8d0aca40f4439896d12de393c47787331efe232c98d48739116399c58a8a0e8ff31fe44b5929b0f86296c1df831706ae3bb447a8eb724da0d341a58ae90942244c9f88de48ff32a2c2888a0d133a2a8c43d8c910aca1ac422184411262296c1ab87810b264b921b6c6750bca184c2888e6f0882110c47d88c7192236348de89f723a6471c0f290df207a1ff456c81030fad02ee4b5892711d6226c307402d827a00b45478a8d152a1c0433a8add093a1d9c0f5836d1126249c4b580bb14860c1c3ab8b790e6e295c363831724da1fe41df88730f851fe677688f515d21e4e250900d0f2502ee54a836d12d61fe42f48255124e23ac4498a8f151a1c044e88a05127a07541d286110dee28b444b80ba927b2a542f485eb151e2a3433a87012042274450289951e6a1cdc39986070d9a25fc494c3cf07ed1fe65478a8d152a1c0437b87bb18ea28b23c9d1eb12790db65478a8d0cea28144ca88fb109a21bc8de836d1486082418389f704d2402457e87f11b3601221b6c2550d62480c4e88995130e28b2016cadd027a1d9c0f58ca30f261fe45248683060e082455985e51fb628444ee89a10a2200b444988eb12d63dfc49487090e0e262c5d3863311ee23fc4808c8b175a3094429887504d20db402480df00ce238c665436d942227744d087ef0fe2201457e81d107460db25d3c6cd0e4e06244ff498b95661d6c9c68a1725be36c2494c96b124e1a0c18385e511161f0c39b8d3d079e1b344bf402d8d060c1c10488fb109a21bc4fb802d04d2037c02487fb0fe1226e3e183ef0e6d1fe655985e50dee354c5194793994619d43098add0a2212743b381eb101e24a444d87930bca1c047ed87f90a9723ac7d2854a91372fb45d38c608ff319d447d884d18c21fe4406d13b13e91fe66c68c51043e32440f280f510f619d430985110bca1c0473784410886203c49887f9130e28f4512831706b20d3a3fcc3070ff11e4e30985110cea203c3ca83650b2e26c45108a51060e1fe444988eb124e226c2f185e713161c1456c8793101a1b2c36687271ad3452c57e480d8c2614444068d7693170c1c33a8b790e6e1b1c30383f907ee0e3c1df87af1d5a02e4574489b860e1fe447582090c26144433a880f1fb6226c3828703131635dc4fb91bd0e4e2bf491f860e931723dc4808c8b10a61594329826291373f6c18387f9124e082430985110cea203c5bc90210e6e1b342808afd19da1fc444d88d710962344482809904d2219c56c80fd00911fe610485110cea23ec463884d10de00b48e9826901be1fe2494c61315ba14446518675101e1d9c494889311d6) (ReplayFast.packedGroup 6 0x17ec5a285fd1262091484785d9221a1e047178319185212a49cb86c7068e29dc5598eb514a10d1e8d88347136e2d5e380815b16f228fa122c5870a5a04641ac857b14224434225824500852d1629686e51c5e443c56ed397063212a46144ad586ae3a6a560c571251228461a7835106320c6c1f382ef05ee1804047434794fe299c3c78346936f4fcc519906714dd0d1e339852d0e02184c3dd896b11f6363421d8655087a1acc2bd8765068e3c224c5c2c516b9260e1ab8df4926317ec2fe80172315243e18b83df1a7d13463d784d1259d191e10a8646912f05dc2968897023e0f7c0678387033203ca457cc4110611e7e4188a26874317245748be31df507ae29685770af2104c24985be8097012c0f5879f080107ae02583a10f2a008c2c3890f03d65074296910090e70b1410e41eb8046161c439804b07421e5429681eb089624c43638577112e22ba487c31f121d24f6163821c915f4cf42ec88ae921f14b486b817717ca24f42fe890f002924f60bb8be50a5a15e45948fff1e2e136c5e58e3092631e5429684a903d61b1c26d925f0b7a176473c816f053e1b1417b8915070a0c5c4578db4922b0b241de490f853e448c3a282e785920b9a457c79512ca255c5cb93928f27046466043a18096008c439879315522ac455b83a1149e4f1c5bc86c7062e008c0f588af0542467c8d686bf043a129c39088c9858a2f2a457c5870a5a507442d918b07be435a44bc317214204641ac8fe70bf635243a447938a5a1e4c0b1487380461e7c3e5880b8b0e09ea3cfc1630f3e008a3fac7a5259e12848f5479f8a5a1e4e3b285870db51cbe044834e8deb0104021834e8de30d6c2c58e9a8db714b418e831f185212a436d89a30f42463236dc17325c63872033c3cd0d11012e02587cb004603dc83c85872421012e02586e5259e019c3d746d180ae241a344cd930f79193656a879a8ad3451c57c456394a231c451d449d894e4dd42de404b893a1b9c250804b26ea4e5a24ec6e7201911be3dd878708dd12660bb83e9002a468c1c380610b4511ee1c78dea88df11ec53144018dea29fa1d0d419157d0dde58e807285cf1bf49b58b4483d714cc2548df124fa3cbc9d58da6827b1bc474a404b8dce128479793971be24eac21785bf02ee506a016c64500621902011c023151a00b454a804b152647941d3895d10de04f43808a8f0d3e127209eca9314f247946c28a2d12ae2e5c3c387bd079a4a5c52b404b804600b43b381eb08de1b9402589b70f4a019e5748299120e456c02bc5ad0711012e3728b5d02e61e4c9674023805a04f401185110ece07ac559805700962ac43c38c9712ae2e5c5fb8c4d05c20dda025c6ff0dca1af435f84a10532012a02bcab300ae202c5584057956611bc556805714ba0c5c372876524da443ca0d85a909424b4202bc5e51fb628444ee89a10a2240ec1e6896b12de25c4463886f10f6324447787eb242a0ccc19a85651efe48d408287fd00ae08ac3eb83fd1a71015e4d089dd1999008e09e876703d600b4011805700ce0b9c1d08ab90d3e10044ae88c70f3d0e86385870d06ef1e1c2f2851123ca354c4ae895712c2231c6488b9711de2c5489a81e5192a18bc7d2883885cf1d9c0f5802d0046015c37f813d0a224f1c55f93430d3e1b7468f8e450c821af435f8d1912aa3e3429a831f1b623ffc531907501bb38f451c40678e461c143818701278e0e9c03388c710de34e420d832503fa42a2033c3a7144227b44d888eb12ba18bc7048ad90da21b3c4578afc80af11bc37286a520fa18fc215843506ee012e9678ec2804704f401183a112d62574016876703d6012c02b847b1c121b1c352806680af25ac06e8f4518da0b9c527867d00ad0b9e2f28c6d0f862adc5318a39077e1b7468f8e4511b2346407a893c81bb1264636887280af25ac49388eb1126015c06e8abf14a228ec1d38fe081bb249c89f896b11d6224c2f28c6d1116399c7bf80bb1fb626b44f48a390a023cd44bf83a31631015e24c8c6d00ad012e01183a112d604f4016876703d6012c173903b14a219f44b5903b14a20c1c4f689b1124e23ac4498d3d0e6e158c51d81d70816347406e4563924e0c1c39b8d3d0d8e224c67e86a5025618fc20d8435259e1ebc5748563054a181c20583f9074a25fa2b1c927060e1cdc281913f04523f6c69c88c311922d5c577884f084e3ac419b908504090b9e475889305ce19f45288897130a270451285e50e5d0b9e3ca896b124e23ac44980570ac617945288a6514763fc469e830716320c5c1df86c7071e0e1c1c287af0152255457482e706a5158e6a9896b124e289451d8a271a7a1f0c05d83170d8e0efc27e8eed11ea2ba421a93a480af44fc288861f0256225c24c8d3d060e179444587bb1cce3dfc39b8fdb0eb614044078085100a245436d80571196327c102440b87920bfc1fb440180ce08063638e0880cf0e9c205404b88de2ae499d8e570f85008e20083a112d623ac449813d005a1d9c0f586f70402008c0eb80df04aa144430f876719d2230c4668c8b105a44d46c4883100ce04dc07a809d00961fbc3fa8805121e1a2417f83f7077e0f3c5f88a648047075c06f851101fe008c46c882515de322c2b4864d0ac60cda200c76703d600b409e83a112d65104200491d862e0d2a439d29714c511ee55f93432535)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x373463890eb07721bfc660843d0cca164c0fd81fd167a33345d0849899832d2c9524c718efa1dec83c835d169608f4108846b0505284e50986990045284e02180570baf008c2eb89b693af14cc29a8d0a8baf05d4149808d0a6a175a4dbc0f701122d1c33445d7804616e42df8f17098212a42eb8d0b03360c7c123c3471425010e02b802300860c743b2831d254244f415087af071605bc4d1404388ae091c4db87630a664dcc0208043011a058c1f48775069d26de22b87651b620dfc2dc85c906fa26dc951808d2439115e29a91e0848f342c299876518e217244db405780ae0fac6e380230d26091c38c866708ae3302123c0230d26275c18e8713048d275e1f580230d26275a685c043008a19b2638c5b70b7205d407b84130089275e6e3885b18e21c4c58280a713ae05bc9b98bbe999b4d0c5498a631a6e28e21f1c019002e0f9a02bc3e300ae008c6668f0b0da2136a666c3e300462ca438e925f198334bc04843e387c6015c0118cc109b61a64638cdc710b625dc00c8017008a31c2660c3e31b8e008c42d925f0d3231c40228d2f0e3e005a638d3051bc5091e334824703ea406495a43e387c61b462e392cf15d217244d182990da12e865d088f51fb228b259eca79150e295447ac5e518e10a1e3c0846b050d0f8e59e876311ea1bac25083e30f5d2cf63b293e3167a324e37687ae98e3324c81d4b1b94fa2a2c55593411d9526de4d18e1c81ef19b461f866680af008c02b852d01ee44043b2831f07ce4c2425489b680af008c3468057012a025c092c71d0155015e011868d00ae1f2c3be907916360d7442d81249637015c3e5802320f246d46388f171b8e216c7568b1b011e328e226842b0d6531c66e3885b24be2c6c638808e994313cc277866680af008c3468ca302c61b9483e8ca10f4a255402b86c299470e84650c6e516ba18fc21a92ce9797243c7188bca921f0d5c4874b45968a28e264cc67d1a79088e5588abf156e298c1118a4f278e21f433e8229166a195c3ad868898ff0d1c3a2831d011d31d633e923898e30c748b68d2e98d70c7c6354c4184521c043444bf38f0e1efc64c8ed081971e1c0654b1b9a324bb468592f921722c6c7cc41259b8e36c4092904497e30a6477486c297970c5c1ab8d3301120d325d3d2ef14ad2d7e7498a8c968b28cc51a890314612b0689c83f49423190c163863e9263299473d8a5c90b70a4c0ba8dc71c360232149c093012a0a4a397c35b1e3911ee4ce89d9141a2bfa1f3c045008215fa122c61d282a0da20f5c11906b21cbc7f340c787ce4fda025ca75149e4ffc5314023804607ac06385d90096091423d885b112e4d6c9cf815b1e3628fc529921b1e59225e356902a90b7516c9da93670f3f3cb44b48bdb280111ee122802303d6031c2fe85fb00961f1c5f98c7f0d5a2ba42d28e492759091601181eb018e012c23d879f26b609149c8815b1c3d1e7e2fe85fb0d5a0d5c560878088f71f1c36f8c7f0f562ba42d2899e868f4cbc1c542239562293c8d58a6283d7008c2c3804b0d561e0423d81eb06ba0fac29683472202088c3cf91e118511e7e2548e790e2e487a111c52d1b4e15e4111811288f707ac18b80230b0e14b4880926d10b64f5444b893085d71d643a782eb062107ae0f58a870046012c3568c2314221f1c55f42ef824238c20f5c79f0046012c356858704aa14b481580f72202308c3e38b450f0e07ac2ec85fb0bfa2d5c86b831f02ee00541df82ef071611ec3df4b579852048c75544999b0a289a0f5c1eb26922ca478b8498968b2a144d68a391552298c4f483cd130e410c475838f09322b762ec8d4e893314b42bc81eb2692047486b831f09320bbc3a24a11a05636d24dbc52d271216fa3cfc023009614b41a3478581be04da1a3c58711da1d9421593b081e7325c531404b809603cc1a387850f3e29dc7d48ab315722994528909114751e7e1a380f3136e012c3cf49b7868e1e1407989b7004513162448487098a14324dbc35d1e3d1e161a3804b273e0d1c079804b0f0a1e7a4c5d0cb14e11d5e51f8a6d0eae294a3cfd43127f11e1602580c7068e008c35290790f9617ec372907d1c5e4e5c0f982170b4a262a1a3c0f30096031c2ec80230a5a161c3789433047e0a8c4b58971105221ec6c687eb068e1e148474347809603cc01185870de208fc35880c70bb248441a387ca8f0b1e144db894d087a15ec07a879f12170f3419a4347868e0a8a3c2d1fd145635845334347a0fa0e840fe8b5d071e15c2151c2a3068d15c677e896a868f27ec9e887c2847f29dc0e9cfa920ee2a1a079c04b004603cc3e5823f0b0e4d6c0e98b5f1c1a4fea0e9c5870a5a04641ac81d30af611b43c2423f81e61f2c011804b018e17f42fd83571306322411f8a110ae21dfa122c5870a5a04641ac8c5303a611b42bd41d382320d6488680f081e7008c025858715aa4e7c1a380230a5a161c56a804b018e17ec5a285fd1262091484791b115ba242c4db877516ae1b1c01887a90446172457485a501e64f040e98c289217012c011858715aa031c2fd8b450bfa24c412291b1211e242c56ed2c514cd242e01185870096031c2fe893115aa09142fd8b452362423c02785d9136e1c045ab815b0d8e28a40eb8add003a332421e8e11212a242a56ec52d15ba38ba1a3c0230a5a161c56a804b018e) (ReplayFast.packedGroup 6 0x9bc8c9830aa13f0e446b08b3d0dee28ea6bac31f1ae940c62ac848b0a4a14ac3a390311e7911164378ce5150d04be47b890115de214c43a833704ca04bc19443fd87fa11126fdc5131b051b5e8d086d69a0f0e9c6fd4b239646341c4cb50958d361df2848c69b0cbd42160e3860490731f84456851110ce159441c8009088d41fe226842b090941de3b184188ba3133c2e850758ed22aea839c5130a222a225afcb5f152924ce294852b126541665508f550a32356a822c5192089414e2898aa0a0a30d6c6ac4d09847e3564011423f86ae34241ad823e9a130d5c532835b15422a1c289899b0ef508fe079823e933728ec54389ed1362075c6c2918f157e4e747ec88cd173e1f1c2f088750fd623a455c9023081622be67f944e826304c407a8a77072228ec0118a87274230b44488d09047e075c55c904307f20efc183835104862942098ca77072228ec0eb813114ee0e44457899b150d22be51d88af274141162af8f551ab510fe11a8843108e1f4c042851b0bc610fc2b2503b942628ec43d88931a4127ae0fc89eb0d7e130c36247e3874e0c1c3f183f2a06f0e9c1e691e52102258c437887b0fd60c9490c8c0a83ef07dc3b18e810cd21c7c35a9119002d406628c909e85770cc453941a7857647a20d2c1a7034a0cd25ccc76b17324a6a15cc6e305721d427ffc01926893fd610a89b28733144468d8941127e30ac5cf8c2d19164ae41cc8f6b1da6179c57f4fe38a5a3ed27eeca85150237f453e4fc78d16199a7d2c33514a93cfe79f8f4a9f47045c8284f91a8164d521f1c01507c53e1e5cf8c2d20e614f27b0c1f504993d4e02682889e9735845154f299fc641f278ac6070e6d06a63fe8ced0fae06a4082916a9e1736047c34ed388863b4a26ed13f17da1ccc39884dd1e693c2612193229df700f401c924313a106a640287d1020a06a2769c5e31d9538966248ab51c4a2a92624cc49229e2932761ca7f1a3629f2758c309218d3aae4d9821500e5179e2f3917097bf1fcc1838bde9d2b1a3407b4e93807220e2746c69b0481191620d86b28c731b9483e86390c8939e6354907c9c9329cc9a78a69021f2f0c2b2408b821e022a2d2c5a51c91395e0268af49c8b163c8b24e3d809a0a0a17cc30d05f138963428a4a9c3f2c64514417980e637940bc4e1986c20a02706c6a925a928463478a10839f073c4bf4df5896a18226f8c44d083137ae34e82809bcb170c3769438873f20141cf42138426190259dcd1b16764aca6f1caa923be293a6e3cab70d022aa26d3cab71a7a293a31cc639006135d618e854e9a7f082469bc391234d34ce1d3864c832f07640c981970aad078e0f190589a631a0c8b94321803a007c1908c849a2b1a9468a495992b221e268ac52719ab16348f34ccda53e38ca660ce0912ba21bc6d74c7998f22242647c59106b931c62c891c898d70cd460d8c08801f003c5fe427b8b1a09ea5fdc6a516e5090638f82408cbf090c1ab85d7991e3a3222bc71f0d890fae263850c85371e1c6f587ba81e7010c011829b0d260b9c0798cd50cbe005a079c02300860a6c34982e707d617644eb8713198e0ee4334843d265a087c0b784570bfa330468584a922321af478b86c71de60c5c0798a9520e22afc2b28ed31c1103ce079875d0f0e175c2d8c3cd14c503ce079896b10f63244605846e81e716c45ed8c9501e516c64688c9508df295c5d3856488af26dc63592b485cf13d427c86668537010c0118c7105ce0c743b285b105350b9e22b804305ce14cc2968d1485cf0b9c22b8c71008611bc0ba81c9011a1b445fd446f80461d9422b8043199a058c30287730db50b9e638804300460b9c3b185b11a620a6e237801705360e3434c89b69a630b9c29685350a66345402142e7a2020b9a32fc17508df072470d42e7804631c4021846f0ce61a6c34682e71a6205d4660808d0952446426d86bd0062197c3594d31802a006469842e792ee1c7c14f86c50b6612a41738c7e9a63029c97c8d1921ca008437f87871e9648e2237c02308de1d9418f8ca31a153336302930901ed11be6388043004611bc30280f7136e435c984446f8046010c0ba81c91982342c254911909b63c5c35e83870dfe0c5c011844d004611bc7a94cc1838e0724698446f8bfa1764359841b1e5241d481b846f192e1d743c3939c88df25744ab88c7172e11bc99c4c6b8e3e0a7c3628c6b09520112638c043004650a46388097012a1d8c9ba85b1049249ba638c023127a008c02184f509f2199c04b8db124192e865458a5b164628c2509ca9514ca2c8c51d44a3950e492c54a43b985321b8c35f405780de3c52021c4a3063a010c1f580230d26015c1df8713198e0a84711893d0cd210f435f816f1a92087c11e86c70dba0e2c1dc838f0a1e14b45098abf155649fc0944a139e52175c3c3879717e625749a088c710de14fc29e85e5140a274483945d795264d0c53185651aea0cca251c04300ae0fac01186930bae4dd43ea40438086008c251893d894e1c745a644ef89e613bc6944295852a0e2a251c05700864dd422b876509460242021c0230d32010a1dcc31d00463ffc00b9427127a25da021c05714260c740218023136e0ee47ff4b3d9f9229421dcc023136e05d40498d49063a0a841c58bd507724d7403086c287730e3c15087cb00461dec296850f063a)) (q (ReplayFast.packedGroup 6 0x308c83992ed1c62021c97c80c706ae3f2c2f28c09126e153c98983531f3e0efc3c68e2b189941ce2c1907298131e1c1978c089f97031c1ab92f921263e640eb8c231c62021c1978019002e00543e387771a3241cc3c392ed181301ec4788e7d06a60efc6268fcb1811308e8498f990032005c00a893b18461f1c9614c23a1ae308c97650d7802e006400a893b25f2424c6a18f98a1270d64063c019002e005437a8317018d41ce2928c2899971e342f787011ca61eea431c06d05324a8a420c019002e00543df8c4d179e17641f3d2ed11ca094629683e6806b18142968015002e006401a8587185100d600c8017002a244c97c90b9079a1764763907312761db449f8b970f8625f497c85d90eda24fc5cb8c9515de302c4a08b9f0eba3dac1e687c31dbe1d6c4a488ef2066252c3f58c2d1856005c00c801511ba223401a8fff04a248d46768afd200a210443186311a5624848ef8235061244ac3858cfd199541ce30285810c0a14b400a8019002e0114718857a8da34be485c83cd07d2006400b8015247a32543e187870dfe24dc3688ef9259e2d723bfccfd081633c41fc446388c61dfa097c12f20e603cc9da412fa26204bc8b68c830d2645aa641c7cb20ad04be097913124221f2c34f87458a4a479a097c12f1562356434d835b0ef6424c3e5412f825e12461ad91c908c7320c3c0412f9552184c5318abf147244c40eb8525025e0d9486b821f045e08c42318abf079a28744f489ad153e4a4c8a38caf179a235c4858b51118202dc4e180fb07460e944198e370ffa057c248859c88c714948808aa90c26192453183cd22de1d141c78057255e0fd444988fb10de21ec193833501a203d42ac93290af610ec231807305860a0a8b7c3e50bfa216a3a2c52522de113c8808d19053e1d145ab50d794c644c4097852514722afc1e68c0b10f6224c4b58d21195e0e3c54f910122de112c49b874521ae0a7c1f283e8a2df15dc2bd85fd0bf6124c7188cdb068d45b6898858314c62afc1e6835d04461aac3c0516ba63e44c2849ca63226214942c190930aae2afc097916516f6317407a85d91215424e29287650182424a097cabf26ce04ba8b3c5912375459694992b10e260ee2898d131152541262ba81c701ed2bee1838209079a32546ca896b234e088447d886f106e0e8c1d289f70652185457d4f1d8a26267e2ef8d82922f1e348c087ba8d2347047db42efa4ba116412186911d023c248248d0b06323a1c8b682ee914b30842ab46d786ae3c72312c061033a132c207899f00e500265ed8b9f0f12144c33787970a7a0adc0c584b919da017c452891700121b5c46b4009801218928afc5e514c93f7e7ef896ea2b7297453287010bbe1e343dd514f80da17528a5c957172e3cb287dd0fb1459451e55f85df153d44ee6638713234a1af2898d131147141168228aa0a26344c4531509fa13e1e72898cabf223b4a54886d09f193543ae5cb8caea13f25ac43d92609b4713f46d150739472298c55f8a9f03ae177c7158caea0cb325452b50418bca31345b78eca9f8f17bc7654fa987160e140e0921c9d2b0efc1c28e3a9287250c8398a789c773ea462c93d09b5f0f3452c4943a0e6250a6bacd4f145933167e387191d292d96662813696634a4c55f93c70f751d868c48761070d242e64a83cd1c511b6e32385d916a603d436d94008f3f177c52c46db92ba43ac4b146478f0e1e7a097cabf1472298c53a812f220504766d78abe817b160c358878120560d5c08e80bc825f223c5cb889310f63cb47bc890a81db084483e40bd817a10dc358827b232a2d3c3d08646817b160c358878106ae40ac832852501da46542ac8bfd261e172c5a780d10036007405e93cb16a610f48d285d922de1b6c51d8a6514ee075c091c391208233da076c6b12056160c3c0835704f641940768b65089e2d4c21e81230c06024c39081c307ca10cc8d284290b06149459880d1025e35c69678d75070d04be5a985d916ca10f436d812e9663155c3d086bc825f149409741238bb210cc2c18fc30bfa034468b81230db62ae453b8fa90722410484f46db854625ac6c686db14e229b44a68a6e8db70a8c14ec96b10de38ea091c6db259e095c1a383e881db160c358878106ae40ac0768fc30b8644740e3929c81db1ac481585830f020d5c214827b20ca149409192d908c603b403685cd194e0a7494e809306264b9c3b240ed8866048c96c91a5085201cc59885830a4a30a407685570f424f02598c5251661048e07a85830a4a17640e3929d0246180c2ab80970f4a0fa46b88c1b054625ac4b890eb90f61fac48590cb944e440c5294c1b9572299453b8fa91a22306c84f50c7a84a0cd452f50a980622ff214ac31d052942867e58d60a0c73f0c2e19062a0cb1ab43e39000823b424c5bd8c5d017a04747e186031ea213e413992e8a0771ab43c04b898f561eb43768b4e92131b2c484439b8f964002185c243232509be3778e46825f10a43b2906514ca29dc21b8aab083614e42c6826f0ce61ac434c8a5115660824114861321d22e240978db71202012443c88750fe20cdc1928329102a02bc1cd80e284df1634214876520ca29dc21b8aab0ef61e043e38fa915720e4484f8893112221bc44283251eba0c9c0fe8a5101a21bdc2ab8fc320762d3c3d285cd0f423e041b4828b0596) (ReplayFast.packedGroup 6 0x25925dfc533177d3866150938e87ab1c341ea87bc9bcb452475c4d8b8c323fda6bdc52b0a52023468cc4371c19342e22684290901340e9a58aba99c315ec824857685cf0054126942881ef0b9c07b4cc9947628bc0638a2c8123024454b4201898646941004ca18e3a31e638f8014973b4c24338808f01112c4e29a8b118a6602323facf5b0f7502463408a9a811f07245ce408d811a0244047801484e34a4c4a0893f17b62e5c3cb92b71525080635a8666808b0804022408ba38a022a100c6df011625045ed8201157d022e3b68abc808b01141ca86970e261d3c3a882fb04e22afc3fa808b097a1af23faca6514ee38ec63c8f4e81171c4c34b80450ea20c3c0398271157e2af418682fb0e9e1c8c51089ed0d7e1af4273801502ce1db44a0894b185a1fac3fa8b11070e0e3c0cc819d07f204740eb833f14762a1c2c7808b0aba3e345b54b118e261af435f831f1f1a44ea3fac3bf242d09c63898697008a1d44187874f0d7e1af425e80731702199c2d590d32349011634b87130f921b7c35f86bd0e362e043338ca1047a104c02280150fea33240388b130b5609c418f876525e62c42664c6970f921b7c38986bf0d7a2e04333823d0e36328400a87f5043e0e545328abd00e6218c53b8bc91add1fd6209804500de01b40b291a50b56275c2e487f50b720c7c7794b11952a1b7c35e8abd00e64cb425f84bd15423d54242851916212c4e389806f0dc21d4c25e8c6892a305a42de439584860e52251d071152a128c5898950998b17bc54f4ca595760a6c55e4c89952e1a0c5224c7395521a0c5274c2995362a3c51a8ab70bb6075c3c48dd2982729f43408a8096df38f470c4b63976620aa57ac21f0d1115865cb8aef105615847de497d83de093249dc80916de06e249cc5ab0d8906f60268a0b023235ec0de88c4926f3c24177824324ba2d1c0e2834f08b24c52316d2b10c5923c63b18431261d239601c803b066e271246ec7bb05c21efa16cc8570fa6057416c488d8d52317a420ca651a46295a368c6e50f5218fc2658ca4899b13342aa45b3812e0fa2155c7c305561efa1f3cc730a7d0f8e183868304c50dbe2b290331e5618bc2cd859909ae057c201883316d2111a155c78d0e022a6a0bcc5550aae13342e9414b85322d3a0a3c58308a61a6462e813b9ea2131206acb97113247ea053c8e911ce23045cb91fa802f177c82d4015a5f205e449f8b97002a1bfc1b78af4802b0054053814a802b006400b80151c62021c97c82ab1272035400c8015002e0aac49c803f1d8e04ec872867f25f21dc449f8b970c9238c41f387870f1a1e3c49b88e511e239f436892ed0a5a1d241f18c290bb21f0c37f87011ffe1b7c97186bd094216cc1b192cf0716051c0a2829927d91b4600b8019002a157c368893b0276439401f8ec70cfe4be41f3875b0ee2251c59a8c3705561e3c4788e7d0f1a23943c389370eba24fc5cb8939129223bc4a08b9f11ba223471880870c0a17943e187011ffe0d4c36f92a10f5e3a0c37acdf50a791b4600c8015002e4be41f3878f11e21e344728787126e149c6f2860527c50f9e01f8ec70276439433f92f90ee224fc5cb8840855700fc763813b21ca19fc97c8771127e2bbc8d542518dca43fa09dc03525f103561df83c707ce23c201ac03f1d8e1db449f8aef18262d8c3da803f02760ccc1978015002e00643c688e50eba0dbc155879519162e5c022808712fa3ffc06a806902961b4432980350aca0944976413b9826005400b80190f1a23945b187b5127e2e5c01f836f247a0aac4a587eb129223bc37f8045010e24e473e8671029601a43808fff0dbe1bd41aa8f9903ae0fdc09d860e982724fc5cb836f18250aae00c8017002a34641558787127e2e5c609c019002e00547188087247a32543df8e7d1a0624e25b1c36f15ea25ac60b817895eb38c400c8017010e005491e87c3077e0f3449c83e79cfa0d4a1b7c019002e0054155c5d90bca177c1f3428f86de201c155828e9227144c7ec443b913a252468d40d58d2e03520bcc03f0eda3b1a063c1b90bde3eaa01fc017002a0064063802125f205e40a58701002a005c00c8179007e052a0bcc6991a1500fe0bc92ed25f21794302864916c61eec4b588fb15ea05e497680c7002e006400a8045007e1d7c2888519127623942c684c50d4a244c644843b17f92d8e00c8017002a1e1c3c6878f126e239447880230a4e170c6f292e095eb05e497685e50f7625ac4b488c711ae05e497680c7002e006400a8045007e184c60986a5098a164c2c68f9919d224ea0bcc58702f1154e2ec882a82f3005c00a8019008a38c42be8c290a5a180a063c019002e0054063907316c5031e00b8019002a011401f86ab018e42e49768605198a163424392f9086633244728527032e05e400c8017002a00fc71885c30aa6346457a909f1f3105e6293801519c2155c0c680d102f2341c68c4cc98032005c00a8cc50d5600fc022858d25f2122427e92ed018e362c85c4cc5818e42e497680170032005449d8cc50b263e6463d92f8998b005c00c8015008a00fc35580c7217233242448cc509fa008c7cf92f91b173d9c6574b63802e006400a80451c62021c5b185870046180c2be4c7b81fe4a547a381e49847144c6c58cae9813331c011454f8d3e31ea063d0931f32075c00a80170032))) (q (q (ReplayFast.packedGroup 6 0x183c7028d40a1cb4b2c5a786fb22d1019e033807b045228fa033c70100cd23162d98fa91189435e1e691a69e273c4c572456f8a622d2c2b78d5898b7316c57c50d3950e2a844898a3aa19714c43b187bd05421bfc46285b316112d665ac8ab0968b2d1451d50b980f628a2850ca3915f22a12849ca3914c62a148998a749bb30e9c5abcdd9192d03b6353902b01da09de297801f003a3a742c3844b06ae15dc2bd81c716ad03b666180ed0ff602f417580230d4e40ac74e85870dca41f431f8277289210d48d2813a81db1a9c07d80ed011941ee57c8a32917b08f48c947fb88a63edc5a5853119c11fde5358a67231e28a2180c8bd117e2bf43fb8301009209a44258c2d0ff541ce36f86bea0b3177c53d50539532144c53f5043948a144c52050179456144c5174fff952a14645504ff7a3fa2a1a175c6ab05d53f7e71d8a69145a295c8508c949fa33d7461a910285d71b7c1754fcf878e29aa604c0cf011926be8658a648237360c5194041823601023e3d053150d1d6654685ef1531119652d89af14790bae3e387a90f5606743bd82eb00e60b0c3ac858d08ca30247d542eb8f8e067403885cb098e0bac05383b499c3161c34c84531f6a13e4670413d8d4204f20e7c60b039e18223d6c90710c613cc5b545d18f5a17443d54fcb9fbe416a375c6eb261504ee09d84c50aee15f404a92a89f571ea47e887aa84d709ac9814f9f8dfe4a8a7ccc537220131fe27c8604959731fc07992cf09562d7427980a7159531fe361944912aa4b3c0538b5c8dd71bac3d48b3f099609420fccc7f068e07e418fc31f0119175e12186970bad04561aa81149e8f0114559493399aa29dc293852512663e0454a8f472522084451d907d0c82190c55f86c70a8e0e747cc86d712ba299443d8d129e8f29dc2938f811e8e2afc1ce8f8d0d8e10dc32181fd1bb23e663cc8abe9f1b18fc320944912aa3dce5b584f30d7d3d1e372907d0c7e51244aa8b6b09e63a42478caab11e23a0c29389331e1e3c6480b8abe9e333a0c29389331e1e2a843c48eba9e1f0a8431f899b16d646b275dc3a70d8e1b747748ab915c6258c3f58b3d077e333e7568959831e386a478caab0a724a441ab8a3b14ca25648808765063e023421888f10c7e333c77490450b8a12a48c6495994ca1d8c293852512662a54150821101fe41f432081fb157e4a4c363821f074e256419b4e83a2021d947f5831f0862023273ec01f0036499c33086409b471c5438b80149ae319e43fe907b235d356e298876498371a741ab8b2f8f961df22d9c0950b652c8e3e9841f15f92c7e141846b08ee41da4cdc6bf09e61b0a4c0c71d1e1d2316297852d09871afc36284c3095517e67b98c948a6314c4297808c8b9f0f7c2fc41318d6204c4543858d0f0204c454392d714ca1ac42c6877b0f8e02f454a835b147603fc60d85cf17fa3f0c219842901a2345c59183bf1ae1173e82c8a9482631ac429c813106ae0d6c11f8a651476161c06f8a95164603fc71d88d909ab03cc7aa41318a72135401180f3137204c226ac5391d3a41c47aa853909aa008c37b85ce81e3164c02686b101e23aec00e88c5012a117426245cf8a723d1a26ac53913724e720f6c6130a261e3441b41378cea46f207dc31f165d029e07d80a701e6173c0f687c709aa266c09b8981145e3d3c0eb875d0c1623ac4738829172e20c458f87bf01ea0c5c1ab924e930303cc2e781ed0f8e029c07d84d5133604dc3c68d5b0a262be44de89810f1a157c2c38ad5201e2c7c485896b12d2365441b88c103d216642cd8409035602d47e7810a9ab7230c5cb858715aa2c7e64a8b1e93372a84289899b14ca330e1ab8e9c826f17642ef8a9b145e037c6618a99026e2be42878fb4826f075c4668b9f105a23a409b8611008e368a661c0df0bbe075c4ea8a09133217ac2f487010b0e2b543cf8daf20860e941d18cc30a7e23345cf87eb11d2102ca274cc38eba4af434444d58de2029a07dc0a70de203cc53d85cf03da2a1c2ef878d0f8e2a0405380fb11ce2e5c65787bb14aa1c0418b8e7c81f728ac0eb85df0f1a264450089cd19f2161c281850115aa29541e68caf121625c407d87eb1a423a0c1fb40a781e6173c0f687a50f8e3d544a186f7273a135453d8a791456356c0eb80a714a913567aa8f4f19860d9478c896b118e33a426a8a349e33348c40483bf079a360c58f8a3506ae3c643808a32814f182c18b80a69ecf26944f08a9b18462ae2793c38b070a07041f44ec78e02348a73ed09114fd22d626091a489ab1e347ed896b12d225bc4638c91118223bc69c8b151e4e455c2cc8f7f0c5e18240af84d51169330e6c18a2c98471e346578c23121625ac4b48f9b084204146488a1a963f29646fd8a2683db202c0f6436f81be075c661854483db07b47638e7d0f0646d45138d5314ad07b63c1880b06de0cbc7638e7d01e6250c58f8d83145a28bc4c089f1137a128c657878d03da3e6a7a8cc2b173e47e258fca33163e2a321b7cec71cfa192484a835b101603cc4a18365273a3d3c3c68c9512d625a44b78c91118223bc8ab8d7521660dba7a7cd83145d3d1e550851327393b1e73e80f30f0646d44058a2b14aa29e44a18d5a9d070e9479a4e7d81e6202c7aa4e3d81d202321cfc5eb073d0b6616c8ad89653497c594808c96632cc45584e31a4c6) (ReplayFast.packedGroup 6 0x117c70689d70b7e176425187bb12d625a44638bdb0f2e4dda198c0df0661045601a80210dca1b740218115143e11ae3e59046850b129c38e89391d01045601a80210dca045437b8aba822b1b9436e8115050a2af208ac6c70dca010c12386dd0f2e255c5cb86e70dd241ac12a864908d629cc02684bb105629841aa80a5022912ee2ec93350a5a3e8c120c241024911ae37286dd050b1f2c702411584820a1201ac6e50042010c12386e90dce11ac55f8a8526b641ac23f925d189e090427b8035276a497421e824306aa24dc5499041077e045223fcabf048e4ee4531876d127e2e5c57787bd06661bfc10f932288d71b940218247237d09d638e84c480431b9436e80430d8e008413a8767157e091c97d938684eb13fc67a8a7680431b9436e8043048e1ba43638275156e2ae455a8a710046474403d852703c2255c353839b172e4cec9f78dc9221e008213ac6e500861ba4774827508d6008c55e9407155d11ae95884ba84eb09d437280430d8e008c5418abb146e037c15d42758dd2010c95885270dca4484363827486bf377c55f427595762af45398f85155d05b60b6808c848f38e478d8a7483c3149c25484310c59043e5338a871fee043a0d2ca9514ae29a41e9810f873a2fca067c511021d010e02181a501e5010e02185d91dd21b9c36380cf048e2af44b2878712ae2e5c13a83170bb205bc3df8a17077e078412b819d093909d655e84710f7d091e06786c71da9084670d92f516990696774816f0dd20692067c6e50dba010c774816f0dd22adc55d80cf150a069629392b1029b16f42548149863e1d92067c9e9157e26b42ec817f0292033c531876d127e25245cb8aef11de35fc3058609034a33c2067c16f02920e3c70c85d9019d05262ec816f0292053453180cf862e07849ba8be5093a2a4c0cd8d4d177a03d420d80cf15bd053650e89e9157e26b40bf814c83c305bc18b85cf002a3bcc1f0819d071a1ae44a891eb162105363b6894b0fd624fc5778b97128230b41e683251afe0ccc63183f5246a07840e88bd28293386c15092f503921b14278876d01123fe44a081fd18dd010e774816f0dd21b9436e86c724662efc021831f048e386c70c82a1077e0e3c0ce8199032a16e42dd852d094e1ad46a48275150a2a4c55d93431a9a03d41088275226205340a4847f08d60134333822284eb09d455e8bdd0ed909d63c38bf31dee4cd2108c35f042207ec10f82750c86106c29a876d15762af41808a608a6b250449f8aef0a6a298c6058abe8a6b2f6c5cf8ed12671091e774816f177e0c7c37486e516521f6c0468061033614d412347db96524dd425385bf032205dc039842f011914162888bf6863f0c7418f4125824a00521ecc3d91dbe1f0a236c0eb0b8a155a0a7c6130cf23ff2088c2290cf24502040c6f714960204556814f14be08a40888ab9284a0c069138332829f04443ca9297154a0d645258081029e2a6c8a48022829f08244f1411182222a3c3789403156e2ae404083011536177c3c68111151e1bc45258593155a11b408c8359252e0c5c0a7834d18a62a9454083bf0ce6184c1048f6f12d21efa236cab9155a297ca12938d1b222c820a7c52502320d6418b8acd029e11b462943018b26096e0118bfd20da10cc96741d99196327c58b4111956e020408880231536157c9a88a81155a28544f089a515724cec3c6909903b2297ca128da5271907667ed859301022ab40958a1513c226941ac8ad5252e1e045258aa50ce60824309940908460c042828f2b11d2239c5d78b97122d04462af859301020764552825b06b23ebc56a878114962ae499d820927ea0c5c0888317157219cc5568c85011a1f6c3b282a10d8e1e8c2938b55070a23dc1df8b970555044600d81110e911f6e04682a113361afc3908d49203515d65c483b113262d3c3d445618f1a17e212dca5f01022ab42af81d9154a184c2c98ab9284a4cec8d98a9b1f862ff483680d108660e3c967832714e221ac2b0943c83b3164c0408aad0e5e4a5c4ad8a4b14be509455c933b0452364c1554151938e10dc3d08f7d17c50206040853903b2054455240819ece2a0203fc07f01021c3a0eccab90aea164489987db06b2297ca01868d151e076410f8c0b10f625ac6578a9b0a4e3a0a0ecc68d1cca19b48f386ff087a143c47a415184b633ac52f414f869a05440a78fbf01d6076212dc575150237e455b933b2266292c104859115722a3c09589e1134a4aac12d838f074a41b454d878d195e46cc485896b0c2a185c082886f0fa23eec194506d8b22170c7e18b2581d64b0212dc209064a469c438886b164a2e5c5778caf192a0ccc54d875b04b63aa45fe4f678a722ae42ba8a8f13721bdc99d835927ea297c0798f669bf3411c659c7950f952e76104906c968f0e9c6fc45758aea2bd634c8ce08aeb07ac2ba49e38f1237622baca5f0a5a2a6c55c92ab0f1a116e34c8453188a19b437f8af483d70d6408c81eb0ec632cc29841eb86b2162c5058acd03d6278c2ba41eb8b162b3422d8a0b039207ac5a3831906362e722bad3090aea3a1a4dbc1c9136d45ae20d90e8a2d31a648afc4531a4e14c4670439b817a0e6a8a4c58d1bb544ee8af8a56a26716448284ce199c2311287fd1b1157131ee5338a2914a631ec5344d5986ae3562834c19920d138161ad90949a83)) (q (ReplayFast.packedGroup 6 0x322c5cb85e70eba3b7260dc4e505aa2012608c5df14ed301e0688c0897bb501466c8afe96cb0f4473f4b598e124e9a598c5eb24a109662f5924c80132e7c004825896470d542c481bc962303641944adf8eba1d7c7b74ad7908e08d2566cbef0c6618c41018b22944b1a0c1838cfd1b023c2c402890911f1278e2c091e682cb01040b28c0893af05ac3b249cb96ca14fa116d3e50459262e8168c06930b3e44537495b81de4c72191c68106452566077876492a7427c82243d58f1e0f5249cd165048d24de29390628f270c643c949338a624f2a236c52708d9248e70e831e8b9f0c5c2e7452ba27a2c4a18dd30d01dd05ae294831a81df0c64077408d82d602320b2c165011905c60b8808c823f047c04640e581ca0232073c0e7011905de0bb808c8183030404640c38186023218dc52b011902fe05f808c81df0c6c04640c981920232056c0ad0119007600e80ee82f700740bd401b803605ea337ca2f0cde28e2469c44f0b1215f201ac035133520b65378a3f14e23f246088ac48dd328d451290bd145112d69498abf278e06943de40358dca13fc55d8ab1105a008454f8a850dba2adc33d86c70ed2251c7278035096a4f1c39840358dca1b7455b84ff15762ac433d8769127e2e5c4a38e4f00423ba40bf86c7006917862f091d6806b2adc33d8a9f143a27a44d69293157e4f1c01a89790dd21cca416c35f0b020d7c2928ee9086e26fa25ac513096a32a21afc4ff0dba1b9401088d3156e2aec558929306bd13fe36386e5004207dc3f181b309fe248c4168a9f28822222416c7891526234c4164923950a1e2453d44ff89fe2a1453d8a790f2e176c4b088ef28824aea27fc4ff11a61e5c4ae88c72882250c57c8a2d15f2176c51748d3953e176c54944ff89fe1e5c549882da88232aa27fc94312ba231c27f944121411f3e0408c2889ff51043e741b38fc607dc35380211dd205fc37286dd205606cc27f85870dad1dfe0fe8b56836726b455b89e9143a2a7c5428a390a26463c4668b9f105a1fac47484bb1062360c308858715aa06cc2ee850314c63cd43bf48c5a28e2cc227fc0210fc607dc353902b0d8e13fc3e7c6a71c1225744638d85145e405c3c48dd903fa390432144ff83ee1a9c81586c70dca00843f1827704aa29fc53d89cd145613fc75c878903ae33044ab896301a61fac79f8cff14ce1f3c81f81489113361451747e383ee1f6e35386e79af6335231ec07b14d518b63dd905b270507de36e86e5022a012e2a2804b0dca00849498ee90dba1b1c0fb8ab715622a7c52793c726b619f46d88da712462e5c69187bd15260efc667853083ef151402580210dba1b1c94b862d0dce07dc51a863d15351b9e54c863d146507de352929700423ba40bf86e50d8e01ec37387db0cfa07dc512895d01be0e9c463886f065a3f5c2a147db8e024a5c9498965074e48e44ae89571d323a5c4fa89851382291451288c7172e037c2a189790f7a12d4374c3d11e691b9e28785131b6229aa31ec0df1c6118b62a286e500424a4c36e86c7150229fc520870118e916c60408a348a8b012c01086e5157e4a4c36386a50a8a3c644994545a52e28ec55f8797074e11144ae41f1948a310454c41e1a0f629fa07dc2290601012e36e86e500421b1c08a8545009603ec0d2c5b1157d03ee94980fb1b3e1c041e68c75147903ee4f689b114422acc5288a650f8e2a1c33e8d33079648e41e48eef01b21c0c444404b8dba1b9408a854500424a4c3638223009607843f18a5080971b743728223022a15143638021009607c4215831f0c7a4a4c07d8765011a1b9c150838f034915163748ab683e31b1c36e86e500423ba408a804b0d4a3fac32181f303e218b411185450dd32ae40408a3522a22a022a2c6dd0dca3ba4363802100961a947f5864303e607c43168223252615143b286e7071e231475646e78f32255c4b18b970fd6432c59e462d877e256474a45458d8e1b74372802100964a4c11181e11d7504563e58bfa8097254c0258e3b2526045229ac1bb033d13fe54289e314f512ee0eb8a38824f4564093447f8b1a1562160ca8514f6299c1608a2a850b17bc96441e183c21c043de896912da2f6c7278c9903ef259452741e1956229743ac8d7c834b3ab49b78f26827f177c54c41158f2e32744ae896310f61fac4c5870114de297409f8a4881bb2afc53180dd1525012e558804b1b222d62074cddf156100d69c28abe80431b9402186e9004200d429381e1021e04540748abb08fe4d6a08ac0350a4e1ba4958912081d3010c37286dd048e1b1c074939f143e056c9fa8a3f15ae272a074c6e9006a4ac429380210dce1b9483580e903ee1d92074c6e9008600d40f092b10a4e3ba404680e921a9043e8878dc9011900d63728035022a043c55d8a831b0a28da087c6c70dca010c08a80210d1a043c9ad81a505090cc60ad8a52850b29dc5438331147506969c890b912ca037c4ae88c710de15147eb8d9a821f1b7437280210946010c36381151836161c14281a5043e043a251c7cb16ed06961238abf26864ee43df8d9126f1043e0878a77150e28ec4698a94821f091c3cb895d10f6043c2f2913b241e29a2087c79712c223bc4ab8b9712ba043c0d28fd51e650a1636e86e500421ba4021868d050a1b1c08a8e8d007e306c7748169048e43cc33686ff0d6a) (ReplayFast.packedGroup 6 0x1bdc51f8a771936179457d8f9a88a30544538814714ce27f44e48795048e11445368e77074e2b947898cc116ae257451f912b118e4f641ad80090ade2bd2228c795048e051c53383a70f362d5c4ae81fd118e190c20d84510b164f62228c72f147e40dc53b415185d629d4228874d02a229dc51486e70e5e40dc51f474d801205445148a6d08a20bac1238a75168e414451f46e788a20024349927914a511462c98a2902a30bac53a81471b0a299a0a3c58d0dce05440048451009e051c61c8437138e1d348cb445182a21b9c027800908a2051a373c009028e1a3437347fb9af6479a0a3c7fb14ea0e9c0a38151145250044b187eb1a424b5c71d47fb828e054451480bd14d21f8c96b8a52828f054400481470eaf0d744dd414782a2051c53585270eae258c58c810f0b1a12a449b4757828e29ac2938e8902a2013c51f8a6d001221d43fd8a750eae0e9c538832d0d2603442c68fa7206210a4087414782a2013c51f8a6d028e0024124816b0eca0cf44dd4147925a258c4b88b1905d6002434c81470cd229a437f8d2314ed2c66a008a74925b00243fd875714e21a4c5c047fb8fd605441758a71060e387c53b83a50ff51146346858d086e121c2458451133d236610f8b8082a300240a8835913751d5e53a82471e2505460049133147e054453a8247168e0e9c3ab8a6c82a300248998a3f05d629c453b8e3b060e054453688d90d0614043838e5318c505467d3859102a1236652983cd001244cc51f82eb14e20c1c4c689fd139229b474490d7071e0e8c8368a6b1eb632bc2ef896d12e2365472787eb044a289244dc59104b91fee51481d70e46163400486990ef61f2c4c689c904aa0c1c027814714d2179488e8a531136236427e8dcd0c1e1fec49b88eb0dfe29ac648851917092366004814714d217942c686990ef61f2c2448d0b087a4c64287852702d615941248c910cd225ac37f87f491370c1c0eb892d125e23bc3f5860f16323fc41d1889a8ff71cdc39a86830d8e271c536421783de085a0c4c5eb031118e600482eb14ee29c429c898d13fa27240338a6d0bea29a49a785e50c7204ac37b89b91d1228fc1ac83070d06294c86b8afb071e0e8c3ad87af15fa1b1c3f886330092375c480463994ee00242fa8a690bca1a641758a710a7228a463d8547147e236407a86391626349c743843d077e3b2c60c8ff08c73043c226925f0952199c82e8c7e8beb1a642968ce08a8f0c6c848406780120bac53b8a710a722d7431c8ca3071e0b1403387fb0dee31ec077909080cf07f4004869914ee28fc10b830703e6435c7178a5314d24a5c5148e1f28ae224a025c5f517e900262a3802314d60024391804b1452075c53b85df1c563272025c6f700ce1a942a3802300963e32004c0670a8e008c5358a67131a27f44e48a7105d6304453a8247199e4a5c53b8f2d001225a2667c547004629ac5338c110a2640d2655c1fd0a9d327e3528c5e90fb03d42b6454790fa151c03392970b1a10dc352804f0916121c27488ed133f132462f487d94de151c51f887d14e2294c53b86898e0219f4344487d80ce10dc47645478a8e29a405e8a75074e019c12387579fda2d5a2a3c5470eae0d6c5148a530fc7447453b475792ce019a2a3c0670d4e1b5c2a380ef086213fc31f454780ce1f8c31f85470ec9019e64f899f14da1d5c53b8067199e28fc6558a6f14a608a433c8a6914ee17941758247131a27f443d8d8d21be21f46b28107020a283c62a4ccf94a629a41758a7522ce427c5144cab94ee1d5c175899f14d2091c2f29411193f019c2c6875705d632ac3ab8a7705d629d412a8e891e75267e3ab82eb00ce267c2c18c9f195728fc231c35708c5327e12a8a75048e3a246ec499f94da1d5c1758a7514ee019c53786db147e19e44cf46db912e1b6a4cfca5300ce29bc5368229133e176496c8b53087a03d462a890d110238ec19c499f94de294c11480670b0614943ab82eb048e29dc536899f01ea15ec21e8c55166a25b4796499f8eae0bac123887d94de294c1148a771c7649a4796475794ee019c5378a71259a1c0453a899f14d6149c2e1875710fa29a42c1941f0952256243eca6f0e021d5c03385271b92170c29c8a6d131a27f44e4858d25ae2ff47e18a3f085238f41838e8901ce4b042128a29071e224c58c475780ce29bc529875710fa02f4514911d14d1267e5368a7114de29dc2ef878d0e021eec4b58d8d12da393c4b788ef14de29dc3808675204226344fe89c90c1618240eb81d503a214045148f350dee1ccc51f86cd21be25fa033ca67004629ac2898a7700ce267c5144c999d8e07b60f6896a80cf008c53b8f5b14ce29ac2898a6f14da184c03385df0bf1019e5378a5306b2019c53a8b5b2599019e175806697d316443c0487d86b6008c2c8846305871644236835b20da2ff47e189a320d20ed401882c31ea51a261e6822916421a2443e875b17d1019e5388a6f004629ac53b8f5b193a25ac64c86f714da4a5c0338a52993b3d6c2ef862c9933299c0958a6f14e219d4309861f131a27f44e488fb109a21bc09b86f7147e3a244fb8b110c6a40246b84c75843e302a620c20315be45da146c75d051930a67ad93670f1e1d9c61491ff1882268c0cc87cd171131062e193329853170c538875b0ece106c99986c7004229b434091f48bcf)))) (q (q (q (ReplayFast.packedGroup 6 0x8c3e38aa1150e2aac559861314a219e41048a21136227b40fd8abf05d62ae404c939f0ac6244c06b832f06b20d0c54a8f5528123f6c21181d91aee253c7a888ff0746212c5d68b151ae1076618382090d9a242457e881d0fe20124134884b109221445cf8c8b11de2c54924862f0211035e5288307155619e41048a21136227b453293d304522d0c211826303b2212c4288c2b11de035c6bb409994a22aac04d8a8700461f1c0fd8abf05d62ae4110856306b21f1c543856314a2088455986130cf2082451089b113da4e7c4088f6f068623dc473884911a2241454a8f551aee04dc04c8b7109d9088655986130cf20824532881104523dbc5ce884904c624143948d9683f71e5408bcc7b168d026e5288aab0412026c1758abf074e045c63d8b56822f026c1758abf1556294408b852725262d1a08bc6990136331c2268149273d026e34c8ba5022e26ec04d876503f6056c0049101063e11348e141fba6320cf4877409b822e2e9455c8699155629443b1816b03f633ac1248a3b1d020884004839101363d72110c2a109de264c64e41fb822e05ac3b18a5115722e94680869902b6002415082f30f464b3c43991ad0d7e10cc0fd8dcd0387199495241179572294434c8aab04120884229858704ea31142fa866d23861c74869821f187e0f8c08b884b0afa30b44db81c31eba386c0044221950e2ae45288aab041228844d889ed152a41c4222812b19d629949cf80f315423d547ed8b3d118e21344378b151a720f8c4658221235d2cf67ed8a51060e08244d889ed112623ac67e860b1e56140c2808b3d07460fb47858225184e0f8a59eca510d060c1c51089b113da41bc59e8f870792212c4028204888b111455c4d01a0ae3e9c8238445947634040798009072211144498fe09a0341c47aa939c974b2afc3e58ba51f4e31ea31dc5290aae155407589a30c7531ee63d8f1a99ef056c0044bd7845208240a7908282a714942c585752766440422c92d917ae470c0e38775032e0b9c0a9897701d6268a67ac009048e0e743264cf1829e241266cc9a71c3133565288ab91556461c55f44ab8d7e1b0c27984aa999f0c5c6d88c8502d646b4150899b0956015c64e4ca39e821c823aac7550e6d0bce1c28fa91e4e0bcc3344c9d870a0f841ef801482a30bac1d388ed0a9e10dc0fe801116ae054463dc0f3252531e602784e882831a9421b8bd9028243da07ec0fd01f22b6a61ccc3921e5319e6a98a849873163498b843702d607bc3214be986b22fa2611d105002d288e2d88a9b151e297c511901891a74f1c5584343862e04647f387490542352446992f506852fae346863e96571c4c35f499f8c3e1d9c7a186771e8d22be45783470b7216f42788014915f05d459547479a2e1d82274c4370d4a1634245848709d2267a244cb7b08a612241a287470cd51be634e8c4e8dd3386c697893d02ea31e22f8c78d0e0e17c46ee43619fd6190c31f81ef0e7a3992096c76706c20d943b68941127e252c0968c2d15de1fac6798e3b135e056c6b781fd25a6087c17d8deb00d20a02096c391128224fc4a4894b185a2bbc47787eb16fa33cc19388e5025a289c52f80db1a420f140eb83c3115d04b64a08c2d19e607f449f8aef11ca0d941c8832716fa252c3f5876706c20f046888cf71ade4b4c0578187025a087c17d8a2f146a1ba43c882810d3a1aa49aa8a310c262fac6c585131f61018e03886f900c530660ad8c1181e600225faca9b231e16c25d2cabf15562ae47898a50970b06641c44223834a088a58cc2f71e212b9651780df14f52b3e03d800889df0c5c6d8897702d646b415084ef1a9200549958e86958334f43aacdf71a4519661fc82fb0ea919561e88eda85bf196416f865493970f445604937a3e61e6a496c44b0852391247ace85128120fe87589568fef1a5c121866a8fc717f42fd80148e9f3644656474d81be272a397c7030af615dc08b80f68e072b3c29846f38bee4a0a373c6950c7314243a741bf92ba255c60b8b970eda1efc2ef8a9c82f705ec0df801a82f703140df817a8adf1bcc72344ed8c12182c25b8d0081af1c0c3938d6901ad051e633870b245104eea11876880cf17cc1e887be8013002409d8a5319d628a40a38a6700ce29ac53b85f51a8629a2033c4ed028e299c004813b14a633ac514859700ce0d5c74487f70a57037c5d244ed828e299c2898597001204ec5298ceb14521a643c085871eaa051c6c18a6680cf04ec529814714ce4a5c5148a7700ce3c74535406789da002434c813b14a6051c53380670a56069a276ca77048e29d409d8a53252e28a4004869902a2051c53384510b0e29a433185e51aa111463e58e70834f008408781a70c8109d634c81eb0b0e114c692804f04e904ee004869908a228a409d87e314d104ee2768451065e0544004858708a604ec0278273232513b6228832f028e1e0453b858718f51146228832f001229dc71d8af50a5a3d6c22d44518b26051c533800908a229d4197934f14d204ac3c0877b06b629dc2f28fdb0ade1d6c276907d107e1bfc38f88f512fa3c12276c009131a29a40a38a6714ee27242f28c2314d605445388a3f060e27f45368e890d06435ca0483a30836108c3fe86390fe6171c3d0804909da09a49528849087a322c765456f828e4d3c534815114e2299c4c689fd1392) (ReplayFast.packedGroup 6 0xcfc55c81d30a4e170c55f86c901fe16448998ab3025223ec586841b0ab20344660412981722aac19f8ab903a6170c55f86c9025103fe19f80b903a6170c9588213144215345558ab9156619d451d8abf14ca00443e580ff10162a5207fc1d70d920a944f680ff1c1233048db8c6b12ba257c06d85010a060f2c47d887b1c9e42222a6c33f03a6170c251c7cb1f4d074e25180f314ee084c0e9454582621f2a251c01100461a6c2c98d08867f0044356833f1a12164c1758abf01e62a1c51d80df19e90cfe2e2852705d62afc1098a650022163419f835b1476075c1d383a109462a542a282471c7624da2a2d2b1063e124c1df83e507d231ac07a85a516a5124e958854d2312124c5a944a38a4e17142c6801104260cfc1ad83a105d62afc51d8a65199a052453b43a1885209742ac433f8022163481d42138022084c16cc39525ae008a109c0110d62084c00885470045084e00883570b862cba08ec177071502e616c8213023a02e455f421380d2084c008411d823a0b6419f808b00464ac410a8162867f0044045411d8e461e5416c8a21067e2a1c011811d15790cfe2b792b085b3288416c8abd01161c8c34580b9157e04741d38a870b8a24e43bf89b2823b2afc4f6876d128230b419f811c85b3004435383a1157e0b642518a871a12164c6da44a3a56217147fa42d980221a9c1d08abf0f96128c7028db50b1a2a1a162c31f0715084e353806881732ba437d8213005a0e8416280b9273d04b634b8068811704b416c808b157d0b660968ab9157e1b2455586c7157a0b6401681fd1cb9125e347806885b32afc94991be82c70084016412d82c629dc3e68abd15724e7c1c88545150e1db44a0893f185a230419380d1171238b465f8aab0e520b642e191ff0b5e10a4087812c85b32af43b6893f128223044a488ef185a33cc1c883270e52080c105868112961fac1e28947166a221451089b113da2a847c0866f0bb23d542ee8c5d1566184c6c5849705b119be550868101a226c43378a950b02155c2ac8625169e01843058da9057a073451d84510226395a337cc8b0a3219ba394cc8b1362143c2938c21210e2a847c0866f8bda430440889cf0b31151653b8391157a1db44a08c2d064e03642a28aab0ac71aa4368454594ee2af43b68941185a40b46798ab9144226c44f686810a76080c1a08b9f128a36ca0b1cabd1572158c55586810f9a28844f681630aea2a1c3e38ca90ed225045cf853f0a8a3e1c895838f1b8249ca2a2c7cd02c615d43e38a87157a158c55c8aab0d021da44a08b9f0a7e19bc06c85448cdf15d40708a868a8b058c2ba87c715561a045438ca915420d9451089b113da1dac4a08b9f185a23047b58d870a7631042a245638f9a4b2c5ba86d1259e2cfc26586a904a10b4e16987a88a8b1f7c3fe88350fae0ffc81c44ff97be1ff2276cb13033a06644a884a91811121e073855888a3007c2554445858a066403940c18a4e1d940f980c11f8615643e580310ef510d62c9809a867b452c7b142858f760a143de4275834e28e40d28a6315261ef407f896b018e21ec54f8d131821088686f870d079e47620d6c9651bca255c44c859b0d9225944ab8b9712ba231c3dd87bf11ba1c1c0d68ad911620884258842109290886698854301622fba0d3d29301e6091a0cac5df15350446352827502223c7c1ae915f0441044619e81d90d4a044401180f30042069c7258b131a4e117c228411180222b3c0ec9293067a0cbc13a86a5002236c418b853702223fac36384ff1dd2106c215808d015a03242e7812503420f841c683870d6e0e3c0ca8fb7039610f42ec8943090e250c21a87bb11ba1112243ca8514f239843cc4445888a1e644ae8c91090e27c45168a350ada1c1c7494487918e44b2222ca93147232345f3443592d625a45ed87990cde2a14a2b8a92867b09d40ec86a500220d7403d800901e6044427f87cb24e10a161428dae84eb076423582218d4a07ee0fb80230223044432041d98d4a30640a8d07d0dca04464aa863f1ee61b0a04dcd39083618249358eca813325ac4638bed1f350046528809b157202643528011060e044432081fd0c7e10ac21a80d7159600247c68391234e008c71d8ceb0bea1112008c0990d4a026c088864103fa18fc215843501ae2afc4aa8011001203cc25541118132026c06b8a870d8e1514372802108d62afc3e392931476316c3cb40d78d4a3ee408a409b85d62afc0a8809994a22aac04d8ab30132163406b82eb0d562afc0888be9009e4e7c3558be905d62afc1d3858d0ef608240ec841b161e43a20ecc3172062122c68b85090ec2173c1f0801482230e9c5558ab30c26294433c820914ca3bac99888710836213c59a81111a1a011c21e848681af02642c68aab01362acc3098a510cf2082455c8cd5060e035c0ec8901121a35dc87486c70836056c00480cd14ca365c5eb86ff1e1a05aa066c317019a1ebc2aa8873076605ac15089a71336328a066c5cd169e0ec406641d994a22aac04d8ab30132163466a8ab9060e035c104885310ea0f8c7ae821f04520024532857503b217345a787a5019b0a6406641d98b1a07641c792cf065a10cc068855c83b30c5c64287af25821bb410e81d9258e05aa0eccdc91c7a155a06bc6790412149c5fe8bd70836299487493a912023dec00440998136)) (q (ReplayFast.packedGroup 6 0x1e6c2cc859b056e12cc0c288b288df11bc2b5c9e513da00f401c85e5178615aa237c649004627b423785e50a9a23546488b3511d625ac2d289e10b5e353c4de45af85d627a45f4879d1389169601d803d0e023a9c32e454d93da179401c803d0ad511be23789e50a9a1aac4f0454d807a00ec339854d13b2315459a896d0c26203c3ae8dff13d9153623786a513c911be324876700d2275428c86730ede351c89a43e780a2322c4338105172e141446e914485a33d3c53d41ef962605b460440a385420a640b88167093e01ca050c093012a3274793409f95360bac54e409da34a274a03cccc5152501de89d846e80eb0d6c4dc4055862e4242029c051004a00dc57f40518b4a286404e80751412008c0288a1d144201541688a0503de27d484f805280eb01541688a050b4a28640f789f5013e028c28c86fb1a8218344fc88eb118e4b5c8c78a0080ab27c42d28a1903de1bdc4fa40518b4a28640f789f507ce014450485c30a9a01544f8906d0b220b0c96787a31f8618ec80680e680ab0b4450285a514320f9c51081ef13ea4474029d2d713f10146510805113e20f9c2d28a1905a228140f789f50f1a4b5c88689f880a30f9c2d28a1905d628540f789f506b616445108b8705a2281403a807700a601e40288055013a27fc05080a319950f9e2d28a19013a008c5048a0105d60b4450281ef13ea028c1f380df13e20d6c37d8f2b11d6324479880f087cf169450c809d0046282416889431402281405183e71e550b4604e85a5143207bc4fa85af06b627c41688a1d017a008c34b8a0885a30b444488bdb23ca288204eca21013a28746e79434813b02743a6873914011d362d289bb14311ce60f789f50b4a286404e869b1442027c05185af140a1bec288860f11d623cc64887eb0aca39cc21e83cd159227e22d7c1ef13ea169474e8a18813b28840f789f50b4a2864050809d013e0d6c1ab89f113f20f341fb8893105221ec9308a05017a16ba39acee70f851ca604680728b4b16943b646fb8bca28822b7cc33026907be2b78a1900ea01dc029807900a201540f789ff0cfe1dac2d2c5a512911a5e04e809f1402144c3a6456f8ade2882337cb3f0d7915be2b78a1d05d609543378a0d01ae0442337c07500ee014c03c805100aa07bc4ff856f143a0bac50a87010cfa44fc493884d04aa187c40645af8f0a28022b7c56f142a16bc50686a500ea01dc029807900a201540f789ff0cfa19bc0fe8697125e1fac168c3a705a11a5e50a80a101463b0439c466f8ade285403a807700a601e4028805503de27fc33e80a101463fa442689270e6e1c0451045af80ea01dc029807900a201540f789ff0cfa028405182090d922ffc8be87388b4b23bca1a456f80ea01dc029807900a201540f789ff04aa0e9c1688893109a15bc23d8679101915be1d382d10ff2224a24bc1f304310986214855484031a3c7d38c390e7a271a0f7c1ef143a028403c807700ea015402880a300a6098450a820108f61b24341873903de2874029805500ea01dc03c8051040216bc23d42018ade098450a85a503de287424b80a10146080432086ff0d8e00849498e030e6908062d284970c82008410086c48adf098450a81ef143a125c12a80a1013e19bc1d383f90ade1a1c50c8c39022119be2d284971e0109862d2826120522832130c1ef143a125c5c0821f04c20e9c427889505a1098610480a1013a09822d7d183124d16960fe81ef143a028404f83a725ba0fe22a2c6dd165507be12a84970a8a283406086d10dca41f44aa86bf021f1c4c3e640c18dca41f4175815112aa043c57b80c10221043e372907d02a2255435f8af70e3e16940f7897d1626043a2d2c6e50c7e117c336456f892e028404e8893112a2134727856e8a8b125c2a28a150d06187c12a80a101462034425884f109a30b444a89271eba0b4439c913f13fa0e3c36386ff10c61ebc33386bd15d222d22b7d13f178e099a2a2c2eb14321a1424b80a1013a1dac4a3884f11b2099a172c6bf0ea20ae41728310892f125c34c8a18892f1a3c3398255092e251c427880c892f014c02a807500ee01e4028868f22c611ea248c4590ce215dc97b857a876f2a7c76b8a92867f267c3408ab8841f47c430541238042125c62f401180220cfc091820f0d3615143bd420f841e00441db87db15550ede008813102462ae45598613076e2afc36484911ffe4a4c777449182462ae455f86c9156619d430983b7041e0cfc00880ff0a4e155420d863111fe30947ce8011041e4b5c532833f0aae034454a899714750ede1078123002208fe358839a841f083c19f8011047e1e02107c6b10021048e1758123150e0edc7a2412380220bac55f86ad0e4609544d889ed02462a8494983b71476083c0eb80d325ae0e9c64b893714ca255c4b18e3b0792254c3f58a9516ae0fe45ec8cff061223c44308865040646844e18810876f0bac008833f0921083e17592931a662afa091c011067e03fc293855701a215bc53b941f094212a41078a3b03ae004496b812314c9083e175846d01ce0edc5828073061e083a2b7c33f00220bac2b78491147515be07f833f0a4e155c09580ff1a2e053219fc58d067d15362ba8f6c867f0044543859302623d12109c9e513522b6a0e9c53120bd04a63b48941173e2c5465491c7235d03fe05c8aab0022) (ReplayFast.packedGroup 6 0x268a4ddc7af05962d3a179c2a105e526de1df8eec936b25ac50b49b38aba15645a790e302d505060a084e8935f22c437d49a78dfe3c224cfccaf1b22302a1a2c0ef068a3022388cedf0e21265e5288017147d262e075819e8ee3075c909877092e735ec86a429392e6149c14984a922324ac414c8907059247724c3c1a517f22afa4bfc17523120e1c27683bc92fb2af45559327156525ce18f8c7c926b05d41c391890942386c27680728e0b1c1449a4965962605dc2de409b91de026a4afc14f10f103c60088f55271a25ac43d8c911286231c4a9856701ea20dc040801101e204441f386130eb1254e0088a89151a29e4547918f079a0cd43448a2d01ea290c078c35b01e125463bf8834929f074408549459d5e1a9c37549399d9e29fa001c003154524de397856c925f19742b647599286268454c875914fe29243c688e087cf2a8c3448a46842729244818a46800300041f3405180a2084a094c00100a204a227fc05109fd0266000809881fb000402880fc924f01440008acc922f01440008c1a921b01440008a24921301440008bdc91fb014448448f3800201447a841cf8002073a1cfc00100a20e7a478c00100a2245a388c05100021c4241cc00100a220e2472c00100a246ba21fc00100a210fa470c05100022bea0d4c00100a206a246ac05100023e1a1ccc00100a20e6226ec00109b922ee0288e92916b014445d48b380023ec2116c051045922b60289004913b014498d454b8002152a102c051040922560008986884b0144000842486db0004028836c90ff00040288f3490cf0144000912a84ff0144000827e90a7000447e482580a20004671481d80024682407c05100024222406c0512579202e00080511e712016028800115d5200600089c28fff0144000919c8ffb0144000901c8ff300048464341800201441a0402f80a2000401747f180a223823f0c051141d1f7e02891748fbb000484547d98002400a3ebc0510002262a3e9c05100022eda3e8c00100a22f4a3e3c00112fd1e7600080511ee11e4e00087dc801b0004006477f80021f623a6c0010fa51ce600087d68e5f00043e846fb8002014456c46978002014471b465d80a20004402465b800201443f04641800201443ff40858002014404245af80a21f7a2d2c0511001017e028805e8b1301443fe456f80a22bf22b6c05119d915ae0008f9a8a9b014459b44819b4631a2237c00918b20bac4d782c3281d0eee5218a93206e295a19cca5b148e40dc554428fa35a130422842678d5e1202132c6c509e2130a120c69d048106f6343867f155906b60bd857a807b0144000888515ce20ac1e98fbd23b648242728f71010a02d442e828e807722b422340398f0e299201bc5131b0d000e02880010a261e1c36481ac8003000c4f28bc911ca000c4f280390006279401b803b18422744000905f13b900ee001856a807300f44de4037800627944e68037137a1db44a48c25007100de01d80371382273400089dd127e322c0c28efa8077000c86d4037800627945e0800313ca00dc34389e1139a00044ee8c8b23da3bea01bc00313ca1dac4f6800113ba00ec01b8941128e2f6c427826503fa450c6af89e1221247944f44039806e00e48a641858d3a114c2c4872e8007000c64581850a9a2742001c18513a200ec01c8003138a0cdc43f889d0a99000e00189cd104a00044ee8039106233ac4de4003904a00044ee8699006e00e45f48002830b00044ee818513da00044ee80390f1a177c34c890b22be27120c2c5f513a904ce39187ca800b2f6c9154001800a279400089ec807b00dc01c81d70add000601d8001138a00e419c400180022744099803d0a6206140d9c3550f2500f6099800113a2162401e89c106aa06f20c2c9c1007b19fc0c2803b006e00f43b78947109e2cd413381b318aa196c17d89e113b21bfc36e9060826726f401d8037007200f45c9876d13b2251c4a48b35184a06cc09989e101be1b7472389cc86730f345e48338856f160487641b3807600f433d940c830b00144f28185179223920c2c0050f9a00f401d89e5172627640008185139a30840d986a30eca444c21880ee8367056c6d889c8830b00143e6803d007627945c989d90f921bbc00089d100721db44a08947129230b459a8c25106226f40c289c102b619fc4e4865b1b621bfc29882a11d21061635183550f26190429881fd1b6233cc4e440058002274401d8037000a27644f6818513c219d4628890d10a622048a08c0b1382330c4e24185800a276417589e913da00ec01e818518aa489448241858002274401c86730cf227046d086f706ae26f44e281d7079a31aa03ec9a705420eea002c9ed000a270400089d10c9201f44f0869f02b600240d991130a9e255435f86c30e2a103c5b5852d029101f601d8037007a1c0433e865b121a214c6af4005800227444f68005139a03b44f486a7205636144de400581da27a43c380390b061b5c71089c4800300044f640039ff626f2000c46f13aa146401c803d0bde15b444e894921b600f423789d50a3200e42f7856d11aa2cd4648896b11a223045ed878d00fa0014001800112e616944f082eb13d216642cd82b71d721e6c36a86d3030a26d215bc46f13aa146401c803d0bde15b4648896b11aa2cd42d289e105d627a446888c117b625cc02887891d72))) (q (q (ReplayFast.packedGroup 6 0x117c004402d805a00443ca8365237209ac37f90cf275d09ae0168011078e1e1c0ca913b219209ac43c889112d24cfc7de8d6f2412303411886971a0e20842778e33205d09ae1b28b810572087c2d5920f165621e43638f58819b1e4c56b402d9eaa09ac277933b0c6600242348011005a4d041e383970f164a9c0668a2d1c0a290a135c4ef0f2a3d545af8d15004500b60108beb005a2ddc13592708c6706547aa845f96e603ca135cf55193e008c088845f04d511a6363933b0d9213bc54584691eaa00243ca8c9f0022008c23590fa89df179400844698bb23d5423480f2832b1aac0ca44698a4e248c3b241959eaa17640ca869908d1065600885e51eaa1e54079869916be1e5408a413f832a1c0409f44979f023d6c53b436188aa383a07bcc5d08a617f407b42958b9a2bca0bec5cb169e170c967817d05290c562e58b4f0b860a5c22842ab8cee334212cc29304810866980876a83e31a141048bb083d70d5478341b18bbe17647ab8a7b145e32e452c40cd8d920c1c905409f802209645228361152e1d9c08b8a7b03621d6c9498f5b013e0bac644820903d62a64a0b870114b22de418b86c71232125c066841b086618d496788f70f5e2e5c5a789b7055507ae7ad82eb0aea09641b084ef03d62d3c3d087a5053225dc1478315043226ea0d8c25919ee00443b381f1013e2a7c0d8876703e2027c54f83a7022e29ec8a48359145e075c9458f551ba107c608b8a7b00220d8454b872303e22a7c48184a315310b4638386fa83e30d8412c811714f62a5c3b381f114b20b4448c849709de2a64309863289df0c5c27789d70dda09241508e6a8c6709645228361152e0824644872300222a643808b790f761b1c4b580cd11f63aa224bc11714f6421c6d842d180223f3c0048259148a0c1c1b08d3f152d07c612c8011065e29140f88361079a0c1c391811714f60b445a786ed0c660fcc1c7863d10c60a644bb8fa9062a125c4dd4633879a224c447887b172e326c3de8a890dfe2734431800885a30964008832f03e20f3408b8a7b05a2224c447887b172e326c3df8a890bb2421c8ca8ca7139a4b642068ed900110b4612c8a4500220c1c08b8a7b1fe20fcc517838f0b224b0407585570ec605ac34c82f30c7907ae3b3809f06c209646448a59148a2a5c4cc875b1b5e082418390d7071e0e8c3d786c70c6623dc4808c2b172e2bbc3f5892518c64754486411780221d9c0f5809f06c20964644811714b22a5c522899905a21d6c3ae82091fb20c1c10490d7074a0e8c43b842309fe212c4248b9f15de2c546b288e485a300443b381eb013e0d8412c811714b22a5c52289991b5e07c416888e108b63d52168ca590a72116c4a141eb953e004408b81b194b2096481b8a44822f045c0d88a9f111200441b08a9703d60d646298a9912061aac54d41b180221d9c04f836104b2322408b8a970a7229144cc82d1145e2b940d89169153106c61838701175e2de44138891120a249436688311fc23fc486f873703621a261d287c685a3004412c81eb06b20d0c31e409b918e324404d41179eaa2a2429c801104b229141b08a9705a21a2408b8a9e8d132a643b3809f04b229141b08a9713320db63808fdb06da152a168cceb0a723d544a182d084b3096453d827b04b229ec34482eb0d5a2a7c00883a723ca25844b188ef0fd6491451781d71a4236bc1ab8bd91eaa182a344c25914f632cc54f80bd1512004434f8a2f06b61a2234fc25914f6447452c83570d131d9c48c8e9a8cbf2e5c64d425984b21bdc51742599b0a2a7c06f812b0a720d8454b865f119a2e7c43a87eb11d2238c12c89431eaa3d3a12cc767013e26640988e9d04b20d5c0eb8a591b5e102c30890ab0f8d197e3b38d85153e027c06f8361152e09544cc8ce90a7e2a243ae81311d3a0d5c44a81d71b5e224c475896b0c221cac3de436181f600420fbc31f13ad03ee375865f25262a7c36b8a4503ee1a2454d869f13b203ec1b0841b13ba29645f481eb14f6511c54449dda4360c043de821f0dfe43e207dc68915361a7c0fb86d7148a197c54f8a9913ba314c1ac80fa93bb197c9498a9f03ee1a2454d869f13b22a243f68c4c93b30efc6d78fcf06b22fa418b8c5314f60d3454480f503ca198c46846898cbe04cc37541f194b236bc0f841f78dae197c37587cb03ee151636e902712aa15120fbc6890cbe1b5c5228a9f1532056c00480fb03ee333a07dca591b5e03ea344c65f145e1a2454f46d78cbe2a7c37b8d071e763fb457246899b0a29ea32fc65f028303b417581410221197e3448a9915121b5ca20868d145e447452c831b0cbd1b5e4ee868985d61d9c04f86d7148a1a2452c8111252e31e236bc76715123d544ec8a590dae278451789191aa629ea4f0c9d9252e29624ecca89223a510451746eba0f228bc37580112016447454446eb94b2260c4ec86eb153d277654c868d0181276652c898313b21a7c7c48a2f0d3e00446c28a7b20023d543c38dd493b32fec08843218f521eac0ce8cbf076a3eac15e8321095518e636e86a30c71275683b831e93a71a5c4228232883b107462e8b7b0d2a1c6482449d196d21a5a4e6c82b1ef23ef24e4c4371e7a479a4d7c9af092913a68ee8602828302f417584e90282013a4e3c229133d27162928fc4938701c48a749c18d8e1b0a4dec7a127d2) (ReplayFast.packedGroup 6 0x73a035c0f9147201ac06e86f700f1037606e85d9228e3f8c9a1406b81ba01ac2878af5273101e607c8a390b262afc03c806b01ba192435581a7150a03ec55481b9152601ec53a80f30136027a0dcc07923da037204dc09d0136348c46e86f3192a426c41c40f980d62a14100809f228e37ea06ec06b150a03745498023228e027c28980fb15522ac430980790d56069c55f81b904ea056c53a8561013a03e45318065189a0d6418b925284eb2a142b48a38837301ac54280dd1526008c8a3809f0a2603ec55480790d56069c55f809d01f2019462680f5034a0efc55f8357069a0c5c97d40dd80d6008c8a38a85013e144c06e8d830dee28e206ec06b0046451c542809f0a2603ec5548ab10c26069c55f935b106e15a44b58a390f7e06941ac834280f301ac54280fb15522afc03c8c831562008c46281ed013d01e6035807900462afc9cc9343037211ac06e41b981e604bc56740f992de23bc4b5806b150a026c3058593224e28e204ec8d119222e7c4b588f10a7d026e4b5809b12dd01e655f8079152603e404f8abf00d6069c07d8c9520b6348c3df8a6314ea1bfc46983bf062e285c34c8eb31f06113404e80ab00ae05c41c340f995262adc07d8abf12d625b46488e4f076e03e4383844309ae2ac40dc8a4f18e62c1a0dcc06b157e151c37b827481f303ec554806b150a2a4c04f896b118e109c0d39399157e01e40dc8c91076e10f44b788ef12da393c47d8ab7135a03e42b786cd08da2ac434c8eb31d16293c30587cb0f0612ea07cc0fb155201ac5428a93013e25ac4638427034e4e6455f8079037232441db88fb115203e423690fd088d11b609b8ab6884f108c69c41b992d223044b588c70a7e060c2cd40f991522a4c04f8abf12d632440dc83b700f201ac9cc81a701f62aa44d6856d01f228e42138a63020a20742b040f98ada03e440e8836884f23ec0359399156e069c54280fb1552164c11d8ab1088e35642108615285631cc31a423b8c2620da112c06711ba1bea099c23b258d04be0118357212a0e543e5406b844a04cc2c1806b025d08960358133226101ae55f806b26ce4ea493d4221894e0052035c06b1526160c231928b26b501ae2c68abf0bca03ec55482251562184c0998a39135a118c5278679044201ac47588e7109a36345cb87ff186e31345b287bb0ca61bec58b885725f62e5c1b28317142e3214056829103fe1f82035c133097601ac55f4225884e08945274427a5ae109a112c2250d2604cc12a804f08da298c25a8583200212245ec44b5957e11b453180fb155204cc51c8fd114ea0c5c25a8c7d24f512d607d8aa9026628e42368a63157e12ec9a18d57172e3f4453a83170947285c4eb42fd985e197417e446d865e109e099812f0b0644c2112c4a304490dbe3a78fbc844b0dbc52780fb15522afc55882252526088455b809f0cea184c4698133147226b425a8e11207a11b45498c37084e03f406344b5966a25b4462446d8a4a2afc07d858d02660dbc5278ab7060e5064027822525262aa4558867511a610f472185d90f7625b4727873709fa31944ac436f844a4a4c04f80fb15522adc55886750c26234c55f858d25ae298c0d284b5236625ac4b488d7152621ec6c6850f066a2ea462b427b8b1a3a6a112c2250f9609ea112c0fb0b1a149c5548ab7156219d44698a4f26b608949d48a62844b184c6788d96826704cc92286ad0f9631c2099c13306b24522099c225026603ec55f86ab283108960998abf14c6293c07d8aa90d2650ac55b82250ec6149c0b58529060e4e0486b82a1071e3ea475682298b66130a112ca63149e04cc3498ab701f62aa4a158abf0b2226b40d283072702435c0a483a3074a08a44258891124a25a41f1821f044a124454990a5121908a63498ab70ce603ec5548abf135a30ac61688c11b6e0ca43ad875f01a2156420d89db2022198436388fd092200c440e809f00f202c42cd413394c603ec2c8877b034a293c5548abf02662adc1148a9f0a4e0dbc558895f16410dbe2c88abf14c61dec0998ab702b629d45278229153e11b4293910117022c144bb824c8453271c4cf88d91561080655f85ab1509045638990f881f7045480587cb022a03ec94b8a3904022a14476841b0452451c1b742298d4a14b46708022840304542c386a50e8903ee08a86a50b0e298c0d2812f0e8a1bdc5278abf022a069c0ad8a7501e603ec4e3845b1561045608a82010c3e4d0c53181a7150a2afc54989ad0ad6326a08ac115045108061148607022b080408a4607a52e28e45498a852686354a2d5c0f326fa0022114c229252e28e49a185ab0b1a008c54289431b0516ae9a18229252e28e454986a51bb64b6c4e48c6684532ac455f8a632262164c37b8a4f044608a44cf8a9f004611b45858e4688d30d746d0445f8b2649e2176c2ed1ec10b6629292ff27650ae630383f884d7063c0bd402d805a3d520cac0d901c224da016c02d0f2a1f2c0088195001209ac89d82b90d5a0b64864887911b2302a16cc02d0f2a1f2c15c86ad04d644ec0ca800900464914864889109de321a15cc19519ed09ae0ca800902b600b43ca82d90f9506560088787005a1e543e580f30a4e0a4c2ec8d6b1b4644043718299057e248c3608177094e462464b8015077e25742e7887b22760cd469980f5180d00b60ca8f55005a)) (q (ReplayFast.packedGroup 6 0x29744c481d70c1623ac473886f19222e5c2b385650b1a110c2208a6522b6399c04f87db01fa3f0c52d80d123c5011e0078a2714aa008c0018a5914c6144c6c185df0261003e00780c10eea026c13d800f01821dd404d8967147a030452d804714c60cf43558a5e8183026c2c880c10f01011e0078775147a296c10482eb14be0c1c532809b0b2226e452e870116f21b1c023915b2152027a023c6130e021a0c4b5896d11f621346c68e4f0c6a09a44a687370836011c74f400f81361644638877b147a1aac83c8a5f14b60cf4531857501361644007904714ba41e452d8c71147a294c75a86c70641026e06b8a5b14aa000c53182eb14be299404d8a5d004629640f6915a8137026c4dc40d78552026e52a80d714b2000c53182eb14be0d6c51e830702562624532879f0f1a076452d82090d06044404d83651622054c1d183a504b6108c2b684ff105e212c42888c111de455c2f0815e84b729540018a6305d60d6c06b8a6503b2296c179861714be28f418382090222026c0a9838f0d06096c31a42f394ca0d6c51e8a550006298c17580d703b2296c104809b1312297c34183070222054c1d183a506520e3c58888e504b627dc31a86150329096e52c8a650f1a2954001879f14c60bac52f88f711fe2e5c44c8bad22b6455c69c815514ae38642988af482a729540018a6303b2119204dca550006035c3cf835b147a298c4358b97013504465298e3b1a6d035e1ad811081830d6c51e80c114c600e41a18a5f1e26035c52d40c18b221dec0a9836d0181054e2e1825a81830d6c2c8877b05d6299452f879f05e6030437f870114ba19a417686be818316443bd835b147a299452d879f05e6296410480c1071e054c2b8884082a716443bd87a5071e0bac52f835b147a082453289c501a20cb477e8871112625ac42790d102a60022060c59114b20d6c51e82eb14b6297c34182090f5e0c540b580c1066229748ad86131b6e25a2198c7af062a05ac67040c18b2229943cf8a5906b628f41758a5b14be1a0c1838a5701821d540ad84fd0eca0024685831e85e71e8c2c8835b137a1d8c292816b01820bcc198436d86b6054212dc5910a4e155c1ad906d137a0e3c0b980e7220211bc68a8c3508c90446079833081830bac52f878106b6299451e912f0012030412d809e8183295c52e8a5f147a19f453287011312456c560896b0d8e030452d820906da1092060cc5f0221026e52c82eb14be456c438884f185a224486880090d32192412a878d0256030452a851303b2164c52d83e30136087c5b68a56818329641758a5f22b609540a980c114b5054e1758a5f060e29648ad82550f1a1a0c1f18269043e011c0a986690dfe0a121d7c78d1bb10d0e1758a63000629541a18a3d00723764655820914b50d0e3569244867b00e478943398eda2aea186cbd1197908c611883c906650a0e7268ac4804b0094014826884ef28dc5398a831eea2a7213ac08510d108ee0758ee884432c8c0d9853084272524477893f172e2cc2100c677248e0ab46e541fb8b0242d208ec787044a20548f2896111de257443783a7023a001c1938d4f01c504768f2895711321e1c3df83d111ba0e9c1128697180a20042cd80dd0c99031600887870f2a0e9c0018463018a1d8c08e89d7210e07ec00491cb142d031600887870f2a0e9c0018463018a04760118a2b14aa416494740c58f2a118c0088787018a00b48f2895712c22e5c4778c951a9e289a062c7950d621dec3e5846300221b6c13b831f0d621dec3e584630fb6440410093df0b660f9400a8da3061a0a7c06286b1255e337c141875308ce11cc4998558818b04741a384e9018a15e2100c5250e8e155c2ac8493099617540c88b2c83f700443c3879506ca056c864846312d23cb20e7c2210d8106e61508ead00ae11420d3c3cd060104be0578334822f0f345e640fb8c1235d427e8d351d9503e6385822480070044001809f0bbe43643ca8539034e03e2001c0030a721e540798009025e056a07cc5df0a2647941d3895d12ae0a6c4638b971132237403385990b36137c37d8c05116203742a183ff1c690376058818302bd01e60b08c050df5000e00180f9002214e4011809f0bbe144c3ca81a700f225744ab8b970f7e0dec11d8d9e80f303e429c80232456027a001c0dd01f2000c355853903f5000e00885390046027c2ef8795034e1d9c088893100f2020410989c71342000a03cc7950bbe144c5a280df15f215a485b89131c6219344618b9f0c4e0ad41d78b9711d201e455240f98d32037400887950a72069c07c811101f600b41dd86470a22198c079926511a2027c3dd8ebf1f8d03ee34c900b08a630f4348866d0e7a39f207cc6990f2a03e42298cc7190503e634c864901ba00443ca8539034e00b407c833d01e60eec19c87cf013e250c69d86c912ba379465b8e3122f6009c06c89f281f300443ca853907760ce4323851101e6027c04e8ebd1f8d037607c86f701b903e629c8795034e1fb408b80110a7203ec079809f0bbe1e549c98011112e03e208bc79523da320a07dc0110f2a14e40d38009219225a407d81b90bbe045c2fa802283733cb400840fb8022381c4ae88c70a7243244b488e911a21ac4016882b174e403c21a8a5681f3479441f849881bb1e5429c81a70022325c6c2849912ae197c516407991ba) (ReplayFast.packedGroup 6 0x372413d90871eaa0b3c49f8b9704d62a8404f8a9d021e2a640df8a970cee296416f8a9b202a006c53542df813e2a7436f8daf062a1b0c35f87af09e62dac1c785550b0a1dc4517427b84f60b3e04f8a9d021e2a640df8d1b152d09ee1358aa1013e2a740878a99037e2a5c33b8947127e2cd45cb82cf15361b7c35f905b0dfe29ac3e18dbb063a05ec13d42cf95422a6439187010fea006e6978ead1c364ef41d9801a84d70a8413941bf821e007c0c38a6b1a5e3ab470d818f00363ba413593bd00e210e4889874321ca0ef20d8c4f9277a180a087c6490a72007c04f8a9d1542043c1df82cf153e4a4c3b6893f12962e5c3f587bf210e052453581bf215a06c2167c10f077e027c54e8aa1003e1db449f8b9715de322c1678a5905be052453582f105e50b7e2878c21210e15943e1843d19690b3e00f93190a1e308484385650f8610f437f8d28821f2a841678a5905be2a7c04f810f14d62a74178876d127e0bce04f8a9d172e2bbc656920f1512308410f898113d61d92178c09f153a2a8437f8bb315cd043e697810f0ae90b7e04f8a9d0c921e1c3b681bf128229ac5ed8d631d590b3e00f83191d0e03d41788a9f05be29ac69782a1059d0bc604f8a9d2632143c61090871a950b7e04f90cd153906fe1e9809f153a26645b181bf0eda17ac2f4893f172e2bbc8ed839f10490b3e99592f084c304842bf416187820e444a0893f185a221457790231a2235bc193923106d603640d5816111ae20cc28a8738808f05ac13080468583039c1b142a98cb6441a13dc83b1b5d09de10483e284e7061c5354271874e42ec180426d8a3a235a135d42d095509a617b81c909f20052051c29f0532028c00a849b094a1ca212fc09f153a19fc3428a9901822a5a12dc6d30add09661e586fa83d7248419941e38d521fea0bdc385071a0ecc0bd41af862e0bc417a85cf070a09ac1a9418786ca061c7e78aa083471f1c304418783b225046168cf303fa432454f8391064e252c3f5893f15de221461581af246a0fd41f990bd148a078c17f875b030e39e454b4187839a061c1c8809f153a2664101868103d643141b381a3016205844198835105e1ce42d788fd083e18c20f5c09f153a1a04068899910ba216442a85a511fa18c4211841f14f61ce405780d31a2228bc52c858f03d5078e1c881d912961fac1fa8941185a0c9c0c3923519e622141b481e30c3906be1c88365013e2a7455084971f9e090471f905b181a01e41fa83f32272245c40981d9128230b444283270fae18740ea81d721c101e61c88893112221bc442832706d2187416d81af0162060c03c4241872225ac4b4897110de305c44287eb19e60c9c3b583690c3a0fd491a83f304be061c16781a3016225d211dc7370e660ad425b856e842f218418441f3830a2a620f6c09f153a1a1433b8a45072a2a620ecc09f16cd054e3408123101d04c649f8c8b128e393c84d84d91af22e32091c107066a06d46a64111863a4b1a062c2c12126000c06240d7950a46fc54140c5874e09dc86693628183035c098868f18be031477486e50182479c2c7858d13c61b1c08840d78d1e317c36e80c1086e37c435a80d68223048c9498d191c7a25cc08881491c7504c606280c106361d9206bc0c50d1e10dc321844d01ae09b433541118b8a3d5413883390f2e03b64ae895710f62e5c3df8a1281af030421b868f18be41fc6f884e70991031634784370c863fac0f98765018310dc508868f0c86317c6bd8527042e255487986ff0182035c4d9855d099e03142ea40d781ae35ec21b8a110d1e190c10b90f30cda317c372858d0dfe10f429285270a1e4a4c843808b0f7625ac6488c170aca3d9206bcd7b086e28443478643042e0452062c7630d8e01840c8908702b60e2c53b8de714e903062a48d7b086e28443478643042e43cc7918c5f0182122c11d804e8183335c39f850c81371b0c35f93bd09e630fa023c16b0aaa155c2198e3d00e500c63098c5505be274a007ca65013629740238a3d018a296c06b8a6305d6297c0188a5922b625ac6c690df12e21fac4b788ef0f3e03040078a27131203b45a782a51fe23f8467c83d10d1103b604d80d714c60bac52f803114b2456c4b887eb12da393c52e8701008e28f40628a5b0cf2003c5138d3d1a1e3f82018c09b14ba035c53182eb14be1c040628a5b0182011c51e800f0b1a2ff41ae8b790f021b1c01840d7818a030404d8a5d0f2a39ec023800f0b1a1aac70040c5801e011c060835d12cd03060608a550006298c02381d88183296c023800f013628f452a8a2700462964289900f041214aa04dc09b008e003c34c84688137026c89d8a570182295204dc047001e1d5a023c00f144e026c89d804714be0bac53180391ba9011e0078a270136295c89d80470d361c8c062827b0b1a299406b825914b21e34120809501da10f42268ed7063e32444da89d681db1314139866c81af29945298e3b0f1e514a062ca550136295c89d80c1801e354c513409b8136297c8f680468137011c34d8723073629540018a6301da296c023869b04aa003c51389890b0e114c44a87030aee23ac56e404781360304023858314c6003c06240c1801e289c0eb809b14c600e489d8dd28137011c0078a2705d602f489d809b0eba299484b938c8137003c5138047017a295c89d82eb14be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c0898e57181206dc0cb400b82122a7c0ec8941185a027c0c38a6b009a2a5c372800b0f9a4ccc5ba838f259e0c942658f968017061c535804d152e042454f800b027a4b3a005c00b030e29ac0268a9700be0a640848a9f0dca07644a08b9f0eba2d745a78a7b140e14f44aa841b0d4618fa02fc109153e1b940ec8941185a027c36186bf09e62dac7c9863f03fa0c941c78b750e861f32026c09f153a002c0848a9f03b22504616818714d61d744cc861f0a7601343e6809100be06fc2ba8a7a837f080c094405f813e2a743e68a9b0016042454f81d9128230b4615875b064a370c576404d8016042454f81d9128230b429d8b9f030e29ac3ae86df009a12b47b592cf14f61ebc5a7829900be06fc04f8a9d0b02163c7aa8d67145d06fe0058109153e027c54e801b0dbe1d6c10c8b2b037e2a6202fc18714d60a640848a9f0dbe07f41048310809b1c8c04f8a9d001604240ec894911de252c3f58aa1062a24fc645875d0eb62664456856d0b4a017c8ef8869117e2914026820f145e07b40f983d11b5e0fb432e82211b122a220f9c00b03b22524477894b0fd62a8418a89990ada1c8c0f681f304da062432e41f39542076449f8c8b172e002c3ae85e90f86426c38581f3151107b655081d9127e2e5c0f68a59072a088454c8f551ccd07b655081d9127e2bbc5cb83d9046207cc7aa404d948a1abc39181d912961fac49f8aef128230b41928e5503fa075c517804d03da0fcc17d830905123b241aa8a5883db075c51781d100162a840ec8947166a1d6c6d783cf072a07b4110865d153230dc5444315a1561edc8194311948a0b2e18782ca86030e9419342f58412477c0f88325031623f2179c38f259e0fe425681d50ad90bc63ae911a84db15bc8fb410980161e54949400b813e2a7400591bf153d037e1ca897707720c4434a87508017027c54e818714d62a840ec8941128e24fc6158c2d166a2e5c32a80df153249549e286fb10ae0424309800b264e314437f8a9b0dbe3c34136820310064ae4148426d9542027c54e81d9127e2bbc0058c0b14b22e5c32a80df15324f1408486131726061c535831724aa1bec4088999080a1f743a68a7b190a02b2086c26d0fc1002e04f8a9d01be2a6408486771542076449f8b970caa4f1492a8697104225244778c8b128230b461587951332002c3df8c950f76377c32982d9021a274c54487ff21850b6633b86130406248495c90331722083625c88ac8017027c54e80df1532042433b8aa103b224fc5cb8655278a495437d89410bca0834003800b22ee3104291420d954217947aa809f153a037c54c81090c26076449f8b970caa4f1492a8697108a19744a587eb15de25046168c2b13324ae408690ab0f7a15b43e9823311420cd4408813f816e1e72086c21f03b224fc5cb809f1542037c54c93c524aa19540c38a6b077e36bc1e6831713a60d4c1a582552475042655081d9127e2e5c06f818714d62a5c0848f55021a1ef41df8daf062e1b943b2852f0a6205f46978f0f235a334c0d787430e4104365508a97021217947aa81d9127e2e5c32a80df15324f1492a869710421974430883d12961fac5778941185a061c53586ff0f721c0409f86ef0d7e0a842988db114b2302c19a8b21246a08bc184820d07ee0ca40eb902e8213037c54c81d9127e2e5c0c38a6b013e2a7455087bf0f76377c1df8daf0dfe2a6c18b8a170dbe1afc89280a3070e4b3c25f8ef90d46018a06fcaa1021a3d5454482d9079a0f3c04f8a9d03b224fc5cb865512822e7c1788d4d0a0a1a5c696882101b2037c084410d95420b646d783bf021a28bc08c8e8703a504362af8aa105b20f341e7809f153a076449f8b970caa25244778c2503ae30c434b882105e220c4247810c85e32a8416c8daf030e29ac53d801b1b610b6655081d9127e2e5c32a894b0fd62524612818714d631343df87bd181a2a242ec86ff05b229641788a2f18ba027c54e899905be29ea178c119028a14c474393071a51051608c8317141615fc22c93071fce0d4c7438145068a05c465d42dfa156075c4188d2107ee03d41d182d51cb61f440ef853085b32a840ec893f172e1efc2ec8c4d15122bbc4a08b9f066a03d416c8a2f18ba29ec72d850f15f10b66550809f153a076449f8aef1816087c4a587eb128230b491a8b9723b6313454487bd0dfe30348558655030e29ac4cc812b0f3a001c3e88a7b0b0a0b62167c38f17c109ee1e387f907e215bc1538368807b303401e80070f39004e3af86290025083e0eb820e84e71864328872f0e62140c2b6414b8aea1e840a5425f8f5e052e0a586be837f027c54e825f0cee06fc522426b89821af20dfc88d152d006e00d816a82fb14c4150899a821f17340be401b80360efc0878a99013e2a744cc8aa104e60a840df8a9f25262e6c54d81d91282251c49f8bdb166a2e5c7908a17181a1bfc2f58e230d7e05fc36386dd1da22a5c33b89090566372a0dfc27305422a8400d83bf021e2a6404f8a9d0aea06fc49f8b9715de322c13d8a5904d6143c6109087246d09ee1f087cd1b4641ca135c01f029209ca0dfc273021e2a6404f8a9d1a361da454b86730dca3c3a00dc1bf152e043c54c801b153e2a84949809f153a19dc3b5893f172e49544a38b3512822f6c4cc917921923b8453589090bd6285a00dc27b210e) (ReplayFast.packedGroup 6 0x1d2c05440c9806a34bc0b588de815300d4697816b00e6052495183b913b617542ad4035806a0dfc4eb803507024404293837f190a0704006809ba43a08a201ac03501360a8470c80a9019211448d68f0d2246266c03884bf097a015c175904b0e422fac0a681c302a105365a5823d0d360a1c088858d1bd1032604d8e1913261b1c1c791010a4a0efc035802d17e60042054c2a100c20a3a04dc035001a07dc642837d01360f9490e86c50826129430192d8813707dc642837d06e205ac01a800b077e003400780c905d615d47aa80110b66053404d87a122461afc36187210826267c10f8b60813700443c687bf12de23bc4b488c112d621bc1b292c1033e262c068832706520acc04d86c50dfe02a46ba409b891a026c2cc414d8376065c2c881da819307dc642837d006a002c006806b0f12032436286c30dfe1b1c008828525d625a2064c06b03ee32141be816b006a002c1df840f0192156406880ed80161e2469940c9801a0044035878906ca164401687bf01da25bc75c88ef0d8e1afc37f8d75075a02a201ac5270526003490e814d0a4e4ac415f8148801b00349d48034818f06741de40bd9d5a386c0c78915037102a62ef85190f1a348c4b788b90b32166c47780c726f6182c30481811f1e12bc417856c813714646ba4035862e00344eb80c900d60bac006809b01820a8401a80a91d21026e04d800d062e0324035800b00221e340b880bd06ae3d541a58a171a9225a44608dc90542143c6e281b082e3026c0068317019201ac0878151822221cc649821c82370a8436181110dda087204dc0c900d60bac00580110f1a003418b824903ea1d942879087142e026c4b489931182371470c40fb8a4a0c5c6429101023d03260068795199e0034008800b0f1a1b1c75c8957172e4a2c0068317002200b425140ab92d625bc64888ef249235d2054c0c90e4101561e8880a801b0034035801100aa000c079800b0f1247944b187eb075e02a40fe8bab1502153c53e40a98006290478983a714fa4a5c92d400d81e602a44a182eb00aa002c0a8800d0156117c0088f5501f62a042d88d53151d03ee02780fb132229fc53c817d12d63b1a07dc0fb0e02046a07dc78d0f76310c07d8d74824b1c040bd40c987be06ba055c00d01e602a44a1800b062e1d9429b812500223d542ff878d19d602ac37f80c901ea031c6648d8314f1032600683170eca03cc0548537024a17fc67580ab0e3a015402782eb069a0d4c33284c50eee0b4c0ac92cf098e132c95240ab862e3e0c33380ab089a05c4064838703960ecc0ee4125801a0f841ef8124801b1a6400641599dea1742040d2cf132619ba006c2eb02a2015433980f30152250c00583170eca14dc040874906b21de43ba82d3189605641df83e107be00540088f550f1a4d944b5896912da25bc4b888c71922230472788ef03c2166c6ba8ed7088200340bdcbf51501056618b83531ae6093c4d1829f0e95020607980a90a6e0bac0648415082202040ac83590ef24b6c3ba915d09060b4c04a83ea82b30154079831702f6247414f824e810303cc00580110f1a02a47aa853701920fec07a82eb02a201543398943062e0efc1f083df26ca457400a896b12d225b44b8808111f632444608e4f180205642cd800d8e02134c1df878d02aa06c4145800d0b3106c64cd899307150566a108a7e801b36340be800d148e3264521400d860e40f469e84b3092a22dc458800d02b21bec11382e282fb290453e8a79041210920a8c0a900aa03cc18b8f99128a05443b286e50eea1a346b9834f0192105c20882508153015407980a90d4a0542054c58722d20bac02a80f3015236c4175817d0a623c346a481af0e4102a63768993043a36c4298852f054204447568d490692113c2be81b104c901561ab8e9d037e1e54053805501e60b4c56a8773062e07cc05487651f320d7c75180c8815306fc37b81f3015203d4053805501e60b4c56a877303da0bac487835700160c5c0db83bf1d6e3bb41c383131aaa4b3c4c9847708fa083c268803f093e01020dbc0110f1a4d9449d896b12de2a3c54688ef036d07ce0df86f7014e01540798f5505a62b543b9800b03da144c008878d05d6243c1ab8317069a0efc1f093651796076c4b58969118e23040f9820f1346264c29f859b01a205540cf420f8f5e0ec49678bd51aaa141c24d847709a107ce3ca835f1e9a18fa0f6c055037e03cc008905905d62a0453f870100161e343dd896f11de1bdc95d41bf86ae0c5c0df85d700d6000c079899100160d9453f801120b204720ecc979044904763c483a7192e0a6c6e889570e1607545cb811c837f01ac00181bf06ae1f2c84a8400837f1d9c04f806b000603cc82c898300d6000c1d380f300161e241ab87cb1ba2075c5ad8a2a836f00442ef83570dee1ac46d0860b1aea449c64c8a3081f7348c4b5896f118e32444778d39083603ea0c3c99d0cea3182089c1d107a20fd2084c87f07f2102c1d1892e81f30024539409f80222af2048c76d127e2e5c01487230416080c104899701220e5471d8bcf0089024649f8b97012220443098ab327e62f3a048c94b0fd624fc5cb8941185a144c400851f0a4221943a6877f1032024453b83911caa0c9c0eb81d501c502462ef8bcf0f7603e49f9405f87620a641654047969e011a026c92d063e)) (q (ReplayFast.packedGroup 6 0x3cc4a1800b001a003c1b28767002201c63c68c95121615846ca896b12d21f9c0f4886f1182166c2cc80b50356102439c883301ba0c040af403f8036135200ec01b003a0b4c05386e505d600d44c989a3001a064404780f3007e05641a387650a620e2c35b80f3001a0efc511800b001e00447aa878d0b661efc05e896900e202a41f387591b16026a038cf4908b900fe4d1801d05a606444c982eb001a1d8c04686b707120bdc061803f012a13e427b8070807f1adc00d80f30e4213a401f40c3803603cc005808d13460074169819113261adc1c480110f1a0efc37f831f07f61b94006876712863d5406187c512d625a44b7887b192223bc82388c10b3635d45d090b72166286a061c0f305d6003404d408d863e0fec00d82eb01e60034046809b011a0c7c00680351326006c00e82d3014e268c0c8808f05d603cc33884130d8a0a7c05e408d863e003401a89930036007416980a71346064404792ff0119023e17693210711023618f844b134605fc37286c705d6006c079800d011a023c0d080ec811f1d8c3018070811b0bac00d86e501e6002c008878d001a003c3b189a302fe1b1c04a80710bb2161c2bd80ed271a03d41ed8e28803b00d44d1817f0dca1b1c175801b01e6002c006800f00221e340468763063e00740478097017a03c422a85f307b602a49c6858712d625a44b689710af621ec4608e4f0fd603d40648fa4803b023418f83fb0ec6006c079800b00221e34006800f134605fc37289930d8e0bac37f86b7018613a400e803f277a03b403885f3087a1eec4b5896912da25c44638d8d1182393c3f5817b019244dc53e403f8ec63ed200ec00d003603cc175808d063e0fec06186b70f4200d44c989a301361c7c01f8167071206ec0cf801d089a1a6437b91c281871d8c04a84f909ee1c74038809a811b264c006808d0d6e3ea2046c0351326268c3b2853105d6006c079800d011e025c2d980bd011a0e1a047c7a1134605fc37289930d8e00d400d808f053e00fc0d0816701e20c7c0a48387018614d2078c2eb01e6003405e80ed08b202a2076c00b0022177c005878d001e4e344b5896912da25c447d88c710f6230472787eb02f603244c88a7d14fe08c433a8137024a1f1c39840c9918e05ec43788fb00161e34289883701922a8c4d081e111c21bc452440c980161e3430d8187079a242c6ca859b246a02d43258272817b0fec04d844d0151026e7aa8943001600443c6800f01e24e344b588c710f632440f0937b12a6302c2b390990a99023e00d80f3001600443c6800d001e1e844d18993006a0bac26184e90d8a123420b84130eca023c1c481552712250c7aa85a1118225a464a408f81e6002c008878d001a003c1bf809b012606ec047819f003a03c4054d20d0ccd026e00580110f1a003c044867100e203c40ed801d033d01c62bb857f0b16336a01ac01b01e6003400f82a1006a264c4d18ead1c32059c04d4035803603cc00580110bbe006c079800b054200443c691ad091a44044cd8f0d0a6e143c1758a1712d223042d081551c36448c97a8b190e42161c60f401b801a00d405486ff00e203242878527003605ac7568e1b031e055405e89a30022421c8d6878d050a12348588968817b00d4064816b0a4e02f2064c149019232141c180ed0d861234880813902aa002c03880a90dfe00447aa878d0b3a46643dd40ed806a0324642838301da1d2c4d184cf0d8e01c405486ff00d600b42ea8de701fd03b606484290ab615540c6889a819344040548035001a052464280c90d6e1ad41c482c900c2264c076842d086201cc37e821b03322d2438b873d0e821cec2ab82530efa2c7c64740ed8ab615540cc889a81930524642812701da11fc21680c900e503b688081490272049c06880ed04b904e60a88af681db00d42c8813901da01aa09cc5750c761e945a782990711049e2c68193029101c62928071029214942c1819280e314940a4807100e63214216849f02f101c609385252202160c01a829900e21554653814d01930c7c207890680e300d42928583024e04e41d8829900e203248c4831f15ee1752064c0350a4a160c093813907620a64038910106f203242ea413985320e141c4831f120e2bdc20981ac824f14948808583015200d40c086b70d6a337c4eb81490712049c03989a3160a04e40b88179889627520b8c5830a4a10342bb85a7138504e62c185250aaa329c2068d170af604e49b0412780da1d2c0bc40a9806a34bc0b580a9053205c418f81270b0605f40c08073032710a44df4181899e13320bec6bd15a2127c4df8072824f02a40b8831f006a34bc14c816b024e1af4568849f00e616344df4127815205c41c1831f006a34bc0a8829f02d600340cb803f030210340be814b134617fc2ad81af0326049c0e5417d82e20c7c0c0840d015200d4697815102d616340be41af8b2218ea0c0c0a90d7205c40c0831e832f02a435c8171063e11240c0c42920ed05f62aa89e7099e09aa0b8c0351a5e275a0a8c29f05320a4c6b592b1002a13c48038965070649b2054c0351a5e02a40648601063d03266428177071902a601a8d2f015203240a6cc85017e0e32064c0c9015200d4697816b063e1b1420785550b22097468b8b84819300d43a5814d0d7e268c2ea40a9819202a40a6c4cf09821b02054c0350192) (ReplayFast.packedGroup 6 0x1d742ec84f904222c4c4b292b104d20e341c3829f071e1f8c65290851812034401687871b0e2a1a034c29907160b243614035895214cc01a85bc80bf0afc27c8299120e0b241c491dd05ee006201fc24702de16b402f803f02ed017e00185ad048e05d40b78abf15760c741508b4d0d86368c267806100422adc03982571552371c1638479043e022449e8b7f1561008e01a8247004605dc2d68b4c8047000c1238035063e2aec011806f033a066c1a382571c3207bc00a85b317ca36b49a18b328047091c01182a119b1008e0018247006a0c7c3ae8abb1626008c2538be50b7e2a4c2ec8d671472017c60480f51a95017e073802c8047000c01a8023048e0c7c00a829f0b9e07e41c6806101120ba44bb833b044601a45b74023848e00d418f805f1c462c140bb8023239e005202fc247033a06441a38e190046005201ac247095200d40b7803f82ea1204123803500d6169c02f80031576371c3b4893f19162a4c299875d2686159421e84610d6500d6001805f152614cc254824715762efc2ec803505260724542803f070e189420c843d019d00d65df801f18fe1f9401a860480bf12a4123805f177e17f43f1829f0b9e3cbc3628061243a0e2202fc4a9048e05bc0ba806b0902017a035c17502de14cc254804317e23cbc039842f0029017e0018ab70952091c55f875b15762aa46e387691282251c6158b3500be1acc20d84cb0c6201cc363890680bf10f422c894d156100fe0018abb063e2efc2ec80cf177a10f43224035977e008c911802109b500b60018a8505e22aea011c00325262c4c3ad8723157626b426987151a3e129c24e8023155216fc8c88a4f0bb21da44a488ef0c1233ec2d187e502fe1b1c5428d2b051a081c136402380064a4c09682471626129c2df84f51a3e2aa424e85a3163a1b1c011800315762754663841b16762ac2011d293093a33ec0ce8023012e2c4c25385bf048e303c12b402380061d6c1239293005a368c0078015094e2d3402f849d007e2a4c55d83951562347c5548677062e1d749a180351a3610f44a0893f0a1230ac64584fb0ace03d42d187e50d8e09f4011405f82de33ea01fcb130fc61f5201ac00315762a4c9a1843b0ac900b600183171576024c1f0829302ea216c54283871c3646242ec81c70fc62c4c49a84ed1526446403984cb098e033c011c003162604b421e86b304ce121460481430b29003e14f83df05f1002655f8009157228ec04f826f155600444a08c2d001e034407581f106520c9c5798a5103fa0e3c3d7805f169d003e55f8009157228ec4e28295001d00463b6809e801f2afc51d89c5169e16147e187ad21ed0036001808a8013000c391808a80071d9c04f803f001e003400483c1006a0044001809b0046224c4b5910326ca313403a8a2c804700fc007800d00120e441e080110136020404685df0bd200b45168d2116a2008a016c011006a0234016806b1eaa17ac2f485df010200fc007800d00120f0443d839110de0c9c0978fbd02560b0c3ce902f14f2206c40f9023253102360088081007e003401a809b0dee3f7a040c03f001e003400483c100060e4465689710fd621bc195808d064a082c43d921518163c0c04085b121561f1c2778fca811b023401f800f006a0044545911d0dee28c2046c03f001e003400483c1011a029c415809512d5029e0088035001a3d5468a86f72875025601f800f001a21ec605821f10de02340048391078200d4008809b10563f7c4b880a70fd64902046c03f001e00340048391078200d412a801101361d9c2778cad06de25ac4b489710fce041c0828d9510de22143f5821f1e060da41f981e705f6029c04a8d1500161464648808c812b32b44b887eb07223c0c4b58c9106de041408383c1012a144404640a78d4e0d6c75282808137003400487670f1e027a046c8b5087d008e03c8e3e80230034004815b0022000c11f4011807e003471d800902b61bc40088023011a03140a0908e802300fc0068009001e00443c78e3b08b50236001800d21fe00fc00880090f1e38ec011800b0bbe0a8c4b887eb130a3d2c38086130a263dda01fc00d001200fc2c38ad502b500fe01f800d00121bdc0ad403f811a0034004809b0046002c3c889430ece00447aa809520b600fc4b5896f015620dc47787e70c2615ac6ba409b8a8e00d204aca7914560e44040408f91961f1a046d2d7006902063c783c71f9900fe00680090f1e2a3451993f328a5000e006800902b60044175806b00060034004878b007e43241e3889112d2280c7a5910320b6313400585d9005a14b484e858b022d00fe96b8011001a0bac03586db001a002401690cf13f500d60068cf6803b0bb4362401ba40a042a006c01d00d6000c00d80f300161e24006800f002241646f6401d803603cc005803f00221e3400680350a620074175808f0102026c3d780a7012a25ac0a480a912ee0232054c0f310f60044006800f06ca1d9c00580711816144c9429052813700fc01a8531003a0524967849f1c161d9204ac531271a1eec4bb86ff0292093497f4081811e006c079800b00221e3400e82eb05a61eac053838f012a1eec37f8080812b03cc006800f06ca1d9c4b58971118e1fac0bd800b079a0fcc183904300e1023e3b3809f003603cc2ef800a811b093422c84910ee6470a01fc03f0036))) (q (q (ReplayFast.packedGroup 6 0x3e20c8c78d03b1035e00c80d681ef03dc7f7418f8a520e820c6cec300dd061e3518eaa804f009c0ca416581de05920c0c16b090d03f660180fc80cf1e34033402b805623920bec55f03f505ee29289e282f30c5c64e41738e321b9a0a1c355028505c629282b682cf2eec04641638b964582087c31d021d057e19f809e82b3304c03741539b8e01f20a8d19100f905367a1809e828704640d98531028505262dd800a8287090c6de835101de116497f82690afd05062df800a827319ec32b41338f1e1efa096c0f901121e3c4fd8391121636544b48971110a1fac055836921560fcc05a82a703ce2e2a074c019156e03a403e409187224f3a001c0030121049e001830c824b000c160411780060ce206bc00301ad03fe0018e2481e7000c4be40f180064cd2028c00300a103b60018e48808b000c02240eb80063292064c0030575031e0018c48818b000c57840c380064afa05ec00308e102e600193368157000c9bf40a98006256a053c003143d029600180a48147000c85f409b8006337204ac00306c5024e0018a4c811b000c4d4408b80061f32044c00314c1021e0018ab48103000c3e4407d80062aea03ac003152101be0018a8280d3000c51b406180062aba021c003154d01060018ac2806b000c0348abb013e006402185d90bbe002c01a86ff1b46340c42d83bf074e032a01ac00300322aec54180690086027c2ef800b0bb201bc4ae895710de220c01a8d0300062aec5398397013e0f1c2ef80190fad00d62968061165200d40208475018e2efc18f838680c33c3471182a1063a0ee40b7838b00c24b82020cb29006a11d40638bbf063e010201ac16f006a05da020cbe5068e2efc020801480df000c55d806b8032325a021c0031506027c39190d901f21fb464a86550f761efc46e8a61077e0c5c035808500be1bec42e891f0e1e010c02e8291074e000c4d4879b1ba225744ab896103ae231c4778a371bea4ab429e8a4d03fe1f72021c00311ba195402189a90ada0ea43cd896111de0bf4304406b9c264132034c00315762a0c04f801915224cd41d3805680bf195446e865c80af14443cd8dd112ba255c0eb81d1118e32445cb8bf70a7e159c8608c9511ba22ea021c3ab03aa374201fc003157629d45548fa1149d00e630a86170351006600c9292805b000c83a40238d7e028c35e40218006378c55d4019848e00840ba8019063e05dc15080230d8a2c247868b03094e35241f440238006091c01081751b46008c3c3808a80470084123801902ee0c7c0ba816f007e008c02191ad0b6a015a011c021007e091c0ba8da3007200640bb831f02de008c6e3802d00ae1b1c35a85b725ea13e43748ca3156207f46e54057a01a48bc039801511923d02016c247004200e400c8177054216d44e0802c8073000c04f8787157500b60118247004205d46d19277003205dc18f875b0d0200b43c38769128e34ac59a81fd02223d0410f808718a224f4558402d8046091c01081751b4649dc340852d0a4e1bfc00c8177063e1d6c55f8a87152a1da44958fb31282251c49f8a5103fa30ac5ed8e4f15de08e4099828d215e49d4269893d02a624c200cc003048e00840ba816f095214cc00c802d0b6e00d46d1808a806b0afc1bb402d80060064123802102de169c0b98b05011500660018247004201ac01185330952007c0ba816f0eb61e1c55d803f165205cc3638b0524ee371c0168941128e30ac59a86310836106479b843d0032253414f8457156100b60018247004201ac55d816f007e05cc5828dc70ed1008e554878715550086123802100462efc254805e8047008401a8787013e14cc25485bd01722aac19f876f128226c43ad92b1150e0c8c3fe4021848e0c7c0168021070e0e2c70c8299162622bc02080390045010658981c9038a16fc7928c088073000c123831f00420e2c14c8e19162622bc958838703f21d743c3809f0172022c5438aab0e460cfc3b48ca9128225242118b9f17b623bc29f919b01a230240e2801509a6129c1ba84ea8043091c01680410f0e027c1c7831f0072386c03e8f0d01020efc0ce802100d22aac0fe833f167100e6123802d0082015c18f806f1652127401c85cf002a07240e3897e8073000c24e8b2916261e1c04f838f063e00e403a80730332302407a81c7002a0a7c1c683bf066a21e44408c2d12960c949c581fd067e058c555407585320b2435f406f962601043c38247005a027c1c7831f018e018405c80750532462455580d10d820efc19f8c09094e1dac07a932b127e005457785cf066a00e2020c02d048e0c7c03785cf01022c4c0208c0903321d8448a837307c2073a020c247005a02042e78041002a008c24e4081969a386c2538d4880df000c55d838f005a091c18f81a514c601bc040807d033a09e4034c2471c360a849b78c0f00d216e2040c0031576091c18f8b13181203d4713406f83321d8448a83730d7d00b6123831f0eba00b425386bb0d6a0e341c59123077e2c64134838f002a0a4c1f080690b720674063833b00de302406880750f0e2e8c5424075813e02e4555833f19a101be123847900de000c10f8abb157e298c5e48c0a80d3000c589806f157601a4531406f8f0e00e404f80698eda24fc5e28aef160100b6123802d0b7e16ec58982a10d86018470c402d8006091c18f80690dfe) (ReplayFast.packedGroup 6 0x416c1e38391184625ac4b491b310de22140ab86150c3a05744594047a10e013200dc0090a72011c02180f90f1e0f1c036855f0156177c3df896b12e221bc3f58f5d2206024c0348221003502ae0368581008e002407c83c70f1e07642ab80d10156176414e87be8157076485384290b02155c0b181ef02aa4d5c05f85d302d2206c14b8f9e80db011c00480f907220f1c3c78043011a14e4078807520b63f344b5896900d221bc44280ab00da46cc0ab815d0c2a22ca036c58f01f20e440ec8e170aad011e5d98009008e01b42ef878d0f7e1eec796905b276e1bfc0278a6f0cee37243b589411856359c51482210302265c744916a809f2dec62e845320be04846948cef03f2047c0278fd280db011c2c0800903b2155c068806d18521e3c36f91ed14da1ebc537838f055501b6036804700122ecc2ec81d9214e10a44ac8f2c80db011c0ec85810aae00240f793571f46345a023c0090eda250449f8c2d172e322c023878d179e35b45be93b705c21ee43c688c120b6019c53485ed0a3245dc16082b30499011e3b6894911de24fc6458941110a30b400481d9008e01b43ae8c290f1e1b7c53487af0ace0e3c07a860b178a0c9c0e681d71d12034472b8a2880db1db44a08c2d001224fc5cb888503b2011c5be8c8b129223bc4a38b350f7e1eec79693b70dfe0cbc05793f30c5a19dc30986df04f21efc46e905b07a229a461b806d0d2e04ac2c788212186155c08681df01cd02be3b280ef014307041424047a7ce1e3c023406da0b627ba023c5d927ce407c0f74009801206dc292816b210e077c0878047013e26c4555800d152a1db449f894b19161fac2f6815f0dbe1ebc786838f0dfe1c4c6d1828f01e62acc0d090c11e061f82023c0090a4a421c0b581b70a1e1e34026804300ea15d450b82a1011625a436f8047118246b44cd8089091a35242d081551c3501360db878d0a1e30843b68941127e23045cb8c8b17ee23743dd86f31dae1a5c1608b69088e193c46b40098f2a0134006806d02c6160400492cf025602bc5a785cd031e0c7c14c88630142368a057c06d0b02429c21493b280db01345558011129223bc49f8c8b128223046168c2b001a1c8c057815f05262a542f68519136214ec658829503aa135c1368df5095e12dc7788598809b01b4021814b02c616049678575015e022c3c685df23da1b7c03082870f5e0a64087819912d625a44b8887b0fd601340bc80fb188d013615286130e46177c3c68581011a02f40448c0b0bf208c40a782bb045e024c3398801009a2194758806883331eec37f825e829701b4021807501e215d4057808b0f1a14640238db10111011e36f911d0bf201a404d858f10c63c34023406d976602bc2ef81990b021e343dd86ff029608440364199815e07dc3b6893f172e06d42ba82b70116084403686df0f5e4b3c1d984330a1607740cc855a8583100c2cc41b58eda24fc5cb8bcf0f1a35b417087b9191625040b3837b20ca146476b81b522ee2fdc042891f0aea022c391870f0567184c08642118b1e08442ab92cf16490a260b78386815f07642ba808b0dbe1ebc13e92ce80071e44001401b8bbe03e41e383910f1a3cb404482b3184625ac4b48971121621ec0ab87eb015e0a241e2801a857f2ecc00b42bb9ffa36dc04981fd0595025e04b81f8856f07643c68bb31ada1bfc0a542b3864e0224875886a84fb06fc00581cb84fa05d46d141998f5e0ecc9678d170aa245542e784d1093600541f081ca80db1e340368557114a05ac2f78a1680db345c036819907623514023406da5823864036804685472e3c31b42958c120a4e2ed85df15290a461b08014851f334404f41b5836a4a02144c12f01c509661e48258850f01cc5a7855703321eba0f1c58103c50a162148df08503026c35f427d82de09e4711817684f3070435e42738e120b42135cfe50365095e38e825684cf099c35e42698d7a0ee4133c1bf00e509963098060833f184c3808fc081cb07840b78e19033e06ec07281c10015095e0e286bc84a705bc0f741f3837e07ca127c16f0015093628c878d1a46237437991a921362742123c01900fa2ac460a8ab6847f4b3c1c3423d82ee07ba092c0ef024a504a0c0c5811b7e112c0c0423ba5961eac0e792ce844b360c2ef81e1044908e60dc8764845312dc25c8e5107b9089e2ec8e5a844b073c03942238caa303437d421b80d207264558e5a80a3023437d80510ade080c85141c38392070c00a42198242396a0a1d0671eba01a40a18092812302241e9836501223cb2108c58f1839083e0ea81d1125d055e442815706d5081e549807d019e2a12102c733096e1cda0ffc1c503e500e63af8038835f17940d7409d8bde02720fdc7150c71008e786802283f3165c30141f78b2e17fa005c5bd001507ce2db800a83df16e4005417782ee002a0b6c16d001507b62e0800a83cf171400541e18b92002a0b4c169001505be0b7800a82eb05d400541db8b52002a0ecc5c30015073e2e3800a839317f400541c5894e002a0e1c5fb00150706254800a837f128400541bb9626002a0dcc52d001506de293800a83671e5400c8ee083631e5400c8dfc80d71e54035401f803e11648e141af8e02152a04ec519013906b63c488f4804b009410241a991aa2e8a0cbc78d044900a6014823a832b413c4934193905a)) (q (ReplayFast.packedGroup 6 0x250404787b703b1023e2f585e90ed2252c3f589471c9e25045cf87bd0eba471c084403b801a006c71f8047015600ec073899d15164d04536888b0f860c5c1df83cf0eda35347ed8941182e03d46168353048603fc523808f0175039e00686810ed2305c07386810ed2251c727902112822e7c080894911de04843e1903307a20f3c08741218d021da44a38e4f204225045cf810112961fac4a488ef021b17ac0ec83150f6e042643f8b40807700343b68941128e25244a58c17173e393c47787eb0076296c9a0929a80770034340803b01cf17a403bc501017500ee810810100764a6c3e1903314ae0f441e7810c807717ac89d83cd0211006e02380ab0c92022c00680030dfe01dc19781f70ed225044a4894b185a221461288ef0fd600ec2af801b133a039c82d8a6d0242077418283a307e60fe41df81d71a5e14c487a41218e121c1c02f865d0f6a0744395818881cf267438487070bb2177c2f587b30f7206e413982df10ae28c40cc814514d9006e3b4894911de250461687090e0e039c36686cb0e4e2df400d40e78ed22504615904f024500ee37f81f70ed224fc64580e715164d0458d905b087a29b46948863062e00ec0dd80cd03c20ecc0b7824f27461ec2073c76912822e7c080894911de1c2438380e702b21b3409041598ed225045cf81010247039c09187b503b1048e3b4894b0fd6252447787090e0e1efc1469273055a056203bc0ab001a1bfc023876d128224fc4a4894b00ee2bbc47787eb0246296c0fc8c0a824730b400687090e0e1a04091898903b214ec3d987b5051a05661078c7682470f3434086ff03f23eb203bc0ab001a1c243838047128224fc4a4894b173e30b447787eb00ee296c54583cd0bce3dfc1c9923508f501de4a08b9f02022524477800d0e121c1c03b86cd0d961c9c00d410197da265203bc681129223bc49f8c8b128230b4615800d0e0e1924001904f0202295c03b913b024614ec3ad81dd0c62229c7c54101928230ac340904f12961fac4a488ef127e2bbc3848707079a07ac0738c9520661d6c9398631066a0ab401581dd02021972073c7b303b1011e055800d000629f40ac80471cc6052c52a817f158e39b44a381b91c9e039c363897704ae070c10c801481cf495c073417f932229e43b485e5111625044a389491296305c3dd87c3185a393c47787eb01760f3c81085010df614ec18a856e829726441e68b990ed6318c2f589471296393c3f59021021342ac084887f1e29011e001815914fa011c05540e786162902023c003001a011c37f876b128e213c001845302ba33bc10f814a808f1c2438386ff132229e43b485e51282251c4a48c2b185a393c477804714aa1be45208bab0a76039c090c6cb0e4e047e107860e81cf23e428192731d1e017c44f40478dfe179482d8a6710c61da44a587eb127e1c243838991079a32bc64d85e7019a1d6c3ae82730cba05fc07388fd00ba011a055cbb300062a940068795015604843b6893f15de077c229830b023e03fc38f871d1cda070c00a81b904c1077ea1290c7179e1f0c07a81b9044d04860068e3f14e22a044d2933b151e4d443dd87c30eb60efca1283170eda35347ed894101ea2e7c61683531ed614ec12188ad23be292a055c00d0dfe02ac0ef811f82ba3114229824b049214c40e98a351bde070c2bf934d02420a4408f41df8eda24fc57786ff03be07e610f815c83bf297c605800c81571bfc0018a81134a1924006879526762a3c9a880ab03ee1da40ef8947127e2524114884f191623bc7659033087a22b433882b50562087c1218263149507de3398c4f01fd077e37f8a81154a269432487691282251c49f894918562e7c4278c8b11de3dac765909b206610f4338821f0486292c58b856f1152111c8128b268157297c3b680cf127e138c57780aa83bb40cc888856c8133187c04c41d98d0230b429d8b9f16b219544368c410df61f443ee91c6836b4b2c11d81e117c506661c8915319e5063e28991c68303476c412417987e60e4452941699706299a0b1cf2914ed00ee289878d0eda17bc6ef8941127e033c4608b970a0a2d945ac803a82bb114c338415787ee36641fa404d8a22023405e8089066a0ccc47085f9020a01320aac6fb0cba15bc47e84231619053e25c8d3880132b1c4a08c2d1856197417a89d312420024918403b8cb60b0401d414b94822eac1f141498fae38fa091c6810ed225046158c2d0a7624fc5cb8b9f16ca09cc69680e101b2065204ac3170129043e32e887f11fa1cca086c65d11fa1372083c71f0e3a00540ba8149037e1ad496840fb8a263daa079c5f7020e3532073c8fd0ade0ab492c40cd9346099a05fc3df161102be78685308157048c76f82a8812b356c17782491d0e0d2c08c809480db06ec11e4003800609bc001808b1c59013630a80cc808f1db44a488ef127e2bbc4a38e4f128230ac09886311bea203a00dc20f0c2100261d288fc8007002400d809f14ee2aac0068011128230b46798047000606da023ca77072200444a08c2d064e034404f8cf3001a011c2c0855700060762023ca77072200444a08c2d064e034404f853b19e6252c3f5894911de0034391939f04aa2a5400183c5072207642ab858f1476075c6b0860b1caa0f0c2f182748037002429c801b036e1494843878d008e023402180f900ea) (ReplayFast.packedGroup 6 0x4dc6c68613007207440c4810307ee1cb413f4039962a08b2015c88b1cce0552014c08b008e000c00d806f01160034047896b105200a43c6878f007603e438f8ca102ea00e404e802a807306ec16981db0f4d00ae006801b011a021c021808f12d63244014875d011600ec650800300ea01bc4b788ef00a640cc463878d0f1e03e40f280f500ee02f443789710fd648d40ee88a70112041443d8c0b1d9605d43248039010608ac781844700560e3c1fd85411c320c7c603403980a6006c043800300de023c4b788ef011a0034014878d0f1e03e4045803b12d6324403a81e501ea01dc05e886f12e21fac91a9033194206840d1402980a6023c4b488c112d621bc42688c70036010c001806f010e023400680390a26463c2cc802900d212340c280ff01260c1c47082091eba022413180f903a6087c08d403980a6023c4b5886f0036010c001806f011600e4073804c813b070c7d1821a809b003407c83c7028604b201cc053011e25c43f5896f11de25ac648887b10de25a400d8043000601bc043800d00ea40cc28881e51efe45ec07a804d007202f41e3807701f100e665081a101ea1444442808d007201dc07c861d1d4242cc86e861512a101de650871d02ea031418b8e87013900e604680890bf248d401c404d8036003402683bf017a0f1c07c83170211013600d800300de1924029808f12e21fac4b58043010e003402682ff07e60fdc1c78391039a075c07c806910c603940664053811e25ac414801b000601bc045800d0bb203c42ef81b904363e8c650803b003600342ef8077011e25c43f58969110a25ac4378043000601bc04580e7215603e41c8861d064e48d4192836901b2505200ec08b0dfe014c00e408f80360074045800d011e1f0c3e083bf017a03e418b87bb0f1a00ec38f871d002a05d470d809d870e0e340dd92cf0d76073c005408f803a006c045800d0bb2177c03b87bd0f1e00ec07c80bf020d01de00d800d0bbe022c1e380e701f100a603785130bbe25a4460859922ae25ac648808d00ea3b5c85989cf106d007600d8043000601bc043808b001a1bfc38087070e12018401480bb12d625a446388c1003a0efc05e83c707a20f3407c83171a5e042404e918f00ed0076463800d0116006c030803b000601bc043804d011e144c8c7859900d21234229815d19de02ac00e408f8036022c006808f01ce04b2026c87b109a018403a8511208245ec21e804d0ce2087c13b80a481770034045801b0dfe00ec001806f005202ea01dc78d0f1e00ec07c40bb8036021c006870100c21c2438386ff000601bc64a808901760efc1e383d101f2285c18b8109013a144c6c180778a6201da04ec06f00ea14446c1809d1071042643180cd07660a2205dc7bf001902ae2298d2903a5023e001801b00de022c07381b901f2419c03bd05f00d100a6043870100c203c42ef87b901ce03e40539067030a01a200dc08b0052014c37f86d10ce6000c3b5894b0fd624fc5cb8941185a1b943d48b75033a0e3c00d800d022639b471f81b51cc629c44c683b520460a9415e899b0ac61c840c982cd0f8e47ba029c6e50f522dd40ce86bf0d7a0af459f80728053006c020800d00061e543b58941128e24fc60b8c2b185a393c5cb8c810156023c02980771546408c08487c30176399c1e8810d0a021bec3e3887f00520e8c14141098ed625045cf8c2d2046252c3f589471c9e17a42f581190eba1edc91a810905fe1c14102889c8213042488f853c823317ac2f48941185a408c4a587eb127e2e5c4a38e4f0f7a4f14084810d8a0647ba084c47b10fe4f6c1d182b880ef1e54001800d00360104055808f00a61dac4a08c2b19022524477893f172e251c7278c17204204243b589471c9e40844a08c2b1902252c3f5894911de24fc5cb85e90219014e736876b128230ac640894b0fd62524612893f172e251c59a8e4f185a305c53e8a7f127205fc0a590210a764c9c4a681b914aa10f40298e670f860f4403b800880a717642f485eb0afe03d408c8a2b03ae341409a887f1252014a047c0410ed625046158c8112961fac4a488ef127e2e5c6168a81154a2ab43099327011e157c0878ddd2066399c3e182d9051a0f3495c85a5115a211c08fd1df0465043e3098b95185a30ac2f4810f051a0c5495c856f115a22a41fe92b2821f184c5ca8c2d173e30ac62087bd278a1fc43ee92b9238e3dac3ef408f8c262a043b5893f172e251c59a933b151e399c61b808e8157000c006801b00821dac4a08c2b190224fc5cb808b21e202ac3808aa303b21e343c780e714dd02ae006801b000643c4020876b128230ac640894b0fd624fc5cb808b154a2ab440280ab20b629c4073c2d3017f07840e792cf1dc902ae386870b0bd61ecc3dc8c41215608043e8408f8ed625244778941185a2e7c615933b26a240cc7b592b904da047a00dc08b0036011e34786d08077218c06681e105a5006e5d980ab001a011c00d803b01ce1db449f8aef011e03fc185919318ea296a047c76d1292309471f8a6d1cda06e40478317021e070c14f871f017d043e0a281c91461023e3b689471c9e267452d83cd25361ef4047875d223e32a2073c01b008e02ac00686810ed225044a38949182e30b472788ef20422df407381098f8602ec81983d1079e140408740e78d021da44a38e4f2042)))) (q (q (q (ReplayFast.packedGroup 6 0x25a44b8828b10de22143f58281064a408c91a8807245a505201dc01b0dbe022c00d86df03964b3c70c81bb013200ec8918c0e80774b3c1c48299007a1eba01cc029011202f4021800300de027c046801b0e46176407885e90bd600ec0dc807f00c2184c04c80f90f1e049c1c88039110e224c4b5836907e638fc16d82a7122e085a04cc6df03964b3c028814105320704162407fa3da006a01dc5d901e206e401d403990f620dc4068d6e8053006c01c80830e46000c3ca802913622a1c5558a7702be023c3b48ab3128230ac5cf8c2d273e14ec8118391064e4e8406c827f115a3dac11090708053006c01c8083065e1c8c001879501320f1c9db83cf07a22634533876d015a250449f8949129629bc6158c2d172e23bc3f586770c26408c014806d0f6a0a3429d93270ade22b416c807e805317943dc80288133006c01c80830e4602ac05b876d128224fc6168885172e02743c783d50132088a04ec76d12961fac49f8b9712821e54536898d0cee080485580bb051a027205dc6771882303432a93c50fa102de055801b0072020c001876d128224fc6168885172e02b453783910f1e052482d40ad81061b7c389808f04f203bc3b281b903764f9c076843d1a5102ae00d80390106000c53e8a67011e29fc33b878f1a36250449f8db9185a22145cb85e90bd64f14042885d0331023e1ca815a81071b7c0e580830117073c0df827d235a06ea041c5cf062e4b3c70c8387071606ec1f08299002a01cc0e281e1049d014601d81ef007b078403940398036000c01c89b1150e2aac532876d128200f4559861300a229dc0b083910eba06a2028c6130eda25244778941185a30ac0af89b10e461e541b290232572020c9168c4115a6014413f87dd115a12dc12c860909c213945ca408390be0a342d240518eda24fc5778333045e2c8419a8231073225046158c2d25722e7c8118613129223bc612922d15a609fc3ee88ad15c2207c429894e807b006c022808b273d00e600d87230006023c01c8e3b007a1db44a587eb127e2bbc0b380510eba1e3c5298a6d14de0ccc33b8201045e04a2028c76d127e2e5c4a08885185a4fac32a8c0d00a21c3437d80830133215c0cc406d8c2619dc3b6893f172e250492a8c4115a61f7437d4039811e000c3b6894911de25046168b9f1856059c00d87230f2a01b43ad875d00721ed43db8d9f079e0f3452a8a5b20464ae437a8677264e15bc456892100ff210c08f403980da1d743ad801b011e1db44a587eb128230b45cf81670e461e5404c803900fe296c33b8f6b0402408c04ec8ad11e501fe00d86df03961db44a587eb127e322c5778b970e4601345908335046203d402387c30dfe09e4786831f0376446c60440478bd217ac3208085104621a40ab81d7013900e63b6894b0fd624fc6458aef172e25046168b9f02ce2a8c52e8f6b009a0ccc19a9023246a15bc456881f1086246c8ef803901561f0c1ec807f008e08d2055c5eb013b40bc6c3409980da1d7400d86df0396023c001876d12961fac4a488ef127e322c5778b9702ce1c8c53e8a5514fe3e9459082010462026430587350f8607440eb85650dfe1c2c3ce82791e1a02b204cc94b0fd617642f485e50bd600743208a79095a228441181b9259e042c0a08e19038202b2036c01b011e000c3b6893f172e25040b38655013201b46cf83cf079a495437d8a5b0cee184c62087dd11ad01b636f87bd0f7e1bfc2ec82791e1a01b40f0826881331db449f8b970caa252c3f58aef02ce29f452a8a7f127219dc1e68c9b278a080492a833521562b4c3de8223016e15bc450879c811f000c3b6894b0fd624fc6458aef172e2504442801b0dbe1c8c32487130d7e0a2c045808f1c760264391878f14a601348f68a6881334fac32a88251dbe0b540bc408f94aa0f34533878f02d1022e00d86df0e261af40df8279039625dc7868269063e4b3c1c38c0f03c201b200ec5e90bd60072041ca5314da26343b686770c2624fc6dc8aef0bd217ac569880d1815014652e8a6f0eda2d8c49f85eb172e2bbc0c0403d94aa29fc0c683cd128224fc4a58b9715de1fac5338e630f1e20ac9ff8cad07aa0f5c272803d0cba014203bc8ef0bc101c615f8a6680c7177c3c6819100ce30145da802b8a262e7c0154053995e2952028c1d710c2055a026c5110bca03cc3e180cf21363b7c39a82a8808f001c0854039929230944a08c2d173e214a015c8c10a7e03748ab40298cee043a00ec085041e21a40ab401b80060034045801b00de007401486e516ea1ea40158365036a0ec4967878d0a26177c1128b3f09961eec04c807100d246b4031807504420222015c08b0052006c2b180a68053006c0148061000601bc043800d008600e4015878d0a26067a015c0390056006c001806f001a011c07c80a7078e419c096822100d1011e04580e6807300ac01480410036010c030801d000601bc043800d0bb2177c2f485eb037200e407c803b008e07841294047a59e022c772403b839e07ca01cc6130f1e0f1c71f839112d625a44b6883711f621bc6c688851c9e145428b813718a20da481082d700a100ae00d802900c2010c3098041003a000c0378087011a003403a80f10a2239bc22084431fb606bc47d8137005625bc4b888ef0fd600e41e883cf02a900e60d78c9103ca14444638f6b11f6) (ReplayFast.packedGroup 6 0xc55f8a51000a458a010c019007e4a34001803f000214e44d68ab702a2293ca1580210ed60a8c3af894103e230ac61688c118de062c038853b0b12228c74740718032000c25885990bde01b68f68a92807f00fc03680ff0d0a18843b691ed035a290a036c76b000b00144a0403f800626b455b815128561dac01f8941128e25244a58365185630b4460884f11de1fac041807100da075461d40718006491c03881a48107006402d84b9096618d4194875f0c2e185481c859f106602c439c40718006293c0a886c7054a491c58b821d077e087c08887130ce24734054406d800626b4456402d836e36c2000c003000200b405c8003003200b4037807d0086000404383a71b0a3c4c0348093030a009a032c019139500b600c800300023f740018019002200b402bc76d128200ce5ed806a805b0064001800102a600b449f8b9712822adc4d681d90019000600180010069009e0018019013e01f4078805700e9000600180d7000600640008011a37e2aa2000c76d128230b45ed8b9f0002009c0198b7d0021009e00180190eda24fc5cb89ad157e2ac49e2865500d900063b68941185a2f6c5cf8001006647b40808011802201948f2815e8003000c324876d129230944a08c2d173e26b4013800104aa06144298a3880cb0064038876c80231d7c30b80108003000c00c8abf0eda24fc6458b9712824d0c9cc8a9300ca081c46e917711ae000428286f3080e03f441c40118c2a3dac0084027800600643b68941185a2df44a3884f173e0544527942b188207c41928f6f1b362b7c58880e10c2a3dac40e8025055e009a03dc0190e1a0b7203bc16f160a072a038c941188200643b4894117b645e4615813b240215b43ec8ad280a7000c04f8f5f00f901469a3876c8033000c00c40478cf21074030403b8bca033c3b6843d127e36ac33340378372070c01740018a222e5c76e8000805f07fc0f78175002900ae0db80a080531a7407b401b863e113467740178eda24fc57789471c9e25045cf81310e221372009c14f113a0e8c7714011804e0ca431180128007000c00d8029002200bc037809f0f1a177c015804300761e342ef8017006e03e201dc5130dbe25ac4b488c7118214f42cc841b091a18fc3518250806f1b7c3dd87bf0dfe0efc09e80508057144c04f878d011a1c8c01580f902b6005c1ca896904ca235a015c78d0bbe0d9418b803712d225bc03b802a806f0d94289878d0bbe019c46e87bf00562244474904d0c16182402f83ef05fa017407d88c305e60352015cb9f162a00aa017c0110052006c36f80030f2a1db44a08b9f00762a1c289853d083625ec3b68941173e2a1c8c78a3b0a2614f401b80d9031e252447785e11362251c59a884f185a30ac3918aab02be03ec433842119e629dc017802b0eb634ac29d88ac80572e7c289853d084245dc4a8802a805f2a1c01b80d913620a4c2ee804704422acc0178a508077000c3b6893f172e0044014801b0dbe1c8c3c6803b0bbe2f3c3dd83bf0dfe04f4028803d00e1014618b8023047d00ee3b6893f172e1e342ef87bb11ba2f3c4a488ef128230b43918067002e00ec53e904d1ace182c0cb82a903aa0fb440a86770c262b4c0598326808f1c4c0578db0807b177c289878d128224fc4a48213173e23045cb880b11de1bd429e859911ba25e41ff89ae8077177c289878d127e084c5cb803a802300a400180110c3e00f4046809f00de02242ef8caf0f1a144c6c1890b0bf225a42b5899f03d223042cc9157081202d40d5877f1046042a01ec0110052006c001803d0052006c39180030eda24fc5cb805300ce144c2ef880b002e018a01eca870a261db44a08b9f0a7a106c88a403b80c6202a008c02900361b7c00187950022027c0378043011232bc2ef878d0a2625a42fc88c1013626aa008c723007626c45438aab0022144c01b815f1282038406c81a919520d041d18423115a15b440e8d2a80771c8c2ef878d0eda24fc5cb805306f6144c4028213101500a600d80290076020c023815b007a03e2023c0470472020c36f86a31aba41f431f81bb027a512410a842b030e07140f0816d0f5e0144222804d82ca181201ec003003600a401d8083008e08e43b6894911de24fc6458b97128230b45cf8a7727ce29a4056862f14de399c01e404781061b7c077827903821c5c36194490ae641f43a18b74807b299c8118a6f131a4d3c53486f51da61a8437d907d0ade07f43f4403b8052006c36f803b007a027c04480f9072201ec3518d5d20fa18fc0dd813d03fa08542158187064a05b44358051172e154a01ec01b0dbe00a401d803d02b61a8c83e8d5d0376085431f842b027a061c0b680510bb2011c5dc8162808f2ecc4fd403d9c76006c391800314ee294c4c68a670eda250449f894912962e7c6168b9715de322c47787eb246a408c6058335009a087c08a8a6f202608c41178039192a1f0c3ae870b0dea1f44136818880731db44a587eb0bd217ac40680468053006c001802900de010c01c808b010603e41c8809f078e1e3c01e80610266184c4b5896912e221bc41b88850fd6408c91a83250a2e0912045c029013e006c01c808301f20f1c001806f20ce01a42ec80f100ff06e482a403d8106023c07c40398052010c001806f013e006c36f80bd011200e401d80f90f1e0e44099809112d6)) (q (ReplayFast.packedGroup 6 0x1b48648e3f078e416c43c889109ca358468380a3025e1e72004c007013e010c000853900c2002403683a7003a014e0198968803b1494391809f00da038406e801d1be63824467809312ba258c1058d8d0fd601ec32e88610612395490b81d7077e02f4034831725590076391809f00da023436a86d301d617642ef802d00ee07bc0a081e703824794039831f12ba258c8c48d8d0fd60efc03d8053003903ae36986d50d8e03740708e670106017c10786fb0dfe15b402a826b12c613f43f5865880ab466c9fe81b30add00ee28c80548033006401d40038006091a074c00301d100d6001803480bf006402f40e780320bf2072c0190425038e00181168097006402540d78006035a070c01924a9037600c865481b700649e240d98006234a06ac01916ad034e00c8b6481a300645ac40cf80323c4a066c0030975032600181a4818f000c07540c580322f82061c01911b902fe00187608177000c9cc40b980323e5205bc003270102d600c8a168167000c76240b18006030a057c003268502b600180b88157000c9ad40a980323bba050c0191819027600c904c8137000c78b40998032313204bc0191929024600c8c9a811f00645cd4085800626b2041c0190f75020600c87bc80fb00643df407980060202038c00314c501b6001807c80cb000c51c405b80062a1202cc003156d01160018ab08083000c55f402380062a4a010c0190f31006e0018a4e8023000c53a400980060064309807d011a03e4864839d120a25a40a3807b07ae1a5c04286fb102e217400480110f320324467895d12ae431441b8883279a060c059401180320e7436a80110366255c3268b571106060c94340098006006403e80f9073a023400480110f320324467895d01a6082c47d819480231b5412d400980320e7406d864c800f000c00c801100060014003800900362ac2004c0190006001400380410ed625046158c81127e2e5c4a38b35001a184c0a3807b0caa00849e38ab70f7a04e41e68008804300645ed917903662422003c005000e2ed400180331561001e0018005000219dc3b5894118562f6c640800700d62afa003c019000619dc3b5893f172e251c59a807b0c26051c4a08c2d18561c8c02286550df601640038a930046146c28e80210e99016600c86770ed624fc5cb8947166a01ec30981470caa197443086fb11b6252c3f589411856016402d83a503aa395436c8d76800f19dc3b58941185a30ac95c80190cee1dac49f8b97128e2cd403d8613028e195437d8815128230b429c856f1142019400380e323c5019600180191472157c33b876b127e2e5c4a38b3500f6184c0a386fb102a2bbc4a08539009e02cc0f88065079a1ef409f833480cb000c531910b0061013e00c88d6808b19dc9b8402d83da1b8413e402b838607140a0402380323da2010c0030c2619dc4d6820323c614ec1928b550c6a062c106401b83622ab2002c0030032001400d8abf1bfa2aaa00dc0050002008400d8023005619cc07b8a8b0eda3bfc4a087251cb100ae3b58941219229b400c876b127e2e5c015831f005a1efc50b83bf02ee0b3c1c3402d8bb231749a04023803200146fe801b8006000400287231552054c563893f172e008c001801900522a4c9a18c4d00363772011c0032702008400081b70056008c54985812765008e00c8003000a00845548ac7127e2e5c000802b270250ac5278947109e17946268a17130e0efc054821f07c500860028649000200b401181b100522a2c3b68bb3128224fc4608c8b0041008e00c80c70ed625045ed8ee1225206c400c876b129223bc49f8b971282008c4ce856f0bbe39b497582730e4e3672016c003000a1c8c0008aa902a62b1c7368941127e1bfc4608b97191600b400186491d9a0084549402d8006006446085df2702285c001816b0c9200845498c5d16f6013c0e3809705cd008600c85df0a3200842f6402380321b3c6f0401b8dfe1be40d24005800a2ae40228019000600144d88aab15722afc000853914a205341049163128230ac5ed91790366481c2c488a300da3a3a002c005000600648df8ab6800b000c0168005000201940408019036e10743b68941127e43245cb80710e26006c01186c7160a3bdc0f3824f02de0e3c9d1402380561c4c0db817304d2008c78681e703de38f48428c0880e300649f383951e59019601680010032000c20e9343072a261a01fc003003226b453a92fb0722090471f905b181a01e4969806507ea0b5448b88610612016402e923521ce09ea016c003003200143248001007e2aa45528a4700e22b8c4ae896310de305c3f5876b0106022c0168a5a81170f34138408394da4edc7f94071800601b6040806c807f000c00c803f01fe39a455b403f8006020401f8ed500db1b1c389869505c900fe001800502b600040db8151149e50ac53a876b128230ac616806d0106404420d8329007e01c2041c00302b629d400086c700e31c4c4bb826903ce00da036c003003205443b5893f129223bc9a18b9711ba1eec32a8649209a0aa201fc0d1160a079c2ad4005800a00fc0228ab8807f1db49a380050eda000c55b893f00da000c6458b970a3217bc69188090dfe0efc97d81a5062e090c3fb8353087a21f2010c2c1049900160028aab154a19248f68019151617bc28c876d0426202c49f40058042) (ReplayFast.packedGroup 5 0x2924525867b004100960048cb90bb203a4003817b0ce600861d380c4803f0024006822100ae003a00ec025060615ba002c00901c624fc5778b97128230b4032800d000a01c4060868f187a114c00e805b003e1bfc8e1866d0156339418f808103ea244200ed193187a22f410f86ff0a620cdc04180f5044d0066022808f00b1003e05780e88013003c0048034802b009c037400f803a003c00c86490e4600543b64019804200740048001001e1a2c028805b005200640114029801e0024028872304aa00fc3b6893f172e037402d808512961fac4a48c2515de157c0dc871b038636c406480710142020424782df0f3900860008545001d00564a488ef127e2e5c2ef80830186039404e82a8801f002401a801d0012003c06b815b0eda250449f8b9719160144055804500c600840148077002900a606480b0802b06e42e7802b0029003e0048035001e007602b8040801f1c8c004800f01ae014402287230eda250449f8b97191600841b2806300f20954000807703f60072010c023015e02ec76580830c9e013a00ec76d127e2e5c06d836500c60214577855f002a0324038807d066600e419a4015862e173c01b801501360f841c3400f84aa1db44a08bdb001e00f4035803e801f016c8648a66801701b486483c712d2026400e4009a22e00060038043001202b4000809f00da021c73a8957172e033c049800b01e2025c04180890dfe1be2005c06d019e00a40494009800e01b40298001000e010c04f80790012003c339806d004203c403a809720b6020c04480f90dfe0154704895701061bfc03e83bf0c921c8c05a8f830076002a010c09f0c9219cc0368b81008e087c05281a70111003e03683a7001e25ac4b4886f17b600843158324801f018433c809300da023429c803101e2025c82d807d0106022407c83bf0dfe34bc007811d001705ac18b802d00ee02fc8c4838700e60674017800b03820714026403180c2038433c867300da0e9c018855f003a03e429280930e4601742ec85df005a01dc0f7814103ce07045828073063e462418783bf0ea21bfc040405d80da38244b187eb12c223bc06e8093074e025c061805f01122184110806903ae395402e80e70c1900c6036862b01a9002603c800700da0e9c04f8043011a002407880750062014c030807501e201e404f806d18da026482d86ff077e02f407c831700aa37cc7048093014a25743fb83531922385202ac6c701bd00c6309803112d625a44b88d8d17b61fac61b805502261bec1e7870d1e06363a018c61301c2037404b80c301d637cc70488cf12ba080c6c680310fc21474054400980f247b4004401d81ba))) (q (q (ReplayFast.packedGroup 4 0xc5c784824324ba397c21e898e800b015c02080190012015c02c8003003a1a1c00d81850009007602b801900e20f3400180070ed624fc5cb80810dfe30f200cc05700120164001801d0032010200ec6870616006a00cc32f00ae004402d800900b2001c00186490ed6251c49f884f172e0344006800b00360c1c00c85f100ce144c32e86970fde211411b8ce70091006602b80070ed624fc5cb800d062e08e2008c007001f0304001400d8006004405b89a71c7d002e784925d1cbe0bba001c009001a000c03683a7010e0184380800b017a032a005c009001a000c04380610e0201b41d3800b00de00546c28069018e17642ef807e8017018400580f925160024043870100da0e9c078829a80070024006800300ae002406480188007003c0018009001a00743b68941128e24fc4a58c2d1c9e2e5c3f5937b003e0144066805901b2016c06e80d1230a495c8118d1d0f8d007e004876d1292309449f8b97001a014402280cd00b2016c03280dd01a203843c2865d13bd0076001801d000e05f40b8819b04ba3514092401d83c6001a001c003001f015c004800f0019000e00f812b001200340128021010a011402c80d900b6006c3b6867b011e000c4a08947021a0f3c1e885e9185a213c37d865d20460072010c009004206f49b840218012) (ReplayFast.packedGroup 3 0xbbc00586ff077e03e48678080800b015c02080570012016400986870036004402d800500461db449f8c8b15de2e5c05d8007001a01c400f80b8801b000c00c800c8027015c00280230eda24fc5cb801d00e2024402b801100b6002400280230eda2504616801d00e2408c49f8aef242a2e7c05d8059010a001c30f80030c92004c00b401fa42a000c324804b01a2302c9108696803b015c020832f00ae0044004800500461db449f8c8b172e251c42780bb00b2001c001864901a6012c068800d0d2e211400c801b060e08dc02b8011000a008c004876d127e2e5c02c80d101a6012c34b87f312822e7c05980488033)) (q (ReplayFast.packedGroup 1 0x4840861f10de022c0198890800f00040048005010e01b40038093014e0c1c0058891242e0efc04a800280170014019806c800f001403680031e12) (ReplayFast.packedGroup 0 0x1404f80010006001403683a7001e0052001c00500da000c32480070112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314427 : (runProg 6 (evenMask 217) (s2314427,get4 s2314427 0) p2314427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h25 h26 h28 h32 h44 h46 h48 h58 h59 h64 h90 h100 h113 h117 h122 h123 h125 h127
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314427 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3993,Z849,Z849⟩,(R u1 Z1650 1),(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4119,Z999,Z999⟩,(R u100 Z1846 100),Z2658⟩,⟨⟨Z486,Z3783,Z486,Z486⟩,(R u32 Z1174 32),(R u48 Z2019 48),Z2811⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R u100 Z2251 100),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,(R Z4013 u127 127),Z900,Z900⟩,Z1701,Z2542⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),(R Z4139 u127 127),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u117 Z1886 117),(R u100 Z2685 100)⟩,⟨⟨Z519,Z3825,Z519,Z519⟩,(R Z1263 u90 90),(R u57 Z2083 57),(R Z2857 u127 127)⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,Z1491,Z2302,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4037,Z931,Z931⟩,Z1760,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3699,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,Z1353,(R (R Z2141 u44 44) u58 58),Z2889⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1535 32),Z2360,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u28 28),Z4074,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u100 Z1828 100),Z2627⟩,⟨⟨(R u26 Z440 26),Z3739,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R u117 Z2782 117)⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1424 u90 90) u96 96),Z2183,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,(R u48 Z2386 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z860 26),Z3997,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1659 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z302 71),Z3596,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4123,Z1003,Z1003⟩,(R u100 Z1850 100),(R Z2673 u36 36)⟩,⟨⟨Z495,Z3789,Z495,Z495⟩,Z1186,(R u100 Z2043 100),Z2815⟩,⟨⟨(R u6 Z647 6),Z3909,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R u100 Z2258 100),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4018,Z907,Z907⟩,(R u100 Z1721 100),Z2551⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4151,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u117 Z1895 117),(R u100 Z2689 100)⟩,⟨⟨Z526,Z3829,Z526,Z526⟩,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u121 Z2098 121),Z2863⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1496 32),Z2307,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3508,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z939,Z4042,Z939,Z939⟩,(R u100 Z1773 100),Z2594⟩,⟨⟨(R u65 Z409 65),Z3712,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z2764⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,Z1365,Z2147,Z2894⟩,⟨⟨(R u71 Z732 71),Z3951,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1539 32),Z2365,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u28 28),Z4080,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u100 Z1833 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z454,Z3759,Z454,Z454⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R u117 Z2786 117)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R Z1450 u25 25),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3975,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1585 u96 96) u127 127),(R u48 Z2390 48),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4003,Z875,Z875⟩,(R u65 Z1675 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3615,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4129,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1854,Z2677⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,(R Z1210 u96 96),(R u57 Z2067 57),(R Z2832 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3917,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2265,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4025,Z916,Z916⟩,Z1727,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1912 6),(R u100 Z2693 100)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3833,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1343 u25 25) u28 28),(R u121 Z2106 121),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z3937 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2315,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3514,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,(R Z4047 u127 127),Z948,Z948⟩,(R u100 Z1778 100),Z2607⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,(R u7 Z1116 7),Z1952,Z2768⟩,⟨⟨Z578,Z3867,Z578,Z578⟩,(R Z1373 u123 123),Z2158,Z2907⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3959,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1544 32),(R Z2377 u112 112),Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z4086,Z983,Z983⟩,(R u100 Z1837 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z472 u90 90),Z3763,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2791⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1455,Z2203,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1601 32),Z2396,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u90 90),Z4009,(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1687 u113 113),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3620,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z4134,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1879,(R u100 Z2681 100)⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,(R u121 Z1257 121),(R u57 Z2076 57),Z2838⟩,⟨⟨(R u70 Z676 70),Z3921,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1486 26),(R Z2297 u46 46),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3479,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4030,Z925,Z925⟩,Z1736,Z2579⟩,⟨⟨(R u1 Z386 1),Z3672,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),(R Z4164 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1924 6),(R u117 Z2736 117)⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,(R (R Z1347 u28 28) u59 59),Z2117,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3941,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1530 u90 90) u96 96),(R Z2325 u125 125),Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3521,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z4068,Z957,Z957⟩,Z1786,(R Z2618 u59 59)⟩,⟨⟨(R u26 Z431 26),Z3724,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u7 Z1124 7),(R u7 Z1967 7),(R Z2777 u53 53)⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,Z1411,(R Z2167 u122 122),Z2911⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3965,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1552,Z2382,Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3574,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4113,Z992,Z992⟩,(R u100 Z1841 100),Z2651⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,Z1158,(R u71 Z2004 71),Z2796⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,(R Z2219 u123 123),Z3098⟩,⟨⟨(R u65 Z835 65),Z3985,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2408,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z854 26),Z3994,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1653 1),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u7 Z297 7),Z3589,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,(R u100 Z1847 100),Z2660⟩,⟨⟨Z487,Z3784,Z487,Z487⟩,Z1176,(R u48 Z2025 48),Z2812⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2252,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z902,(R Z4014 u127 127),Z902,Z902⟩,Z1710,Z2545⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4147,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1889,Z2686⟩,⟨⟨Z521,Z3826,Z521,Z521⟩,(R u26 Z1286 26),Z2086,Z2859⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2303,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4038,Z933,Z933⟩,Z1763,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z403 65),Z3707,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1097 70),(R u70 Z1941 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z568,Z3860,Z568,Z568⟩,Z1354,(R (R Z2142 u46 46) u58 58),Z2890⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1536 32),Z2361,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u28 28),Z4075,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u100 Z1829 100),Z2630⟩,⟨⟨Z443,Z3754,Z443,Z443⟩,Z1132,(R u7 Z1977 7),(R u117 Z2783 117)⟩,⟨⟨(R Z604 u5 5),Z3879,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1427 u90 90) u96 96),Z2188,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u96 96) u127 127),(R u48 Z2387 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z863 26),Z3998,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1661,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3610,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4125,Z1004,Z1004⟩,(R u100 Z1851 100),Z2674⟩,⟨⟨Z496,Z3791,Z496,Z496⟩,Z1190,(R u100 Z2049 100),Z2823⟩,⟨⟨(R u6 Z650 6),Z3910,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),Z2259,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4021,Z909,Z909⟩,(R u100 Z1722 100),Z2554⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4152 u127 127),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1900 u69 69),(R u100 Z2690 100)⟩,⟨⟨Z527,Z3830,Z527,Z527⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u121 Z2100 121),Z2869⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1497 32),Z2309,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3509,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z942,Z4044,Z942,Z942⟩,(R u100 Z1774 100),Z2598⟩,⟨⟨(R u65 Z411 65),Z3713,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1105,(R u70 Z1949 70),Z2765⟩,⟨⟨Z575,Z3864,Z575,Z575⟩,(R Z1370 u123 123),Z2152,Z2896⟩,⟨⟨Z735,Z3952,Z735,Z735⟩,(R u32 Z1540 32),Z2372,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3563,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z4081,Z979,Z979⟩,(R u100 Z1834 100),(R Z2643 u113 113)⟩,⟨⟨Z460,Z3760,Z460,Z460⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R u117 Z2787 117)⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R Z1451 u25 25),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3976,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1589 32),(R u48 Z2392 48),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z4004,Z878,Z878⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z311 71),Z3616,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z4130,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1857,Z2678⟩,⟨⟨Z504,Z3811,Z504,Z504⟩,(R Z1213 u96 96),(R u57 Z2070 57),(R u117 Z2833 117)⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),(R u100 Z2269 100),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4026,Z919,Z919⟩,(R u100 Z1730 100),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),(R Z4157 u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1915 6),Z2695⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3835,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R u121 Z2107 121),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z3938 u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,Z2317,Z3225⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3515,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z4063,Z950,Z950⟩,(R u100 Z1780 100),Z2613⟩,⟨⟨(R u26 Z424 26),Z3719,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1118 7),Z1958,Z2770⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R Z1374 u123 123),Z2161,Z2908⟩,⟨⟨(R u32 Z751 32),Z3960,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1547,(R Z2378 u112 112),Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3569,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z4087,Z985,Z985⟩,(R u100 Z1838 100),Z2647⟩,⟨⟨(R Z473 u90 90),Z3764,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2792⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,Z1456,Z2211,Z3095⟩,⟨⟨(R u65 Z826 65),Z3980,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2398,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u90 90),Z4010,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1693,(R u57 Z2503 57)⟩,⟨⟨Z315,Z3625,Z315,Z315⟩,⟨Z1041,Z4136,Z1041,Z1041⟩,(R u117 Z1881 117),Z2682⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,(R u121 Z1258 121),(R u57 Z2078 57),Z2839⟩,⟨⟨(R u70 Z677 70),Z3922,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1487 26),(R Z2299 u46 46),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3486,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z4031 u127 127),Z926,Z926⟩,Z1744,Z2583⟩,⟨⟨(R Z391 u25 25),Z3689,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1926 u46 46),(R u117 Z2742 117)⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,(R (R Z1348 u25 25) u59 59),Z2126,Z2886⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1531 u96 96),(R Z2326 u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3522,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z4070,Z958,Z958⟩,Z1789,(R Z2619 u59 59)⟩,⟨⟨(R u26 Z433 26),Z3733,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1126 7),(R u7 Z1968 7),(R Z2778 u53 53)⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,Z1421,(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3966,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1553,(R u48 Z2383 48),Z3324⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3575,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z994,Z4114,Z994,Z994⟩,(R u100 Z1842 100),Z2652⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,Z1163,Z2005,Z2797⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,(R Z2220 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z840 u113 113),Z3986,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1640,Z2419,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z856 26),Z3995,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1655 1),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3591,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,(R u100 Z1848 100),Z2662⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,(R u32 Z1178 32),(R Z2034 u36 36),Z2813⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1476 u125 125),Z2253,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4015,Z903,Z903⟩,(R Z1715 u36 36),Z2547⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4149,Z1057,Z1057⟩,(R u117 Z1890 117),(R u100 Z2687 100)⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R u121 Z2093 121),Z2860⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2304,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4039,Z935,Z935⟩,(R Z1768 u36 36),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,Z1356,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2892⟩,⟨⟨(R u71 Z729 71),Z3949,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),Z2362,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3547,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u28 28),(R Z4076 u127 127),(R Z975 u28 28),(R Z975 u28 28)⟩,(R u100 Z1830 100),Z2639⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,(R u71 Z1139 71),(R u7 Z1978 7),(R u117 Z2784 117)⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3973,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1583 u96 96) u127 127),(R u48 Z2388 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4001,Z868,Z868⟩,(R u65 Z1670 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3613,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1005,Z4126,Z1005,Z1005⟩,Z1852,Z2675⟩,⟨⟨Z500,Z3792,Z500,Z500⟩,Z1196,(R Z2061 u112 112),Z2824⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),(R u100 Z2263 100),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4022,Z911,Z911⟩,Z1724,Z2557⟩,⟨⟨Z368,Z3651,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1905,Z2691⟩,⟨⟨Z528,Z3831,Z528,Z528⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u121 Z2102 121),Z2875⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1499 26),Z2311,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3510,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z945,Z4045,Z945,Z945⟩,(R u100 Z1775 100),Z2604⟩,⟨⟨(R u65 Z412 65),Z3715,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1110,(R u70 Z1950 70),Z2766⟩,⟨⟨Z576,Z3865,Z576,Z576⟩,(R Z1371 u123 123),Z2154,Z2899⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R u32 Z1541 32),Z2374,(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4083,Z980,Z980⟩,(R u100 Z1835 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z468 u90 90),Z3761,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R u117 Z2788 117)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R Z1453 u25 25),(R Z2196 u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z814 u25 25),(R Z3977 u127 127),(R Z814 u25 25),(R Z814 u25 25)⟩,(R u32 Z1590 32),Z2393,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4007,Z884,Z884⟩,(R u65 Z1681 65),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z312 71),Z3617,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,(R Z4131 u127 127),Z1035,Z1035⟩,(R (R Z1875 u5 5) u53 53),(R u100 Z2679 100)⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,(R Z1214 u96 96),(R u57 Z2072 57),(R u117 Z2835 117)⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1484 32),(R Z2272 u112 112),Z3158⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨Z921,Z4028,Z921,Z921⟩,(R u100 Z1731 100),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3666,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4162,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1918 6),(R u117 Z2729 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3837,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R u121 Z2109 121),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3939,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1528 u90 90) u96 96),Z2320,Z3226⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3517,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4066,Z951,Z951⟩,Z1783,(R Z2615 u59 59)⟩,⟨⟨Z425,Z3721,Z425,Z425⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2771⟩,⟨⟨Z580,Z3871,Z580,Z580⟩,Z1409,(R Z2164 u122 122),Z2909⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3961,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,(R Z2379 u112 112),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4088,Z986,Z986⟩,(R u100 Z1839 100),Z2648⟩,⟨⟨Z474,Z3767,Z474,Z474⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2793⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1457,Z2214,Z3096⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2399,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u90 90),Z4011,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1698,(R Z2511 u53 53)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3629,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z4137,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1883,(R u100 Z2683 100)⟩,⟨⟨Z513,Z3823,Z513,Z513⟩,(R u121 Z1260 121),(R u57 Z2080 57),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z679 70),Z3925,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1488 26),(R Z2300 u46 46),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4033,Z928,Z928⟩,Z1746,Z2586⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),(R Z4166 u127 127),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1935 70),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z561,Z3854,Z561,Z561⟩,Z1350,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2887⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1533 u90 90) u96 96),(R Z2327 u125 125),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z4071,Z963,Z963⟩,Z1798,(R Z2620 u59 59)⟩,⟨⟨Z434,Z3735,Z434,Z434⟩,(R u7 Z1127 7),(R u7 Z1971 7),(R u117 Z2780 117)⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,(R (R Z1422 u90 90) u96 96),(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3967,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1560,(R u48 Z2384 48),Z3325⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3577,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z4116,Z995,Z995⟩,(R u100 Z1843 100),Z2654⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,(R u32 Z1168 32),Z2011,Z2805⟩,⟨⟨(R Z631 u69 69),Z3901,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1465,(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,(R u1 Z1644 1),Z2421,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3996,Z858,Z858⟩,(R u1 Z1656 1),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z301 71),Z3593,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,(R Z4122 u127 127),Z1002,Z1002⟩,(R u100 Z1849 100),Z2665⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,(R u32 Z1181 32),(R u100 Z2038 100),Z2814⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),(R u100 Z2257 100),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4017,Z905,Z905⟩,(R Z1716 u36 36),Z2548⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4150,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u117 Z1892 117),Z2688⟩,⟨⟨Z524,Z3828,Z524,Z524⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R u121 Z2096 121),Z2862⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2306,Z3204⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨Z937,Z4041,Z937,Z937⟩,(R Z1769 u36 36),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3710,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1102 70),(R u70 Z1946 70),Z2753⟩,⟨⟨Z572,Z3862,Z572,Z572⟩,Z1360,Z2145,Z2893⟩,⟨⟨(R u71 Z730 71),Z3950,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1538 32),Z2363,Z3301⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3548,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u28 28),Z4079,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u100 Z1832 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z451,Z3758,Z451,Z451⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R u117 Z2785 117)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R Z1449 u25 25),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨(R u1 Z804 1),Z3974,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1584 u96 96) u127 127),(R u48 Z2389 48),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4002,Z872,Z872⟩,(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3614,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4128,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1853,(R u100 Z2676 100)⟩,⟨⟨Z501,Z3799,Z501,Z501⟩,Z1202,Z2064,(R Z2829 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R u100 Z2264 100),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4023,Z913,Z913⟩,Z1725,Z2560⟩,⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4155,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1909 6),(R u100 Z2692 100)⟩,⟨⟨Z529,Z3832,Z529,Z529⟩,Z1322,(R u121 Z2104 121),Z2878⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1500 26),Z2313,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z947,Z4046,Z947,Z947⟩,(R u100 Z1777 100),Z2606⟩,⟨⟨Z417,Z3716,Z417,Z417⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2767⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,(R Z1372 u123 123),Z2156,Z2906⟩,⟨⟨(R u48 Z746 48),Z3958,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1543 32),(R Z2376 u112 112),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z4084,Z982,Z982⟩,(R u100 Z1836 100),(R Z2645 u123 123)⟩,⟨⟨(R Z471 u90 90),Z3762,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2790⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,(R Z1454 u25 25),Z2198,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z821 65),(R Z3978 u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1595 32),Z2394,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u90 90),Z4008,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1684 65),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z313 71),Z3619,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z4133,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1876 u5 5) u53 53),Z2680⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,(R u121 Z1255 121),(R u57 Z2074 57),(R u117 Z2836 117)⟩,⟨⟨(R u70 Z674 70),Z3920,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1485 32),Z2276,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3477,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4029,Z924,Z924⟩,(R u100 Z1733 100),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1921 6),(R u117 Z2730 117)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3839,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2112,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3940,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1529 u90 90) u96 96),(R Z2323 u125 125),Z3227⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3519,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4067,Z952,Z952⟩,Z1784,(R Z2616 u59 59)⟩,⟨⟨Z428,Z3722,Z428,Z428⟩,(R u7 Z1122 7),(R u7 Z1965 7),(R Z2776 u53 53)⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,Z1410,(R Z2166 u122 122),Z2910⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3962,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,(R Z2381 u112 112),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3572,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,(R Z4089 u127 127),Z991,Z991⟩,(R u100 Z1840 100),Z2649⟩,⟨⟨Z477,Z3775,Z477,Z477⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2794⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,Z1459,(R Z2217 u123 123),Z3097⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2401,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4012,Z898,Z898⟩,Z1699,Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3632,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z4138,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u117 Z1884 117),Z2684⟩,⟨⟨Z516,Z3824,Z516,Z516⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R u117 Z2845 117)⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,Z1490,(R Z2301 u46 46),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4034,Z929,Z929⟩,Z1757,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R Z4167 u127 127),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1938 70),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z563,Z3858,Z563,Z563⟩,Z1351,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2888⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,(R Z2328 u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3543,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4073,Z964,Z964⟩,(R u100 Z1827 100),Z2626⟩,⟨⟨(R u26 Z437 26),Z3737,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u7 Z1129 7),(R u7 Z1974 7),(R u117 Z2781 117)⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1423 u90 90) u96 96),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1571,(R u48 Z2385 48),Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3578,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4117,Z998,Z998⟩,(R u100 Z1845 100),Z2656⟩,⟨⟨Z484,Z3782,Z484,Z484⟩,(R u32 Z1172 32),(R u48 Z2013 48),Z2806⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,Z1466,(R Z2222 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u26 Z847 26),Z3988,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1647 1),(R (R Z2429 u112 112) u127 127),Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314427 ok2314427)

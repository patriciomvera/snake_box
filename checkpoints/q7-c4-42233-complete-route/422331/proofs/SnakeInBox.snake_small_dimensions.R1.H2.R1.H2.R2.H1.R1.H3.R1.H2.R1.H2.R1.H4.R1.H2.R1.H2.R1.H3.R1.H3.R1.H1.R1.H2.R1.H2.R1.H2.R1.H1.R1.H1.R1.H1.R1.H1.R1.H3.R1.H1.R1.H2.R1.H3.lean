import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16643981329) (lf 286739) (lf 286739)) (lf 91882494582086001678942224) (lf 122610245001371) (lf 140204310257855)) (node (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (lf 516143) (lf 6778806339) (lf 3457321)) (node (lf 837756402579759250) (lf 963883583378350214) (lf 62129722712109) (lf 3359079)) (node (lf 319523) (lf 16040714443) (lf 1657386792662171696) (lf 14630821978))) (node (node (node (lf 303109) (lf 139648178307096) (lf 303109) (lf 303109)) (lf 1387137825643986964) (lf 16980353243) (lf 141303956250849)) (node (node (lf 84672462880915) (lf 136354743648356) (lf 84672462880915) (lf 84672462880915)) (lf 139650795946142) (lf 1603340847750594596) (lf 3424567)) (node (lf 1302559) (lf 58829979623499) (lf 132507057873101) (lf 3441009)) (node (lf 102815948431523) (lf 8855446076609906966672) (lf 9445818463007429755056) (lf 1105937))) (node (node (node (lf 684626317392527492) (lf 119858847760436) (lf 684626317392527492) (lf 684626317392527492)) (lf 16644513972) (lf 69825364451407) (lf 3547567)) (node (lf 47830836387863) (lf 13356277955) (lf 196819158614054) (lf 3195205)) (node (lf 10625473221738958618640) (lf 1679437) (lf 8855504637150434525356) (lf 3187075)) (node (lf 4094042157) (lf 1540282755446358086) (lf 3080313) (lf 15301640199))) (node (node (node (lf 647185) (lf 138550948364346) (lf 647185) (lf 647185)) (lf 8389107771) (lf 140202699612319) (lf 3195157)) (node (lf 10805780629) (lf 13758963909) (lf 131407546245323) (lf 3490135)) (node (lf 29139809902627) (lf 15906611405) (lf 8523735119) (lf 1187845)) (node (lf 4228243495) (lf 2039961) (lf 1711436585126035516) (lf 12482723857)))) (node (node (node (node (lf 1335429) (lf 17046683665) (lf 1335429) (lf 1335429)) (lf 434227) (lf 120960977551514) (lf 1153061708849987774)) (node (node (lf 1450129) (lf 131956025983066) (lf 1450129) (lf 1450129)) (lf 8523341855) (lf 811043) (lf 3244331)) (node (lf 6241361947) (lf 1477224663142154308) (lf 68726792478765) (lf 3539303)) (node (lf 26940786647049) (lf 8781650092566125297862) (lf 141303419363561) (lf 15301910628))) (node (node (node (lf 1613957) (lf 14362001448) (lf 1613957) (lf 1613957)) (lf 12349513876) (lf 15101305037) (lf 1157564758855909600)) (node (node (lf 10182728842672787832836) (lf 136355146301546) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 175926021685296) (lf 128108474425541) (lf 3359035)) (node (lf 4228112411) (lf 12175328519692063703115) (lf 130307900350637) (lf 3391859)) (node (lf 129204361715875) (lf 5839151123) (lf 203416228479026) (lf 1105960))) (node (node (node (lf 630801) (lf 131953475846196) (lf 630801) (lf 630801)) (lf 11584834534455804051482) (lf 12913148743045081579550) (lf 3195149)) (node (lf 5838725143) (lf 15235342531) (lf 136904835899593) (lf 3227975)) (node (lf 1335331) (lf 6241755205) (lf 69826572574827) (lf 3416479)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 136905775456441) (lf 16107044871))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 68723570860077) (lf 8265145767599913156766) (lf 3522841)) (node (lf 50031738707987) (lf 1630279) (lf 131407411962027) (lf 3277149)) (node (lf 55528357437477) (lf 6376005711) (lf 132507192090831) (lf 10201636888)) (node (lf 12819243183) (lf 52233044189259) (lf 17181941980) (lf 14362001425)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (lf 483379) (lf 68725718605853) (lf 141304359002353)) (node (node (lf 1812111379) (lf 15302656100) (lf 1812111379) (lf 1812111379)) (lf 8523341871) (lf 15369789635) (lf 3309873)) (node (lf 6241361941) (lf 14027399367) (lf 68727060930637) (lf 3195245)) (node (lf 1333091880732491784) (lf 12396716465226540220432) (lf 141303419347121) (lf 16107217008))) (node (node (node (lf 319495) (lf 15704342568) (lf 319495) (lf 319495)) (lf 4228177943) (lf 139103322218653) (lf 3195139)) (node (node (lf 10537345173) (lf 138554572243056) (lf 10537345173) (lf 10537345173)) (lf 1597507) (lf 129757943210210) (lf 3350935)) (node (lf 6375858207) (lf 129206375243971) (lf 132507057823949) (lf 3252619)) (node (lf 1053937981860438178) (lf 1810581) (lf 16712130775) (lf 12483354682))) (node (node (node (lf 1286289) (lf 109963645616186) (lf 1286289) (lf 1286289)) (lf 105015911211163) (lf 140202833862875) (lf 3326221)) (node (lf 963857191810515078) (lf 55530236715075) (lf 136355080077512) (lf 3195211)) (node (lf 6644080675) (lf 13758980293) (lf 7584210991) (lf 3359103)) (node (lf 129754184655018) (lf 2040023) (lf 17249018041) (lf 16912539772))) (node (node (node (lf 1695879) (lf 138551887888456) (lf 1695879) (lf 1695879)) (lf 8389107765) (lf 141302345490653) (lf 3211553)) (node (lf 120407194837147) (lf 5839069255) (lf 1071986469458690218) (lf 3318163)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 140203773485263) (lf 12080685108)) (node (lf 16040583343) (lf 52232909905947) (lf 210015244632158) (lf 1835025)))) (node (node (node (node (lf 873787397950718084) (lf 128653061865496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1482805) (lf 123709890977997) (lf 141304358904033)) (node (node (lf 5570224147) (lf 16913268860) (lf 5570224147) (lf 5570224147)) (lf 105015844126878) (lf 1053967672365564066) (lf 3473717)) (node (lf 14832345243) (lf 15638012101) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 10994736874783114616866) (lf 132505178579145) (lf 9445818464107210014896) (lf 16912523388))) (node (node (node (lf 1368199) (lf 17046683688) (lf 1368199) (lf 1368199)) (lf 170428463366166) (lf 1826911) (lf 3416479)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 6644342851) (lf 7449894951) (lf 3522881)) (node (lf 14966579355) (lf 129207314800843) (lf 139104127590605) (lf 3449251)) (node (lf 3288703019) (lf 1761367) (lf 3080313) (lf 14362402902))) (node (node (node (lf 1679533) (lf 125356808634426) (lf 1679533) (lf 1679533)) (lf 104466155389082) (lf 140202833862815) (lf 3260687)) (node (lf 1261025489527685140) (lf 11953940561512599404548) (lf 59930565173291) (lf 3359063)) (node (lf 11476983971) (lf 14832771277) (lf 7449960527) (lf 3473791)) (node (lf 7449485359) (lf 2040033) (lf 68726792364093) (lf 327697))) (node (node (node (lf 927837191354318982) (lf 128657222615126) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723570810909) (lf 9445746397716005126304) (lf 3227941)) (node (lf 102815008776339) (lf 113812943986883) (lf 1941613) (lf 3391845)) (node (lf 3154452519) (lf 14027448519) (lf 1144045712696787118) (lf 13422862408)) (node (lf 3288703017) (lf 12765570287405265141786) (lf 141304358953151) (lf 15704342545))))) (node (node (node (node (node (lf 548899) (lf 16644186232) (lf 548899) (lf 548899)) (lf 132503030849709) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 663569) (lf 15034171482) (lf 663569) (lf 663569)) (lf 516127) (lf 6778806307) (lf 3522857)) (node (lf 981871590655615122) (lf 963883583311200390) (lf 68726792478821) (lf 3408231)) (node (lf 385063) (lf 14966972615) (lf 1657386792661942320) (lf 1835013))) (node (node (node (lf 565253) (lf 12080021544) (lf 565253) (lf 565253)) (lf 1387141674136010772) (lf 14832853149) (lf 1157564759124410608)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 4228358193) (lf 1603336999258325028) (lf 3473719)) (node (lf 2214846487) (lf 58829979607107) (lf 132507057873069) (lf 3457393)) (node (lf 129204227498147) (lf 8855446076609772716176) (lf 811091) (lf 1187975))) (node (node (node (lf 900799099506311300) (lf 15033860148) (lf 900799099506311300) (lf 900799099506311300)) (lf 16644513944) (lf 69825364451359) (lf 3383707)) (node (lf 5838675991) (lf 13624713411) (lf 196819963920422) (lf 3227973)) (node (lf 123705863938201) (lf 6241755211) (lf 9298240007368015970476) (lf 3219847)) (node (lf 7315267629) (lf 1540282755446358038) (lf 141303956300009) (lf 15301927012))) (node (node (node (lf 385055) (lf 139650460008506) (lf 385055) (lf 385055)) (lf 33539064504365) (lf 140202699579599) (lf 3227925)) (node (lf 6789122479188201341064) (lf 15369576645) (lf 130307900334283) (lf 3539287)) (node (lf 55528088969251) (lf 8707854109071898132676) (lf 8523735087) (lf 1089553)) (node (lf 7449468967) (lf 15101141145) (lf 1711436585126035516) (lf 12483436602)))) (node (node (node (node (lf 1597573) (lf 17046839422) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 122060489179290) (lf 1153061708313116862)) (node (node (lf 1712273) (lf 136354072559706) (lf 1712273) (lf 1712273)) (lf 4228341807) (lf 7181459523) (lf 3309867)) (node (lf 2214830101) (lf 1477220814650114056) (lf 68727060930661) (lf 3359083)) (node (lf 1333091880732508196) (lf 62127843434569) (lf 132507192074449) (lf 15704342533))) (node (node (node (lf 1105927) (lf 14630469672) (lf 1105927) (lf 1105927)) (lf 1482900) (lf 16980386013) (lf 1157563659344281824)) (node (node (lf 10268876947) (lf 138554169589866) (lf 10268876947) (lf 10268876947)) (lf 175926021685280) (lf 130307497681093) (lf 3391803)) (node (lf 6375596059) (lf 120410416455883) (lf 139104127639757) (lf 3424627)) (node (lf 129205167055019) (lf 6107586627) (lf 2023651) (lf 12080021511))) (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 11584834534455803985946) (lf 12913288357382577569822) (lf 3244301)) (node (lf 118207768879251) (lf 15235375299) (lf 136905372803273) (lf 3375433)) (node (lf 2617548835) (lf 7315497029) (lf 62129856929839) (lf 3441021)) (node (lf 11879686315) (lf 1108007568553853078) (lf 16712130745) (lf 16107233392))) (node (node (node (lf 1695889) (lf 128656283091016) (lf 1695889) (lf 1695889)) (lf 68723570860061) (lf 9371954918371161194654) (lf 3195163)) (node (lf 10404224882845128286226) (lf 47833655337027) (lf 131407411765419) (lf 3342685)) (node (lf 55528894308389) (lf 7449747535) (lf 132507192090799) (lf 327685)) (node (lf 12819226795) (lf 52233044189211) (lf 16980476124) (lf 14362484822)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 417827) (lf 1567303803656044572) (lf 141304359002337)) (node (node (lf 3422724115) (lf 15705309290) (lf 3422724115) (lf 3422724115)) (lf 8523341855) (lf 15369789603) (lf 3375413)) (node (lf 6241624093) (lf 15638012103) (lf 68727060930605) (lf 3309933)) (node (lf 1400875) (lf 132505178595533) (lf 141303419314385) (lf 16643981317))) (node (node (node (lf 581639) (lf 16107044904) (lf 581639) (lf 581639)) (lf 170428463464486) (lf 16980353229) (lf 3219847)) (node (node (lf 12147957909) (lf 139654083887216) (lf 12147957909) (lf 12147957909)) (lf 4765294659) (lf 127558718603460) (lf 3375425)) (node (lf 10805829787) (lf 129207314784459) (lf 132507057823917) (lf 3375481)) (node (lf 1053944579064430763) (lf 1613973) (lf 17114783959) (lf 13422362631))) (node (node (node (lf 1679505) (lf 117660227125306) (lf 1679505) (lf 1679505)) (lf 104466155389082) (lf 123710025195679) (lf 3162383)) (node (lf 1253401) (lf 55530505150531) (lf 136355549880520) (lf 3178833)) (node (lf 2886000675) (lf 14832738507) (lf 69826572574799) (lf 3383707)) (node (lf 1433647) (lf 1761433) (lf 16712016057) (lf 17046683655))) (node (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 8389107757) (lf 15101321425) (lf 3277089)) (node (lf 102814874558611) (lf 5839052867) (lf 1071986469458493610) (lf 3342687)) (node (lf 1368103) (lf 7449731143) (lf 140203773485231) (lf 12482723845)) (node (lf 8781505959783715651750) (lf 12765570287955625001034) (lf 210015244632126) (lf 1835153)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 33538661834789) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 10134659219) (lf 17047486590) (lf 10134659219) (lf 10134659219)) (lf 139650796044462) (lf 1876069) (lf 3522869)) (node (lf 10805813397) (lf 15638077641) (lf 110016824881924623630434348) (lf 3309935)) (node (lf 96218878664867) (lf 132506252353741) (lf 8892402629997261095088) (lf 17046683653))) (node (node (node (lf 1630343) (lf 102266661453876) (lf 1630343) (lf 1630343)) (lf 1396149972701069334) (lf 52232909938767) (lf 3449251)) (node (lf 1677910035) (lf 5033746499) (lf 6644359207) (lf 3547567)) (node (lf 12819095703) (lf 129207314768067) (lf 139104127590573) (lf 3473785)) (node (lf 3020251173) (lf 52232641470535) (lf 3080313) (lf 14630838362))) (node (node (node (lf 918828892453732484) (lf 128655343566906) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550750362) (lf 140202699612375) (lf 3293455)) (node (lf 1261021641035644936) (lf 13490495683) (lf 13355938164705535475786) (lf 3408215)) (node (lf 15235080355) (lf 15906513101) (lf 7449960495) (lf 3539327)) (node (lf 3154468903) (lf 1843353) (lf 208915598770268) (lf 1187880))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 1859683) (lf 3309861)) (node (lf 120407194820755) (lf 118211393167559) (lf 62129722712165) (lf 3424613)) (node (lf 3154452519) (lf 14966989007) (lf 1974385) (lf 14362001413)) (node (lf 62125695672361) (lf 122610379350219) (lf 141304358756543) (lf 15704662122))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318457409680) (lf 122060556427418) (lf 1153061708850118878)) (node (node (lf 1187977) (lf 125358956118106) (lf 1187977) (lf 1187977)) (lf 1040447) (lf 876643) (lf 3162411)) (node (lf 1286173) (lf 1646665) (lf 59930565189677) (lf 3424615)) (node (lf 11678310534) (lf 16040714439) (lf 1657386792527724592) (lf 1835141))) (node (node (node (lf 1122437) (lf 12482723880) (lf 1122437) (lf 1122437)) (lf 1507509) (lf 139103053766861) (lf 1157564759124410592)) (node (node (lf 29138736029715) (lf 139653278580836) (lf 29138736029715) (lf 29138736029715)) (lf 4228259873) (lf 1603340847750348836) (lf 3506487)) (node (lf 4228128799) (lf 12175256455500821782594) (lf 139104127639781) (lf 3482023)) (node (lf 129205167038635) (lf 6107619411) (lf 811059) (lf 10201653272))) (node (node (node (lf 237585) (lf 125356405981236) (lf 237585) (lf 237585)) (lf 1531963) (lf 69825364418639) (lf 3178761)) (node (lf 2080563219) (lf 15235326147) (lf 136905372803301) (lf 3342661)) (node (lf 725166411895472272) (lf 5436448837) (lf 1957999) (lf 3375485)) (node (lf 4094009381) (lf 1540278906820018198) (lf 17249018103) (lf 15704342535))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33539064504349) (lf 140202699579551) (lf 3277077)) (node (lf 1269787) (lf 15369609413) (lf 130307900334251) (lf 3391835)) (node (lf 55528894275619) (lf 1695823) (lf 110621361578709332567638062) (lf 1187973)) (node (lf 7449600047) (lf 1117015867253129368) (lf 140754468831452) (lf 13422362641)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 3557187619) (lf 1810525) (lf 1148553160883421374)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 8523341883) (lf 7181459491) (lf 3178801)) (node (lf 4093911069) (lf 1477224663142154248) (lf 62129722662989) (lf 3391851)) (node (lf 1333088032240467976) (lf 62127843418185) (lf 132507192074417) (lf 15704563818))) (node (node (node (lf 73735) (lf 1835048) (lf 73735) (lf 73735)) (lf 4228276263) (lf 15101304989) (lf 3162371)) (node (node (lf 10537312403) (lf 139653681234026) (lf 10537312403) (lf 10537312403)) (lf 175926021586976) (lf 130307766132933) (lf 3440955)) (node (lf 4228112407) (lf 129206509478091) (lf 139104127639725) (lf 3506547)) (node (lf 129205167022243) (lf 6107586579) (lf 2015458) (lf 12080701492))) (node (node (node (lf 630829) (lf 138550545711156) (lf 630829) (lf 630829)) (lf 11584825526706189451290) (lf 123710025195735) (lf 3260685)) (node (lf 711652314142883974) (lf 1017924579749298371) (lf 136355549880548) (lf 3457353)) (node (lf 2885984291) (lf 7315628109) (lf 8523751535) (lf 3473789)) (node (lf 15906218155) (lf 1843415) (lf 17249018089) (lf 16643981319))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 4094074925) (lf 9371954918370892693662) (lf 3277083)) (node (lf 10404368998033204142098) (lf 4899528771) (lf 129207851638955) (lf 3162463)) (node (lf 55528894341157) (lf 6375989323) (lf 140203907735759) (lf 1089576)) (node (lf 16040452267) (lf 51133398278171) (lf 2089087) (lf 14630469649)))) (node (node (node (node (lf 1597587) (lf 15033630744) (lf 1597587) (lf 1597587)) (lf 417811) (lf 1567320846287601692) (lf 141304358969585)) (node (node (lf 5570207763) (lf 16107962480) (lf 5570207763) (lf 5570207763)) (lf 140200551866543) (lf 15772442819) (lf 3391797)) (node (lf 10805813403) (lf 14027399365) (lf 68726792429645) (lf 3342701)) (node (lf 58827831861283) (lf 132505178595529) (lf 141303419314353) (lf 16644087928))) (node (node (node (lf 1122439) (lf 16643981352) (lf 1122439) (lf 1122439)) (lf 170428463464470) (lf 16980353181) (lf 3227907)) (node (node (lf 12147990677) (lf 138555109113976) (lf 12147990677) (lf 12147990677)) (lf 5033730115) (lf 129757741859012) (lf 3408193)) (node (lf 10671579287) (lf 120410416439491) (lf 139104396091597) (lf 3408249)) (node (lf 1053944579064422562) (lf 14832672917) (lf 139654621749462) (lf 13422878792))) (node (node (node (lf 1417373) (lf 119859250413626) (lf 1417373) (lf 1417373)) (lf 12752216234) (lf 140202833862871) (lf 3211535)) (node (lf 18143619768341) (lf 55530505183301) (lf 1925227) (lf 3211601)) (node (lf 3422871587) (lf 15906480331) (lf 69826572574767) (lf 3408255)) (node (lf 3288719399) (lf 15101255881) (lf 1153058410315186360) (lf 17046757502))) (node (node (node (lf 1695903) (lf 15034138710) (lf 1695903) (lf 1695903)) (lf 8389107741) (lf 17248821471) (lf 3457315)) (node (lf 120407060603027) (lf 5839118407) (lf 1062978719843958954) (lf 3514795)) (node (lf 2751782947) (lf 7449862223) (lf 1080995317913600174) (lf 12483338298)) (node (lf 1450033) (lf 12765570287955625000986) (lf 210015244501054) (lf 15301640209)))) (node (node (node (node (lf 73733) (lf 136349643374616) (lf 73733) (lf 73733)) (lf 1387141674136125476) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (lf 139650796044446) (lf 59930162520101) (lf 3359031)) (node (lf 14832345237) (lf 8560226109437932765320) (lf 132507057873125) (lf 3375473)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 17046741118))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 136901614280857) (lf 69825364451415) (lf 3482023)) (node (lf 47830433718291) (lf 6644359235) (lf 196819964149830) (lf 3359043)) (node (lf 14966841503) (lf 981897982156300482) (lf 9298240007368016167116) (lf 3506553)) (node (lf 7315234859) (lf 47834326425623) (lf 3080313) (lf 1835015))) (node (node (node (lf 253969) (lf 131953878499386) (lf 253969) (lf 253969)) (lf 104466155389082) (lf 122610245099679) (lf 3326223)) (node (lf 1261025489527685128) (lf 13758931139) (lf 13355938164705535475754) (lf 3424599)) (node (lf 15235113123) (lf 14832738501) (lf 69826438324303) (lf 1105925)) (node (lf 4228243499) (lf 2040009) (lf 208915598770236) (lf 12080021521))) (node (node (node (lf 139273) (lf 136353804124246) (lf 139273) (lf 139273)) (lf 516155) (lf 827491) (lf 3375401)) (node (lf 120409073901723) (lf 927851487757353094) (lf 68727060930667) (lf 3457381)) (node (lf 335911) (lf 13893198023) (lf 62129856946225) (lf 14362386518)) (node (lf 7583703085) (lf 122610379350171) (lf 140204310388959) (lf 16107044881))))) (node (node (node (node (node (lf 1204357) (lf 16912621692) (lf 1204357) (lf 1204357)) (lf 131953275027600) (lf 999920078253801626) (lf 1153061708850118846)) (node (node (lf 1319057) (lf 128657491050586) (lf 1319057) (lf 1319057)) (lf 8523341871) (lf 811075) (lf 3195179)) (node (lf 1946378261) (lf 44535120453701) (lf 68726792478797) (lf 3457383)) (node (lf 26940786663461) (lf 16040845519) (lf 132507192107241) (lf 15301640197))) (node (node (node (lf 1220741) (lf 13422362664) (lf 1220741) (lf 1220741)) (lf 12349513876) (lf 139103053766813) (lf 1157564759124345056)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 4094042145) (lf 130307766132963) (lf 3522871)) (node (lf 6375612447) (lf 12175328513094859710530) (lf 130307900350669) (lf 3359091)) (node (lf 102816082649251) (lf 5839151171) (lf 679987) (lf 327687))) (node (node (node (lf 368657) (lf 128654940913716) (lf 368657) (lf 368657)) (lf 11584834534455804051498) (lf 69825364418591) (lf 3178765)) (node (lf 5838659603) (lf 13624729795) (lf 132506789388489) (lf 3211591)) (node (lf 1008894837821472912) (lf 6241787981) (lf 7584211051) (lf 3391869)) (node (lf 7315234853) (lf 1540282755446259734) (lf 16712130793) (lf 15704580202))) (node (node (node (lf 1302673) (lf 15034024008) (lf 1302673) (lf 1302673)) (lf 68723570860085) (lf 9371954918371161194702) (lf 3490073)) (node (lf 50031738724379) (lf 8412634141899923931268) (lf 130307900137643) (lf 3195229)) (node (lf 29140078370853) (lf 5436465223) (lf 140203907735787) (lf 10200743941)) (node (lf 11879702699) (lf 1794139) (lf 17181941996) (lf 13422960712)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 3557187603) (lf 68725718605901) (lf 141304359002361)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (lf 69823216705583) (lf 15772459235) (lf 3211569)) (node (lf 6241394717) (lf 1477224663142137864) (lf 62129722662957) (lf 3457387)) (node (lf 1333091880732508168) (lf 12396576851988690042896) (lf 141303419347177) (lf 16107044869))) (node (node (node (lf 188423) (lf 15301640232) (lf 188423) (lf 188423)) (lf 3422871575) (lf 139103322218701) (lf 3187075)) (node (node (lf 12147925139) (lf 136355548954736) (lf 12147925139) (lf 12147925139)) (lf 175925887369248) (lf 1062977070778040516) (lf 3522875)) (node (lf 6375596055) (lf 120410282221763) (lf 139104396091621) (lf 3539315)) (node (lf 837765199746654370) (lf 1810629) (lf 17114800375) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 139650057355316) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11584834533905444192282) (lf 123710025195727) (lf 3293453)) (node (lf 963857191877664902) (lf 1613893) (lf 131957033566408) (lf 3162443)) (node (lf 3422855203) (lf 14027432139) (lf 7584211023) (lf 3539325)) (node (lf 15906250925) (lf 1761481) (lf 141303956185273) (lf 16644104312))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 4094074909) (lf 9371950412022486253726) (lf 3178785)) (node (lf 102815008792731) (lf 5302198343) (lf 1071986469458690250) (lf 3211615)) (node (lf 88253503491431971867082756) (lf 7449731147) (lf 140203907735727) (lf 12080021509)) (node (lf 12819226791) (lf 52232909905995) (lf 69826438225983) (lf 14630920282)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 15101305051) (lf 141304358969569)) (node (node (lf 3422740499) (lf 16644833400) (lf 3422740499) (lf 3422740499)) (lf 140200551866527) (lf 15772442787) (lf 3424565)) (node (lf 10537361557) (lf 128107132035269) (lf 68726792429613) (lf 3162479)) (node (lf 10994520702001000833058) (lf 132506252353743) (lf 9445818464107210014928) (lf 16912449541))) (node (node (node (lf 1237127) (lf 16912449576) (lf 1237127) (lf 1237127)) (lf 170427658059798) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 139654620758136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5570601027) (lf 129757943210180) (lf 3440961)) (node (lf 12819095707) (lf 129206509461699) (lf 139104396091565) (lf 3424633)) (node (lf 1417261) (lf 14765555860) (lf 2039929) (lf 14362001415))) (node (node (node (lf 1679517) (lf 15033909306) (lf 1679517) (lf 1679517)) (lf 12752216218) (lf 140202833862863) (lf 3244303)) (node (lf 18143619751945) (lf 11953832472922519257092) (lf 61030211084331) (lf 3342673)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 8523735147) (lf 3441023)) (node (lf 4228259887) (lf 1843401) (lf 2072701) (lf 10201735192))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 68723570810925) (lf 17248821469) (lf 3178789)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 1071985919098699946) (lf 3375461)) (node (lf 2751782947) (lf 14027448523) (lf 1144046262788145326) (lf 13422362629)) (node (lf 7583703087) (lf 12765561280206010400794) (lf 141304358953183) (lf 15302008932)))) (node (node (node (node (lf 172037) (lf 138548666662936) (lf 172037) (lf 172037)) (lf 1387141674136125460) (lf 14832853197) (lf 141304224686305)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 1144019321196232862) (lf 1603340847750594628) (lf 3408183)) (node (lf 990879889489084564) (lf 1663051) (lf 139104396091627) (lf 3408241)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 1187847))) (node (node (node (lf 79791760533807327459983364) (lf 117659824472116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12416614552) (lf 52232909938719) (lf 3514795)) (node (lf 2080579607) (lf 97322144410151951708749891) (lf 196819964149798) (lf 3178821)) (node (lf 2214846489) (lf 1053955576194228418) (lf 9298240007368016167084) (lf 3539321)) (node (lf 3288703013) (lf 52232641372183) (lf 3080313) (lf 1835143))) (node (node (node (lf 385041) (lf 136351925076026) (lf 385041) (lf 385041)) (lf 4094124085) (lf 140202699612367) (lf 3178773)) (node (lf 10805780631) (lf 15369543875) (lf 13355929156955920744490) (lf 3473751)) (node (lf 124256223805603) (lf 15906480325) (lf 69826438324271) (lf 1089543)) (node (lf 7449468971) (lf 1646745) (lf 208915598639164) (lf 12080783412))) (node (node (node (lf 270353) (lf 138552827412566) (lf 270353) (lf 270353)) (lf 8523341883) (lf 7181475939) (lf 3408169)) (node (lf 120409073868947) (lf 963880284776317062) (lf 62129722712141) (lf 3539301)) (node (lf 3154436131) (lf 14966972619) (lf 1657386792662171728) (lf 14630469637)) (node (lf 7583703081) (lf 121510733373595) (lf 140204310388927) (lf 16107315312))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19223bc7ef0db210f440587f308ee10341d783d70856201c3f3808b01122864499864294331ffc50a85b90ff61cd43a487470bb613e428587f7142f123c25a4a1385e20f12499c54514260bc449985b8942b255450646d98b7a1fbc1d287330ea61b643f983db13aa1f5a4b8c9710db1284620b87f2941b13f42ed49db81fe102c475c4ed04b51f8e00a80ff139913a612a84e90b591c2e38584dc80a301444ed447189f212c2237c2670bbd01464aa8a11100e11c43ff846f081a01ac033805300a21a043f185db09f2142c27e87f70ff6123c5068a1509de0cf400a810311d528562fe85ac941b0fec2d686398bfa13ba238c63908e21fca31cc40d141a1fac2378a11100e022c04489b5100618e4321ca170b3918e640385450ace284c3fd8a190b761ccc39a86430c721c043a384bd0bb60bc450a4a19900e022c04485a1142f13e45024a158a061f9c26387f69427159c24287fa942328340358067084210ac234446f941a01ac033846d082e11ba507c43913a528364fe880b08720f444e988028e6f16ec28587369417245c3a24a098ea61c72503c57709dd281639b85ba92ab25543a54a038a8e121425e4a01892e16b24ffc209043908a6121822893fb11543f949fb848202cc12149f993d216b24fbc16b122927d60c3858093e713e424f46c985ee1b2403249f182fa12fa49ec17d0b5212fc49e872893df08cc3ab86a18e721a824f6c75713d71ce438246a58dc21bd435249e98026005424c49e782d6088a4f2c1ff031d278e4c9873293c307fc2c049df8a9217c24eec4210bd1276632186d913a9273e31f89cf13b2276e4da880293b31fec23f89d7925a12824eac0c30785274e2de87330c861d444cb49d188fe12824e7c7fb09f2140c40383b10bd5273619f840a939718442f349298b6624a235cc75b0556190632086b89393155c25e47db82d61f6a45fc8bf0df5270e39a85c0936f155c25f46678466061c154463f8fb605ac3ef863f133a1f5a31fc7db02d61f7c11589b5100626dc3ed85bf0e7a18fc33380a30186270a4e3c2d5093d27161d3862e9387036c01e87e713830f5c3f949bf8c3e17924dbc7eb07a626dc4da8242937b13e42f549bb8a0617724dcc17d098126de3ed816b044a1f7a4dac3d90fe526ce23f84fb093d18c63a186308c93192403249b1841208d24d7c5570cfd26b61d8822a9183082c12f821c8c8f191c027473791821cda4d5c3cd0fd526a61eb87e6934f1cd4471c6390e8e2322317c62f11c5269617883c0934709c42ef46cf8e821b3a4d0c5e90bce10d429a499f8c861d44466498186b60d5c257431186220f2a212c42708491a6e34d89810b751b3639286cc933b02cc11546958f16140c3c3467f850a17ca11ec23d0ba906363b78021003e1dac10482210d2a18e433f818c9337159c485418d804200740c64999841208824cbc2850be9265648e83c08dbb1ce436e49938ea61b620c6c17d0319264648b86f68ef7030c3bd498f885617a24c6c48513170bc425e4989891e16b24c3c0af01fe02824c2c4210bd5260e13082489303190439f46ed8e821bb24bfc28512b11dee3bd83cd0f051976379863780ca18dc32e497d84ce0922365c7010ea61b2a4bdc96b0f0d25e62b085f092ef14c402d496f92de1cfa4bac5f512e71d444b8c6430e6616ea4b7c18d0d071904341496d926a1bda4b5c023004224924aec2e3095d14d629a895c92d322fc34b496788fa12f24b2c47d098124fe010801f127d258e0f7807892c31d2434a495f926a17ca37cc7490df1257629b805a92b71bd433349598a9a17ca4abc2e309651a7634e87530d6525562dd863b8c761cda4a9c7370e721ada4a8c5f506ea17ca32ac06501da1954335c7430cd5253e32187510be9253639d8707097d1a0613085de8c7b18f4340494b8856184c2f449498672102a4a3c53b00b5251639a89438e921d1a4a0c9350d2524fe1058220927b18e4381493b88ba0f2a49cc417080924de320869a8d331bf434c49358ea61d42499c4bd1263245c399492f894624b648085be92571cdc39c87209253116c1e5492785de12f2492c47d0945248e12386a98c861aa2490c5250bcd247e17a83c106ea12f248ec6dd0e721d5a364c6570e621b2248dc3a508760bd41e048ff91fe1a5248cc20b04ce087248bc7530e01245623e84a0844f02cc11e822681ab08243a887570c8618ec34986b30d42087c15580d50469244e25984b106be14cc02d490d870a2432488c1ad09ed243e23f850309b51c2e3a287530e1524360f88078921716bc30a860492130d540e6805a920f0a5412b4905833a0962481c4930b59240637c88ff8e921cd247ec0c9018e23e247dc6a30e0f1c9438348f98302060c462c8c5000923de2d9829708ca183247ac257027a101237ec63d0df923ce061823491e305f411948ef8866016a476c29704ad23ae12b88e98c0216b2212c42500b5239e0f7815e8c931954319c04f0c661922472c547097d238e316800491c3125419d84f491bf0014027862d0e82191a46ec23311b71ccc46cc7530d39235e32987410da523560e6825491a714b4295805a91a30ce4467c45f0805233614685f29197142c464c2710bb9231e17c83350599231603286310e861952461c65500c923062ed88bf8c761d2a45ec2c5058613ba45dc0af0455) (q (ReplayFast.packedGroup 6 0x26dc122820b110621d41d2827f04be17d43ab875b0cb2190423d8a4d0a5e2a5626284b0952707fc1544a91913626dc547c78d0eae18ec2dd8896951b0b7c1664a8b8d7a270a4a0c3a51105199e4db8941105e2114452820b0f1a1d5c3ad86970d42190413f825f0cce28ea4a0c9b712812a2607488de950f234c2f34a8592c21d8a4a0c89b105a250442147ef8fde0044006800f0d612a0e0ff87409483082c35e40eb948203aa525c47d0d79250613f8763128217d2520c66b11851d8e12f8762936f226c441843d10e9251610882328fab067c27947d184fa098415447cf90b609f41244315862a0c642cd47cb8e561bd439387c78b8225144dd47c381860f1a3dfc53f00b60b9425a47bb835a29c427847b994e213ba3dac07706fe13dc3a181ae87070e0c18047b1890a26da3d0c7a10f5b22b428188a48f5322b445987a58a8e136a3d1c13902011e86456879111491e6623e8503093d1e5613089ba8f2311fc24f47818f02229c281889e8f1b0a342fa446b80e611b2233c46b00ea119a3c4c4950b5902162a38892804b0214012478189fa142c44e47658f02215a028c051083e1d923c0c5dd04ce210a3bec46f0bb6142c422477988fa1dd60be83bd8d7a13041de82368edb05ac48c476587f6108c3a1805a8ec7082c3afc16b04391d7613e82a88ea7123c16f874986760b323a1c4ef039a13da3a0c21104fa05f4119869d8d3a0aa239cc8bd091e0b9419e84ee82d305a448a40198f220062398c77d0e851cbe3cc87408e5b1e1439c472b8f2a1cc2394c79d0e5d1c9e3c6872c8e4b1de439547198ee21ca2388c7690e4d1bd63c487248de31db438c46e78eea1c42358c7810de901e63b286f0806b1d8c373402b8ebe00aa00dc01b0d610096012803480830094020403f80fa00b401f4011802201e2007c00f00f10036006807880331f2c00c47438f7200623a0c7d100311ce63df80188e631f3c00c472f8faa0062396c7c700311cae3da80188e531eb400c47278f4a0062392c7c300311c663d480188e231ec400c46f58f760062378c7a300311b9e3d0801880df01bc00c406d80da006201dc03b003100ae01580188d631d7400c407180e2006201bc0370031013e358804e80cb1bc4032464d8e32193231ac7190c69001639880048cf31cc433c46638e62198a372c7430e211b863a186e68da31d0c36846878e861a1a330c7430cc11a163a086848cb31ce432c46bd8e921ca235dc7490dc91aae3a486aa8ca31d4c32842bf8ea60afa357c6bb0d5d19a635d86688ceb1bd437041578e4a055a2d4c72f0b51196e39685a88cb31cac2d446518e4e16a215fc6bd057d055e33a815680cb196c032464d8cb20192027c651009d192e325804e8c6b193402740058c6a0012488c4971221264623e899091fb00bc47e48f9806223e2316c0210c59243623e8a4a8723151c4c64201810208020a0c07f028102a600f80a882df00840b74171804205c217bc03305ed0b5e01182d6871f020c1c7403f803a00fa1adc08307210c0e045835a860300ec18142ff80760bfa17ec03b0601010e01d82fc806b00d402143a381160e8a1cec08b07390e8604583a0873f022c1cf40b7804e02da102c0890409081e0448206828b021c0a24147810e051a020c0350081061601d890c819b00dc06640cf806e033a01cc0390309034601b80d085cf00a4173467786a22902316c47d090e122400281710c5a1d0433b4a818672100a53fc33909dd29f6183857e94f70ce41c4470f8e4a1c3a3a3c7470b7929e6273840894ef087434bc7390d2d1c363a4870c94eb16bc30347478e8e1cd2539c13904ad29c6290852300b529be0d2825494db04442ef46538ca60192535c1cd036129a62d984550c110b66186830f05660b62533c2790bbd07960f281e3046529960538279043d298e088821e8c9f013c378864e94c310f41d283c094bf13f42ee46318c620012361c7310d851b063a186c082b3056412a47478e921d1c2ee4a5d8302122425f4a5b8aae17c246bc8d700c929660d68254926324c42dc4a0994b212f2380ca090e0129662d183c492ef16042ee89430e3d14fe29989768a7b14f402c853e94af11f42a684be8e0b1ce438284be853b015c02a854085370a74039829a94ab0bc42dc89e3078d294e14984470be9294606183c4949f1c1439c87570be5293641688951136215c0ff827f055123fe47f821c91df10d4477442f885e10c402d4a4b8b7624c42604a4984c2216a1adc35b0739291e108827d04651ca639485a892c700e44b149f78ade0a54303469982d61a644fb4a458f9e01e2521c13b0795194e3a086528d331a6410e4a4185860cfa4c8c4bd1322127a51fc02700520eda51ec62b0c091c5e3a087169477082c10e4a39841223ca51bc5030bb528d60b984c08b0b07fc2c245c38b8616b2519c1ff0b0528c627c84b4945f06b412d46fb8e721bea516c20913461d2c35082348d4f1aec3534477882e11da508ca1108ed28ae276825c945325cc2f84a278e0e1b7a512c9ed0be1288e2a685f092ff16ec39a87490e8e268a3a8c7530ea225fa510c9550d011c8e3928722943f10ac3f94a1d8b6616b24aec4c712b9286e29789ca88ef1fcc23b89aa943316cc30244778fe611dc499c3d910051b6627d89d0846308c42614657846a23f411946438cae) (ReplayFast.packedGroup 6 0x5f42438237018e0012365c3c5144e1302334c6cb06190a960be80c305e200f452886df0dc618f433486a7031e0374152823894af0bcc17a88c48b531a9c2d449f58a3a12c2495c20904e21a623acc26115051c862bf892b0b75076e0ed8153032d1c7612b825b03d629aa363c9e10df21c7a360c2830ca51a1e2ee85db04ea09cc1a38686890712841ddc5a504390e3e3f9800f001a1cb217bc2770a2e1772159c483041a1af2116c50b08fa15343ac85f3045a12f438189eb12861c842ee82a30b0108b62a687590be617c423e850b0e3a0dc41c787210e3e1bec4f58943093e295c2ed82b30d821b1c17b83bb04591b061a486c105ad08b61168658871f15343ac85f106e21c7401985f3163604c423e850b0b0615fc32986d313ea127c37e874d0bb60d1c1c749f586e20d141c747598a9a11f428587570eaa1d6437d89eb12861c8c48a849f12d6295c4fa85db0bba160c0e2814b0692044c327867b119205ba38ec54d08fa142c38e85f10eae1d6437d872314fa127a38ec2f116421534285871d0b022c744b586f70dfa24d43a685f30546177238ec0330a9a11f428587210e3e1c7437d8943126a245424f896b0bb617742f981c505aa044c58d863316292c863f88b1f879a1fa258ec0330a9a11f4285857f0b020e34183849f0dee1bf449a874d0be6176c2ee8b1b162a044c0e086329637153428581e103ae295c58cc7010b012c5e09a80cc962b0dc409888c2962708d40f0823685d70e9c17583c496230294107821e91cb12144724b0f801e004401b4b0d888225e2187c08300fa0c3a585c4410be12c2630f85e8837705340dd8198960f05440b8495f92be1d12582c4870cb12c0e1ed881c8cdb1abc3a7465d8cda0f6452644498cba1122579c4310bd11b660b586d88cdb19b441a883304fe2a964b9895893bf26cc4b689de8cdb082c3364583810602042c14947810e022c50884788c8b14e44a3403f8c8a00fa359c4850d791a1e1c7804f0dad19b6581866d0d661f34400827f0d0d1ace2dd873f0c822bca336c20b115e1f243c787fd04fe097c2dd87350e662584355893504c6230410f8249048e25442f981610256024408381df00ca193446186310d1619b40cc848b01d91a1e552825f0d6e1ad435986970d5624d41318a3b04921a1c1234b0384fe17d43ab875b0c7619042dd8aa584be2a92526ca4d10852c0625e85a307812bfe28885da84d309a457ec5130bb927d652b850b13ea245257dc1c70bb905de2448177097d2be61618af586a20b9a575cae5076d2b6e210852f0bd529360ab889a92470bc4184476585d62bd232ac1d7031d055e0ab8aeb105a293444c827f0eca19541f38ada8ecb09fc3f887830bea1d5c3aa869712862464131892302c20f9c3b24af78d2e087a526c82d0fe21ef410582450c36225413f825f149a1adc35a86b30d2e1aac49a82631476092412385f50d0f25442f981610256077c46185490d0d25a64b4821e95eb0e9c1e041fb83f6144c2c04af384fe2bc612f8a9295cf2b9c2014aef8d0a0662576c8a908fe2282575c82d15c2225a574c03d06152b9e09c840895cb045c04e80b695c7097c1244ae1851a236e0be85bb11b6251256ec20b15b92b7e29285ea95bb09945314ad9869a18ca343c68703312b5629284b48fbf064c278415782ae210a0dec2690bba06f412346a98a2e05a2125c0ad023d085e123824b042e03b2349c34f07390fae3ef800d0022003c38c4157913620b456a820b02ae099c441827f15b21a4c49b86a9126a1d3c12485f507d611ba56cc27f15b2099c51d826302c21d943a289350bea2b6e1e889b68ecb220c3f887830f7a082c13382450eca11bc1a684110c960f444db88750bea0e943ab87550cb21aac12480e9090e001256cc883112e2554133820b08de16ec39a87330d5624d412483eb0be92b5656a889a95af04b409280dc95ab0f9c0ab882d04fe19563f887830f7a082c13389230e961d1434b86a9126a087c12485f30bea254408380910ac604ac32a49238416099c23785dd069a248c37481090222092410f8ad38d2e1ab2374c4130c6a1ba2568c1110d371a6c10f4acf801e1bc2566c00f0e55248e10589229597007c00e877b01b52b26199839c861f0c3c3f24ac79476098c562c16111bd248e13181bd12461a4a4cac445132a25e2561c54d10912b06423854910912afe2f485e70a761092240c483090218c20abc15713ba226255ec55711252aee32886f709412ae6072840485730ae435e4ab7892e068c2784ab5807a063a559c48f0a5212d2558c16b0d3628ea557c16b09492a161bf86768ccf153444a42638416098a0abc66702ae20b4448884307a22a1444b4aa18aae17ca54fc3ad00092a3e28d804f0e292a162dd8a850e69055e5508a8f113622643c287f3105a220c4218a9f0882110c44988970fe21e0c3de85bb0e6a055c39d4aad8b76267e4cf87329557155c466448b891606561d586bc82af1c1c10584850d7a0eb41d58aa9097e156c3218005032a05840ab4aa982f605dc4624a8f91362a845474aa78aae28a24c0c98107392a9641a8a93115d098e1318aa382ce0872550c3d10ccd2a7e2928a9711de179254ec17d0f612a5e29d85e69523007c01082208ccf199c5488a9711312a6e320875a952f2a5c44d4a99891e14942584a979086))) (q (ReplayFast.packedGroup 6 0x14e02987f28e0b05f43824761858e010a39cc51f0bc9014e02989a880f7043c15540678e7212d2029c06700a601ec40586171356200c2dc873b0e661c1c4c983db0fae030c034407b80f624ca23bc2710117082410f407b80a601ae2de8733126a19fa029c3cd0fd6019c029861910161884401879f00f60f6c3eb85bd0e6624d446c8993050a294c061895100d608e40f188c2810f0e9421e89a480a71ffc043880b00a6022c2d685b30fd5022e0338617100616e4399899311b21cec383879f00f61d842a782f107b61f5c06187c314a20bac2d185a70752130432b813111f1021e2a687fe80d71e7c3b080c305d608d410982150c6101a61788a0880cf022c043847708f2019c228880b07b22de2033c3cd0fd60f6440183db0fae022c043847708f210e4034806700d61fbc1d285bd13b21cca4dac51303fa16024a3c55505230a442f9480784e6144c3a347fb81fe10123fbc2610bb91f9e13982a88b430cec201457984f60952271c2c900850226164830080f3070c1544053936a200c4968079059e02243fb8053100e287c23d8b6880f31fcc033806900d6138c3f780890fee26d44018053100e287c1db89cf0b721ccc4c98497092a01e405587d707ae0f343f387eb05e20e9452844e380a6201c0448a1f076e1fdc4e78497092a01e404e840909c62612253c931072102264fe875700a6201c24784a701121ffc2bc87f3091e1fec02988070b42184c4d7880a8b43251c5b68a108af3014c403848f094e02243ff89b510061fec3f985b90e761c1c1c889a88113022c044806900d614bc2cd85a10c2215e2253c053100e287c0298807094e17aa508c4391446202a4fec63b136a16e440140539422014a4e0c0ff04b518fe28184a080a7019c034806b13fa014c31f848f09220cfc20187ef13821fac1d289b51006124c03c87fb0b7a1cd439d86b30e0e2ca41db80af04120faa594c48f0ff611ec17187e705e20e4425e87ff0a8a2dea4e0c3cd0fe51f6e133821e8c7f01ac034806713820fac31f84970fb626d440185b90e6a125403c89fd076e027404d84050fde2ca45bf87ea965312542d58b2896ff11ec5bec3a516e3082435e47db8fee26d440185b90e6a1be423d87da938318fc24a849700f2014c05783b713822dc2536c961128609e453682228c7f1fdc4da880308f61fec31f850313ad2dee045808900a62dc425484ab0b3527f64fe880b136a2de6507880280170e9400585b893fb10e44da880300d2019c03589c10fce27f43f585b90e66264c3f984510fde0e944d24b778e7616ea5bac74b13d612f25b9c0ff08112dc616282e696df0b145ac4b6d8fd611544a34b6b8d7a1a7c4794175842605d45904b69937a127a3edc2cf0fb6128a580c439132d2bd645e8af4953f218c54e885a91cf06b427a443191ce09521fcc5db0bbe1444135864687e7245c4c98b0087570eac54f41298bd210c429a85e681d70fe41f98129021203aa5b3c515138d2d962f98951167a076446144a5804600842524b63809e1c5428c4b61893a0eea5afc5bb120226ca535ca6b08091c463eb800f002200343884b5d841208ca5adc547108d2c3e4118849150620ea003c007161d191600386448dc7001c3714a87800e2a1a55fc007157d1efe00387be8f77001c3dd406f800e01ba3dcc0070f710146003805080db001c0364037800e00da038c00700e100ee003803a91df001c477453f800e14fa217c007085d29c60038a709343001c4d04535800e14d2212c0070849242600389089227001c489405b800e016a469c00711a5096608c825896b30d7c1734b57887a17c25aac3df016d2d4e1a8833c922b142c48a41038232040a47fc20911fe16ea46fc0b50455178e13885e282c724540b4816311bd2d460b2820d0441036606180d8969f09b40b68222969b010c1e54b4b84be082c34c4445888a25e25a4c22d00312d1e1d2843d07852d1621e85f49687100c5a0c38709dd2cfe2b8845f0c192cf609281270be92cee30685890c112ce60ff827112ed2cde15485dd12861ad2599c1e116652cd60aa814b04392cce0ea82a89663123c56a4771811e237a013c51d142d001e0038771004e08aa551c26d15451e1614a8254837f09b410e81bf0551001e0038784958b19e40b84a3f86e212f24f1c1f10541254e0d5829504b9061e138828504121d5c3ad86970d42190410e8233030e1e7613882a88ed3082414180c904691ac60b38ac4805316f44a982aa8017278c4d240098a9217ca003c00707b61da2003ca3f0f0a002c00480070052009c3ce86b1082e0eda3cecb33050a1e74003800b00121e14598872b129625fc3974b3396662cdc59a879c966f002c00480071662274c3954b338f0a002c0048007166a1e7421e8b32966b1e140058009000e252c3978a2d01862cce1e6873096630f643c2496992d217722aec55d0ca50a4e1498235025e17d2557c515155e2cbe1a485da95fb09dc57e43c58b7a278c1e2436f88420eda192c36f056a0c92596c6a7046d2cae06483c296530f2c1e78042964f1184201494d82fa25342dd40cd87a60332086c2ad021a0aa2592c2670e8d2c8e0d584f0947f103451f4b21850a08ca58ec16b13ad2c6e09e813904b11d760ff875c962b142c00c4a7d8ca21d12535c37f081127460b689d08dc714a4293805a8dbf) (q (ReplayFast.packedGroup 6 0x9ec16786f70b9e1bfa4a7c27110891bfe37f894f0bea30a43ab86fb1825253e452884f10721eb449545cf802e173c4b6894f099d25b6265859d06ae0b9a2e7c5cf04491bde4b185eb180a19dc2018439174e003c14a827b059e1bdc4b6494f85c21e860e8805a8def1bdc4ba88b88def16ec37b8733129e1e824b1cc05174e003c0f58963186a124c0af4c4190e222ac43f88b11876207a61fcb39104930f62a384fd12ed30ee0618a26987322d461bc871115621fc25388b0986b30bc18c8073002e004c173805702022e62619c4fd143d30ae3c08c2b114530c62ee885904ce2112617c497184907be0f781a702bd30b614a8297001d30ae45584fb116130a6417889d184f2a844f68a9c8ccf199c2f94c2583e207ac2784c238cba212a610c83911ba22da4b6c96d116d1bde37b86fd126a1cec2fa85bb116d307e08b8100980b301460ec07700ea0a6260cc8a3183222c260dc20b12f930664d988aa982f20fc42383911079305624284be981305f44164c0580ee29ac1288c0518112ef64398839115a22e4452888110420bc43cc817d01862ef437b4c1397f6303a608c89d10ee21a417889c8981f128c3cc884702d620c2604cc09174525b645488a1116a2a844b68798981b155c4544c0b8aae2272604c017119e0cac603c31905cd30162498bfc980705f43d846ff914620dc42682090dfd3006178886c97ff09445fec03902bd2fee23e848511392fe64538833113e22bc424847f16392fde43b887b136621e25fac2e309a52fce10488dc97e31a7c39a85b9103a28e443e4bef909621244238b5f108907060e086e897db23e41194b4996921bd25f5c05b06661ee2068c135013e0342498c9310fe52fa627e8547090a12f426e8be78e1a1c0a5f2c17b17c7156c25f4bd7801e2f5a5f0c5370bcd2e66535867708112a261db80a30d35079e2ce81e71731039e0738a888d8f1b6427d86c697bf099c50f866d8cda09225eec69103ad2f6e13882aa97b307a42ce4bd7801a004439441cf8b3e165c0e7820497ab19e43254bd384c213f40ff897697a30044006800f0e612e6e27e8b9a979f18ac3044b358d02092455cc40d157125be01e896f0b810f5622983d48abb157c2ae4207840e14f40e84ad98b2a163c0e8479d880a100c07b833300b51dc614284b9090e1dc20e1c2710d6e1d2c3ab879d055623244d181c316ca043c56c477184e208242f987570eaa1d6c34b86a1128619041198235134623240df821f166a04441a687708f63155c51287b0979b250c3fb498f8c3a263a5e5c9550bbd06a60d4800e979319142f549fb8c2226820e4c22513f608aa029c61f00a501e60e48078978f068412a41298ad215ac006405380a604a2322c0530c891b8e02986e2950f014c5434abf80a62afa3dfc0530f7d1eee02987ba8f73014c3dc400f80a6003a006c05300190046029801091df014c477453f80a614fa217c053085d29c60298a709343014c4d0453580a614d2212c0530849242602989089227014c489418580a6061202dc05300b5234e02988d28207096c12a8137020523760be88dd0b752f160298423083e016a31fc47f0c7d2f0e30c8a6897831244249872a959b014c0088acc948b014c22f846114890d7e1af8361076d2efe14288b2977b245c46c89b91713169411b46618cc219c20a9c5c104fa054a567c05300222b3a539c381081624a42018119171124de09e8a728dff05f423e816b09461bdc37f88d90d0624dc119818b05460872216c3b707ae0b9a214c053085210b402d4bbb883e10225dcc053001e003400886e6976313bc5d884f2976f16ac2ff84ee976b09f432b4bb380a6159c3dc84f30c0e2ec624b8baf83d606ba21ac0530bd210d4543442780a6109c5434a2785e20e4451383c6975b0df4163833c9757005c19b81b087ab014c199805b083a03c4202439f88f20f541cf4b89826a2e2208dc11b02892ea627e8846974f04f409b8404974b03dc12d4ba380ea01dc1504ba18aae211a577c48509b50b561c682d506111a160ed86850c8d054e39f86410e66236439a86ab1286098410886810fee09a44a28249048e0d3408484fd0c8e2ccc0a98aee973f15b4302404180a601025cec3770d252e6e39185809733072c1024b978c8e1a140cb47d78aae1f5a5cac21110752e4e1a9833e972329f42ed4b8f90b205ac4124b0f907609845874b8d82760a625c5c40b080604640804b89813e0402003c053001a001a5c3c47d093d2d6e5ad8848970b069c12a4b8386ee0d3c1d04b81835609525bfc4630ae218125bdc1f10ae92de6029800f002200343974b6f8a06142c43c856710f52db6285892a965317b459441578432055a4e8c50513a12da6029811700b519762f6865c965b142c4bb4a578066295a594c2190cb9055e2f68156955300c455447b5870e1ed24e4c4851391239e24b88e6951b1244546476186fa1d82255c4ab16dd2c5e04f8b16949f02ac050496380a6258a51ac9611475288e13889fe8ebb09843ae4a1f84ce1772508c28516b9282616784b293fb2cb4384496984e225a24ecc16b11fd273e0d684f083af0aac15781d7040126ae1048236935309cc2ee49338ac617cc0f087f2901727ac51a48038386072415747ff838208023f9c47d097d1fae4b985f28faf0a1423e817d149e12fa3cfc51f0bd5) (ReplayFast.packedGroup 6 0x2f5c5568acc9943079c2784c4d919a215a2c4c453080a31b409985890b17162c23c47a198da03c427587a0988b134c1718c8a96870ce45a14b4186722d0261ecadd0dd130e619c844f080500e62f58038964f262c4334199849a09240ee81988dff03c402d40398072118464586ff00e612a4593840506a203ec636806d09d62ff237fc46100ea19dc2014039991612a40f782e505c600e4228840508060f3465b86ff11a232844c1c00d01ea32cc02d46ff88a2100c65b896301ca19dc03b8c4500b6040400981b5045607440fa8c390dfe217c45488af04c230f237fc5c10e761bfc3838271182d1bfe4c1885f115221bc43e88af072213f437f49838b721d1c39a86ab130613f442d82110f9d260e42e821104fa260a622c0e5188a05cc1158c39198e217c13e8c4c998f2e542dc873b0e661c1c46c823304fa216c472885c996f114430c8cc10ace182a01ccc8b05c600e42694ca1996e2b340078bb916f2006400d803502a5324e548876e807300e44688317191612a42b384f11926331c6508404998f159c2788ca9198a331c3df4c938482322a01ccc8b05c600e42694241895216b201ccc8b05c600945cc8963095207bc01c845b08be0f9418b85ad0bee17f4068859d0482324a666c2f119971cec38389b899271efc10185948483045411580e38482038a01ccb990952100c33b8cc100ee00e46228c930f7d332617889b8998f32cc2ca4cc580aa03d403781ae9987217c41a8759115d18e631c8402988b19dc03b805501ea06cc0af8c44998319dc656845f0c1505be5ea816e997f07fc417409b813600da65ec4ef03da13d25a4c00d16f2003c5a48bd6997715cc3ea4cb9843e211265bc573195201ba65ac85d08de2122659c573033e13c2658c0fb00d91bfe38386fe986322fc50f4c19985616e439a86f91286306424f8c30995f18342018cad870219da655c267049932a624b81a909e1327e24b81a309e931b607880fb193e016a22ec45d18d9329e6528b789933100c64c8408994b00345678bb9159a0fac651c6f504c22ac2650c5f703cd327e55b806c993b258c1154c9b84fa2372127c27d049d2e561048b94993304e44b14c97949a215a64ac861155622aa649c101002606d456c4c9195f20b9c1ae840287670ecc1154c8f84fe2182646c16b1099322e18c84d091b7117c2308c5e8b2b0034080415d90c209f446d415b89320574007815b0ade181c2ca81f2975f2ebc2ef8a37149132262a68557114d321e1ff825a990b131426582e6871f16e439a8943071d320e14a845f0021320616d84d098ff069427a4c7d852a0a5c008845f0ada0e2214fc13d053d31ee5f988309843213c1048c2097b3125c5ec4c7990fe213451c881e94f7117c2b88a7a98ef00341f58acf17e61caa63ac56709e131ce40e80c3145931c663888b498b322dc454883518b222ba638c8a9106a22bc42584fd18df151c59c4c6d8b6a16b2635cb0f109931a642f846f109507be1d781ee8537005419d829a883b107402d4c4998d231242ed4c6988de21245068846823b04741154c6790a6030c4074c17982e2122632c8ab10e221fc1c888b098c707c43024c5d9246219a2bbc25f0aed2f66050806c91b7218445a88db106d2ebe340885895eb07c45ec48e983d607a40e8457790c222c45418836871f176c44c429b8536102a14fc075026e19dc205429b823204dc08041ef84f607bc14d829f071e12a461282df174e17fc2bb8c5300e231742e389888aef17fc61287fb0f3a01c40d284f103a216342bb45ff91d21e740d284f10bfe26221c7c38f174e2bd4150438f974e2ebc57a829b0c06117c22888bd071d2bd614f829b03de07ac4e08af498c3061c4cb4baf974e0a7c14d81ef0b421fec201806f00e22be41eb8c5e95eb07c445e806e853f2bd45d3829b095230945d7829e98bb003462e4baf974e0a6c57a84a903de23a461284051502040402a8baf09e20a7c2ff85ac95032a040064af5974e2bd414c4c5f80220e3a62dc40306322be257ac29b03e2301c18c8af4980f07c43ea8bb0853707bc603829b095209ec16f8b9918aa03fc2d6860118ba131462d4c5d8e5210e44ba872a98b71ca439380190de231664b68c5793da2a8258cc1ff0a8e13f458c4c558ff631142014c53801a0dfc5b94c3390be22a445a88af1866212a628c8ab153a20da5efc20b17bd313e2dd8c22953f2a7c4124c2390be308c45b4ac19582213a626c85f115222bc425820b09fa2f7a32ec861117219744264c13912a224c4b6882c8537304c14d4c4b916e22a4437887d15420bc44f689c88ecf2b2c3b34c4990b613f442e4c47915a13f44594c13980e12a44748c1295c7082c571493f927e1dca603cc0703de2e6407f8c4501ee09445d38c47054207a403782dd0f41311e2018295119e1144008872c988b19dc1618070971f2e3c41d4c4385e22642603cc07053530d62ab88aa980f07bc5cc81371826117c3008c35002200340808057180d30d661a82c50b5930d64fc806e985f216c42c885f16be217218bc31706ae0e72609cb99026e100c33b807705313016006801892db05f44724963813a307a37fc74d0fed1bde43085cf909a1d8c41b41ef980a2e9c007896303de30bc2e741ef892607ba2e7c963180a2e9c0078295173217ac33b8403087203dc0f481eb03e2)))) (q (q (ReplayFast.packedGroup 6 0x285a512c7610795235e0088007169904a619c856909dd036e09484c701b62b84226889a8253235c06d8439098e04a443788a910fa155c512898c825310e42dc873b0e661c1c49a89930be217d44bc85570ff21e2c435887910621d941788a550252269246bc0db0872113446b8835180622a246bcaa71125036e06d88d7113502ce1db80b307c904a609685a3075204a246bc0db112e036c2dd873b0e0e335a120c0ff04ad036e263857b0072105c3fd83b707b60f340518ce5048220243e988ad107221cc4408821090a0bc401e85bf0e761cf4366870712b60c3418584bd17ca036c1b583450182235c1ad4ce5978212d2120c5b50b5a170424884930e761c9c12086f099c70cd40384cdd866a004266bc82d153a224a669c5ab096932562dd87330c7624d42f98ba115421fe43e2878b038622aa5fac837116a2fcc4264bbd906a22a442581871541285638c872b17e61bc2505c0fd18bd281e00880fd081527b62b7860a81c709c44254025804a038a1d7c82910f205f460a4039875e00e22f2c47d13150d7600c8a150e4d0b761fe825683df068412e403980722fd401c81ef05be0b6c26741ef940e17940f780390586281c162844f192a0b7426282cf0b9a171c1ae845f08c2181c2b7801086bb27b41ae42dd940e0b742f2c61b0bc90b7601c8a0705862b9c669840901ee0b142278c95099613140f782cf05ba016c1f083d114162ef2669c45f02b20042505c5ed08da170c5054c9587b2281a640c20303a13186104869897eb0b0c2014b43869a177254fc27d10b10d7643188b904c20d72503ca07007128ae56c805a9417282c0e5825494170dec1c3859c940f0b7c64044a993d6262a227cae7168632f400843b38b5e18220acc5af0c2a27da01cc4a902b200e41d981ef0bd6113c4c8ccdd18a9113e1678a8516e62b9c227845f08b6282c39387190e5e1cc44c88727003213f463786f09323131426586150dea1c9453a850305e215144c8444f950a2b9c21c8a0704aa069c007844f1126226c60487b0940f2dcc393872918061bc2254c03903de17ac2548a6f0f3912a651581ef007229640ac83b3095216bc62980190e321cbc4c486f516da1bc2254ca2b03de00e452c84a919aa2dcc54f44a9945607bc01c84a919aa281a515c1ef007229640ac85eb145616bc30a85670c0d28ae0ac84c50072132c57c8b73076601c40378c9115ce31823dfc401145505660ac84d10f7e00e40f7825504ae069407b8ce482b312a464a87bf007207bc5fa84c719a606b40ac815e99a72d0c66984390ace118422d8c5319521cc439586f10e4a0bc42dc873b0e661c1c4c989b90b462692629c46101fe254c629458d8b1a074264ac0390f7e1e740d281ef04a90d7645288ad06ba22e23dfc7bf0072338c542840901ee335c0f78c9509a13396170805a99c700e466b81ef19b9338664485f099bf22a445a835d11412f1e22888da8f7f12a466b8bf5007207bc66e8a8508122f1c07b87be99bb2f1c66dc403080a0d4407b805a99b306845fe4cd78072315421c8a8516e61cac3938cd7154e1ca266bc4510e59334e21c8cd319ab100412b4c618872314c1f58bd716f231845674cd396e613bc39587290a8a28a24ecc8a9113a211c4ec8830992b0b8445f4c8d8a9228a2385c4fd0e16297a642cc8d106d30a61388a5e969306b412e4a0b970a003a45fcbc700b50d763cc88bf13750b9e5058a5e84831c1c54e41af8ace2faa01cccd300720b9c1208b490996321457c805700b20d741e885c70806102457387a308da004c4fc80770ad206ba235c07708d527b64f68abd18992d261738c94835f06bc2794a9f80de01c40368b4893db27b43ab86fb13d62a7c44987991851334e1ec803898530a346144cd1949a2182667c9f110450b9e173803904823312665c26110922a0c4114cc799322e6433b807512c533161ec8c96996f313c4114bbb950620c2503ccbd1686281a173c039095216b42e48224848307bc01c8241063216bc57c82e71922015c5dd846108be1e8c2ca89f90ae617343034c958632133a645c759105d31463ac8018848300e42d782409877214442e8853101e30ec42d4c4f82fa291a01cc3af0071312e2ef8261134620ea622c26104e220ea555cc65062f177c2ed8a4909fa1a0442e40398bd600e20e0ca4d10c504a655484c0807300e464581290382131c18b83cd11362aac54d49ed98a227b464a4aab862e0f343ae889a862f2b8418b8ae10ebb16ec39d87330e0e24d454f8aab0eb92b8645b88ad107221cc440865d890a0bc432e4a9b90be22a441a8557153a27b4466475d90b62b84418465d999616fa2c1c10f055d0706094803907ce1d745d481c9172a313c32e85890c4a1cd439d8549128625843918c930b0607023aec85f115220d445a88b7115e15244668a9b0eb92ea6404879b10c622cc0a988b8955b217c1468c588f431d9c61e462590ba2ca442441c189fa297c50685490b0215fc08983470381162642d8b29108d027e04f803688e72ea4424445d84fa218a18bc85f051a312a094c45d191612a45a18039188a11cc18b812888bb322c2548b4305ca00e46228589062e16245738625194216343d0845d080904a60948625194111ce5a1812909e232a4556840508ea11cc6504aad998a1efc0cf8594825315142b581291772) (q (ReplayFast.packedGroup 6 0x125419d844e8ebf08243af46398ace2adc02c85ab0c7204a42788cb302ba0cec6798cf719491efe03f8567156e069447084f109e60ce43df827b052a0a5c63b47bf8b561efc59d48e380aa238a18cc31900b533e667a872e9767116c50c41af835e2ecc02d4cf788c2182a67ac6810dcd33ce3008cf30809032e0658036976716ac1998bb299e731b4128829883ab1c1c39185510fe607542c04cf199320eda35cc6b9154133be0d289c0884f03fc03840db884e17a203fc0db00fe1332676c743135d33ae116889499cf203c340881e99cb025405446938b3a1a4c2794ce38ab223f203fc0db09a201fc1eb889a972f156c5cb4cd783422b62668c14d172d33360d68a5904b604dc07b8a71183d326e07e825a992b07ac12b4c8790de105c450847d08060f3418f887d09b62f9c4c647d594e215ac3ea4c7b81ca2b8a62cc25f0551311e42b820b1085308608781d6861b020c03e87e905e20c325eec065021e2f720f0c1e10be5239e473840a983f125c094800f0ad632a25b4c49506761d0a5a6c9a7066613d2570c495067604a45708a06934f2e9402d407f80fe036c26883d7112d239e47380ff0e5514864d385ba80ff036c03f8521112126be5e2879c80ff26bc03f89f388421e7a496c83b163a209218cc31911c501fe03f89d28a43036c1eb84d080ff036c26889af00fe0e66290833307320b8420f836280ff26bc21c807f0a462f145cf8b69125a11f44f983b680ff25cc2dd803901b613444d783d7169a0a1423e873b0e0e2a6c39a86f912d61cfc320863b0be6151403f8c1f149a33440e1883a983f10e460f840d184101fe03f80810559307e20285a105260edc6368c1e98431cd444c8ba992861a0442b4b4d935e2d3413d8aac969b036c26889af07ae17cc2a28439169a16843fd879d156e1cb25a6cbc5034a321c2794b2f801a2b3a56dc36709792ab612b825501ee2ab24d4c51713511d2624a8748959b0d3424f4aad834a016a03dc73f0c821cd44a1827500f6177a553c9430df214545978b86953700cc01884c094f30ccc1b147e783f21f9a4d7c0db09a226bc1eb889293e70b3c4f98038935f16ec3998935135d267e0998115028923561db83df15c9189637c894313a2303c51b89bb0692044c37445e38e1a250c51b8ce7121d106e13889ba83f7155c42d40db83f612b459880da852702bc1db40db81b60a4c459883903fe22dc456854703f616ec39d87230b0213e420d40db83f612b459880da8a87150c39a40db8526036c2f18aac883717ac55f841b0c51178e149862501b707ec06d864501ee0a4c2928acd0b761ccc49a88d504f6095a149cadb03f7178c14981fb175222da149c2930bc607ec3d7ccc311690a4e14981fb0bc612b43128a170dc614a447146c9890e12f2312cc890c4a16ec644899e8c4b209442d848512990a4e0fd85e314f20c1414945f186260f2a149c625172a16ec39d87330e0e24d446c829316522b0c46642938f5e1f84412854d129a05f44a382930be2121c11b84c3077e0dc43644a798bc6134a518c9431462287a118c2f1046201a24afcb9f178a2baa471c0b519d51d7631b86d70eb9178e2f1851d154d037609780dc8cab099c105824682f70d343d0412782f6195206ec12701b91d76185830d068a0d6a2f1c1fb0bc6218c41c88b70422326a2f1c1fb0eba2a6a256c4ad007107ee06d81fb0dc6178c07b811d14f2096a2f1c0db03f61b8c47184f912be041427c85bb0e6a1cec399894312c21c8c49a84230bc62d34404879b0fa622e441c8c21109e22cc0ff827113fe161414182810b02059c1b583470c912d3607b899708722d322f1cc471172178c4274c478bb60a145fa495f915e22dc45a884b0a9a22dc5f9895f11912d3620384e704b507ee0e481fa959b2fcc62c48d5991217ca2a1c70d09b507ee47180db095a134c0fd854300ae0d541b08b73180507ee12281fb169a23520fdc8b7117220e40fd85ba91c7036c28e85330a7e2ef446f843909f22b345f985bb13a61cd445c88e3109d2fce14288b6977b03dc5cfcbc508092b366108bf5192a2ef23d4c493092211ec263873104f6261422f87a8930b0a5c14a800d13091ea603880ff0ff6102c2068bf50ec22b345cf883510961ea44d14b9f8b7e25fc39d8823107e1c1c5cf88dc959b24a405c8acd145a212a566c5bf12fe1ccc41188d902fa08e2398c5ab098e2cec22f84610482124c248806f000f00445668acf000e1c9c392803b090a24a42dd8ccd0e612e7e104883d1992208a4c2c27b052a0a5c4c248cf99c6233a4c2cacd159e2fcc1f547a982fa1d2c3508b5c8e53117c5cf468590e20bc443f40db930a036a1a1cc7b108d036e55380db19ae22dc45c8be50922124c39489c3115a121462388b312861c3450687a9081a0c7c5b941fb915a22cc2a38485188e1e6c40487350e76250c38687230e0e283452f87a909ba07ec25f811306861a1266bc0db19ca2f9466b88bb1781335e64485bb0e6624d42f9827b19ad33ae5e283b6865f101420180f7065e016a674c8ab140622c2673c40d063e100a672c0db19122d345f28cd784822f04249849108f625343784c7181fa095a5a6cb4d18e1300e5e28b5596aa0eda463c8c700e12f9601c84b4969b09ec64a4b23801a2b3206dcaa701b52b862b58b22883b106420e4aa78072) (ReplayFast.packedGroup 6 0x26ba18cc07f13f601fc066808f098e12b418c4129891e159c28e8ac90252328218cc45b004e0ef4228845b0b721cd44a1845f05fa0c6405988e3081a0fec29f84b5151a124c45d8cf486330c642dc43bd915620dc438865d10fd0c6639988d90e6a250c6258bb7172a10342ec8a89196e20ea066c08f095a01fc0668b3b0b560c64305858709690c6604784ad00fe033459d85ab0b1e12d20dac35308150336066808f095a04cc2118bc500fe023c256853f142e12d447485ab092618140da858c819b023c2568133178a163c474808f095a04cc2c78a17019904ce20283b7026e258a066c58f178a12d456c84930369023e03f808f0c2217a45f08424811f01fc04784510199023e099807f116a228404783190c320336099889680471be44a1870d0045023e099807f077a0a5414b8b230ada023c67d87290b5621f403f8295052e2c8c16480cd0412072442540cd915201fc14a829716460d9413d88b5114203343fd840517fe233a164c33919d9023e2c7803900fe17e42c98133077a0a5414b8b2304f622d445085051152023c43e86250412212c47185ad0592126466b8bc500b60cac20142c985960b2463e4625852a0a5c591858f0a0a22a41b2827b019a101420180f704a20cac51540cd8a0611f440087cd0f26103451b8b910e960e9c3508656811f0d9403f83cf10de03342068a370e961d3c37d86970d4219043cc82d1135a212c10488010f26212c0718a2d16ba0aac10f808f024623e2066c7fb019a100a282c33915c2239a1dec07f13f60ef220dc51f13950c6623e860b0836159c381831911510ef603f83bd0c32114409988b51142105c49c83d70a0a100c4548af90a06321c2a2860b026e18e220dc60b0a8a12fc0be8834877b0ef409988b51142217c13089bb0e961a8420d43bd826622d442f807f1152159c1de85050c4a181c2d5827d04221a04357c26112861aac3fb824709f21f7a312c1330c4a1a0634f841a8c4b04cc03f8a4503d607a422f8567116a250c3fb84f915ea0c6c34945058ace217c45a82610c1618143ce827b0b5629c427884ef184a2b240c9833b19e60844123840d0d5e1d3c2ef43bd826622a403f88a1077a113e34f885f0837313c41a43bd8b1e00e42c9885f116a250c4b08681081a113c53c83bd08c2307c39588350ec60a4c42543bd889e00e42b38cfc864b1ccc46c873b0e0e1cd40be821107790c662f185450c15090e18687e4826704cc12184d0835f032452b415b801e004437a413380fe04cc228807f0b761ccc46c873b0e0e1cd40ad8cfb134206bc1f383190ef2228a18cc1af11260f9c44885bb0c4a1cd2099c4d102b6268420d813282b704cc0d78c0f02b61dd20b4c50502d1008e51b87991376140c31f80230692044c0e282550c8e064c36784dd064a137a0adc07f0bee17ec22d846108be163c01c85930c3216b40ad82cb00220b7405983630632067456c477580fe303c22d86110c3206bc5fd83e70b761cd439d87330e0e23643ba877991261de4312c6f917f618fc4b588430c4a05ac3ec4cd191f2130265dc015067d303e2688c0f04870f7c1214c0f89a201fc0998611083706bc65d85bb0e66236439d87070e6a09145fd83cf08361dd64178877108a08243ba441b99fe16ec39988d90e761c1c39a8779081a100c18f85bb0e6a1c344a186f917f6303c4dd85030c7e178c20d80230692044c26f81c50ab61f746684cff8b761ccc46c873b0e0e1cd44a18cff1146268c4224cff928628dc3bcc84d10fe20dc1048778997722ac42389d984e22762512c4c1045e1942066c0cd1449329e35e89cd874e0ea447c413399762684099459580ea01dc2b682990c15162e2ca8011139904ce03f8ca708a232ec20b893907ae100c57c83b712c604dc099858b0c15329e0ae85bb035e1cd44a18ca699f7116c2d98bb30e522cec2b78cf9079e235a67cc45b027604dc512840a997701fc30885bb0e6a250c0ae807f035e1864653c89110ae1e544494ca59122140c44942438486089206ec0dd007a080262dc861109a2b3e12f820b151127ce3fb89f2944b16cc2f88a248def2ebc37b88a28f3b108c3ce41af835e29c462d80f700fe148c28f84f90392108c4d788d108121184629833b19462de41f5800f0dea24ac5674ca3852a29640374c5b835e147c27c81c90b761cd44a1892d925a1fdc0ae492d90b211f44964bb78e6a250c3fb8735128627ce464883a8f3b10140788c5b0c711d7e0068bb907d6328c567463999f610120d7c79d13421d7c03f81c90f3a27cc5db844f08c2307c228845f09a2329c60f844f00de18e468081ae8c73159c31c88e90c0d2ede2308c1f0ace108465d49f380fe1e745648567039227cc302860b0b5630945db84f106763294679479d8f3a134267bc00d002233e23cec07f0c2207243ce86190ace33dc22f8461183e32ec2278ca7073201bc67f805b1a0303d4056811f07be051a67fc19f15b132ee230845f178a0fec0288cbb092a329a67bc3990f3a00e403f856719ee168467ec40518da33ee4b183b699ef01fc30881c90f3a32962068c778b761cd44a187bf989605723cec07f0c221d7e0e4807f0b761efc39a8bc50f3a2584629844f08c2307c38c86f50de21cbc138875e825304a422f839c9593015c02c81ae8253159c302860b0b562edc0948ac8889f))) (q (ReplayFast.packedGroup 6 0x3324417432f883a0cba679c7fb034e0674197806e97cf2f9c26d4ced967a0aaa503c07300ea281a5a4c07511ee0a5c5a4877499d71e2c3e287f90c91335e3c387c10fea192201bc03b006e0f2a663c857189e20b264acc9504b53316281884694f329e442e4c29912a22644498c2910852e4e2058b930809315e62b89c88a6714cc4244cb7962e102a4f7c9ef0be532c62d781590c2a1ca463e8bd099571dc44164ca3842a0012650c953001e30b45a446f18926124400c87270e5e1bc42a384fd1941244e02a8912994325b4380c70113c1269e29389a6991712d401c84b083ef0a040fb82ac8d930bcc364465d89f213f4449848f12a61974643cbe518bd320e2d7881b02b218543948c7d0e2125f61408a568b3f08242cf897c98fb1184629c2970c1130fe0fb85808d9700cc01780310d95303e5bc8be5852e2d2259dcb3b1692056c4a9cbe501fe254a5a4c0fd1692302a59dc295185a0a5c0088b3a981701cc2308587140f0cec5034be58ae606ac6518495067613da4bec209050a25f2357c703137108f6242847b0d5e08f443c8be517a108f630a85af098a08f42d1847b18162f944ea88189817275438846af88fa169423d8bfb114620bc54f8567189e1abc34f4c05902e27564ea86a50f511846308887e8ee3278438089f08b3f1dc459043038b3e0c0c2cc4be58b5e2f94600c6150ade181a5f6c00d0022003c3924be58a3a309236fc4890dbd0fe613483f8930703ec4c14bd9892a2f625bfc5b316fd2f8611a80c9018e2fb20b1c4a502c51a1e041868697a716ac5fe45ff891e17fa3b8c0310ee12d960408b64930719744c1499585ea265246ac42111a9033600880cc977b0ed466347d580aa1f525ddcc530ff52ed61058caa85370a6c2d04bab827a320a3ddc4970f752d4e03b8baa85870b0c5a9417f8c66191c461862f0aa205fc25f4b918a9e230a2adc55b0306305257bc09103311a76138817d03fe1a724e2c3a9138908ee25d823a95eb18541d985af121615b44cd8137080a102c1a98af191d20cfa3d4c2110f512b863ac88948b5308442d48c4e959b22644488ceb113525f632c81c28faf2bdc0e145cd91220c4e44d882d0fae224a173c31305ce17344ee482790ee20fc41486c710f114ce42284fb108d13264f08822862f00544be840a85cf14cc57a8b9115ea0c4c56683d90a6613245da882710860c5c33a82e709fa151c61f4317862e164a413c313159a2ed41c2c5af13110b9e18b83131776099c5de8385104e20a441882e707210e1618985af070a09ec5704385870a1ad45784bbd90f621b445385cd0b5e0ecc302827b0a8a0e14381898c977721245ad883b10462f4c423469d8d3a2d725dac31315ea33125c8c84d0aef15dc4304317862616bc18b4b3b801a1bd258ac8b10a9a22e22c9c85d10f6229c4198c010b252bd618985d38ba60892570c5cd0c11162e036807100de162a56cc5af0766181460e8b7a95ab322c42c4acd8a660c4c1ee84ce8eb31d644164779801e301233ac77910b519a633484bc862f17341d98317143233e45bf81f111ad106619984190805056e006815a8a670c4c26283d907a22244265885710ea219c41682f108fa14ca32dc6750cb52b26440855710f12ae65d0884e9493302c452461190c221c42c78836862f16cc50c83170c11101e203860a862f0c5c5bd4313862620d4003861110be22a44578c4f11f625b2308c611095a123c56a8313116a001c66149cb8b4232c4202466d842209843fb827d0cd925f61c0833e86270c4c003861112fa10142698a490bd6272c3224a7f91c62f2253ccc4f106529ce62788309493101425688d49457015c19f49cb822e08aa4bec421062523a624885ac91cf108431c47df853a17aa19ac075002a0cd4080840a8f5309f447947a586922b323cec47d10891de65248bba870b082c4a186ab18922ae44be42cd870a0e0416680708eeb01d403985748ea721744288853094e216a203c41702650c4e1898007080d19762b88a7e87ab10741ea8402880f0f5c2694317870a29ca189c313000e101c32e857500e60c5c308465d800e101c3088075062f12b431c85b90e6a250c44c840d062d101e44c8611095a123c189865d0b761cd44a18407096919763408638880f13e437184e10bb603c420684068627001c32e88b1062622ac398c4850a8e253441b43138c2212b400384d30d020c4c31c46cf9952260c037465d80fe001c30884ad0c56182c099840d0d02255418b431b890a1e92189c681080a0c6c189865c8d032acc5e2465d81e21b8c3a98a7918d9189619c87428c23001c266442584222ed218cc7870fea227c0a98858819b00340078b150de9023e4a1870d0bba292426d85470fee2172003c08f019a001c0478425019b023c18c807f019a12b4263886f08b621f4178885f106a009c4548593890a14ca2c7c2f10a67313c47d89b88633023c18c8593000f01fc228845b08c2117c26384ad004e163c0038be50a6614fc5e283b701620f92003c07f098e16ac24989f7000d163e03f858f0bf61cc45f24593811e109418c4007801a001a2c3c297048201b2212c07f084a184455f442580fe163421284c717ca124c3d487310b0e22ec14a8297000d16362998bbd0a7d161e03f84250922124c3d48505917601c2212c48f0ace0ef628e84f1034a) (q (ReplayFast.packedGroup 6 0x1cd45fd898519ea23f6011875990f221ac664883089931e5c402887f10e222ac45185b905e2295439983f3121a264c2ac876511f90b1601c845b08a213242068421058a225c32ec5b90b271cd439d89430e0e2aaa162c4c907fa2f1422f82c5185a07ba162c45b08be0bf416284c907f62a3422884610e5a0b7400644c98072116c228865d09921d645cc80e5112e164c44c86750ea613f433647718ea616f439a873b0d561c1c6328c1704fa306a3acc03908b611442648759112d132601c845b08a20b141f284c905be2afc2fb87711257240c39647718072116c22882c507ca13245cc80f51791132626483b68cbb0b14228846108be00e444b865d150a0b7c5b9872d034f003c0d38c2d04a9197601c865d08b611443acc0b30b7a1cec3838c65182e08241388a888cbb0b14228845b00722afc2fb89030cba2a1416f8b730e5919761db83e5099302c45e442c588a200e432e82c508a2116c01c84c9059e2e643ac87710bee17a23accbfb0eb11dc64fc87df0f45126605988970b721d4c39d8707159e305a162c03908a2197401c8bfb08b6114416285f709320b3c2f4875998561d6224cc0b3076e028c2f4892a858b00e43b885ad0f9613241628b850931132601c845108b602cc1db80a3099224ae44b85b90e761c1c6328c17041215da3e5c46108be04a40078498899302cc2f584f909911dc6230845f08b62eac14a8c2d148a2f440068bed0e4e129c00c4759912e16e439a873b0df21c1c5fb849f113e21a41c8889c8e5316e439a894318962262363c8a3109a2c7441b41eb97f207ac2e088a9114220d4363884a83d71cd439d86f90e4607aa392c7a910fd1bde30989dc8de31cd44a18baf11311b664b089430ded1a4e3fb8859104a24ac41d465d881a1084615838f112d185e2dc87351286184444c8603929e180c51b88468c23177c451884d190a23fa16ec29505b9180e51b89d88bab0e742cd45879152228428188b48b03228c4a78cb88aef09c434d44cf96f20fac13887ca89932244449847f112e210c58e882c884f005407f8587019e1fec1d8c3b1014107ae4498581099232fc36c882c8253117c2308010807300e4307861711320f442d781eb131200e430a861703d6109c4218129112a19744168c6f1125109e2d78129120600e430a860f044e16b424885870de2033c4c341eb87ba07aa11fc45f0ae20ce4164840b092a109a0f5c3e103d508f611e895303da0fac24a845f0ae20b2211ec075181507b64a985870e320fac07f894883d704a42d785ad03d6254c50087890b0e07b422f89db00e107b62d78bd103da2fb20f5c0390c2a183c30b8c2b08f607ac11e8547195508f640c887910d6174c41841eb903621ec436889f106611f42e9412983d600e430a860f044e185c63581290aed07ae1e880390c1e185c44c83dd03d600e430b86150b5e262444a8675090a2b8411e41eb8072185c30a889515aa11f43ac823c825322543ac8856807316bc01c81eb1402254c06d8c7d025216b43c4898908f608fc3038b3f0a8a2de40068b2f019a1dc400c423f92a631f4267860508a208fa267c5450ae2341a11fc45f18bd07ae2d781eb025200e41ee83e113ba31ac2bb8b95047e175426784ad0d020edc50b80a309f225a20f5c9dd02520f4401c85af140207ac3048607167e11842b98b79001a2cbc0088c51177107ae1ee8c1d007216bc17e8989007216bc0f58605053615cc6488299171a04cc2d6813707622f620f5c5af14021184301829903d626b427b820795f2081c27944f78e920a4c03741298b5e00e44cd845108c21ca4094815918bd07b659785ad08f60f842e98710825300e44cd845107ba04a42d785670c0e0f4439489a103da07ac0f4869309f20f8444884f708fa184227bc89108fa30ec3fb823d90a6209442885d3101d081e57c84ab09ed00e62d7803900ee117c39483b30c0a0e04201840b178a08f4682825113ba081a11ec03908be16bc3948ad8807316bc01c823d0aea18145d9843908c20044006800f17a21c9c1f08011001a003c00c87110186289c1ee8724847b0f441f083dd0af600e42d7823d18fa32c46418011001a003c5f68727090a2cbc2e9c9fd0b4e0a9211ec03903da0f744d085af145613142ea823f15ea182421c8461177208f42e94af58532180c57a4a2b80720f742d78bfb0ba611841d9813708162e4c4f4c2cb0b59174e3888bed17a22ee4597821113f907b62d7890b0c0e118414c403987c20f640f683dd0b5e27dc2b78bb3180207a418185ad098a00e42e989e913422fec3088a2b081a312c61dc74b0d42331a515c3b7193202dc1658a2a807312ac01c41ed8b5e07b4302860717660f8414a89dd07ba31020f6c3e103e207b44ee85af0c12116c1ee843904aa30ea620c439187730ec5708c409293117c4a44d1593fa0bc42d18a5093fb0bc40be80c313fa26e219ac33b17150466205840302320cd2689c5df0a16253a688c8451a1f21dc51c88169a1b22044278a391041209e413887a8fc7069429184f0836b03fc3fd81b50fc5342e10488449a130a144f74d07852e0a54616801102b600345bc8b2f003211f428587709a0b102c07f8cfb0b591a76459884f0d3a20e2681c8b9109a20dc58a820919ff05f44f74cfd8922124c0374cfb8922124c0384cf9832607ca67ac87710d2) (ReplayFast.packedGroup 6 0x336c02d83b706820cac05185bd0e6a1cec39e89430d9a256c3b38243036a297c3a385df10f6206c28486e901b3043c06c41b584e609d40d386e906b9061649c80fd082e100c30c80d107360e5c19f8cdd052a27b2068c6191272105c23c83db133d009601280378072225a012c037135a009201bc025084210343948039004a108406885b3083e2f1420681f3030a001c23882c50b1a240c0da803709220b7c259434384f62fd20c2c5b3007218ac51e8b490c122dec0c2838107960f4c65b40d1868607cc06882e7004a1084212847112aa107c5e28423081a2ebc4898493092222ec2c54471804a108444c4425881a19721a1c0250842034418bc40d0e51034601280d1076a08ac01280d10072108420f8bc5081a07cc2128007093209ec1a185bd0b1a0b7c39a87330292250c46c84af08e206d607f81b5062e102c1bb859b03962702257c87f109a1cbc51c89b101fe207c05c8a4e893300e400381f304820d0c2de858d05be1cd44a181490e5e11c64d18718884b00940f5c42103d5034601c8025084210340f980d1000e0f1c2de8bfb0e6a1cec4a18707084a11c45fd875888e328dc448442590fe21c417889b9106d0f1e2c684b6868716f41a183c7058b16f439a894305890f1e5fd873311b21cd43cb880510fe21c4455884d114615643b482f10412329c48643438e761c1c39a8943049e0b342ef8a37129d0b3643c886b0bca2272162c5df0bb6268c662894e849f21fc438898d1155034601c8025178a108420681f30c5603440f582c5049e22ec2d582cc849f12d427c824e859b28f42d68b7b19f60b16615824f8b721cd439d89430e0e176c63241eb8b7a1cd44a18c2881a307cc3058609048216ac12a819d03420b342ba402583e6100c2028761078e03440f98405080607ac33b8075193a00e406881eb03e6100c57c867706ca00944fd8007080a03941278c1d195d093e2d58b950b7a1cd439d873312861aac38388d911320b1441e883b107e211c12787f709ae2632162cb9512c2324c4a183430fc20b121a1c4710fed0b16429885110b61da417884850d66273426041eb807200944fd80b3000e034426483b70146316c5ca85bd0e6a250c4b08baf13e6176429840d18072009400381f3080a100c07b80d115f2315429f8149892612c2068c1f3080a03dc01c8025000e276401c802513f602cc0f98403058a101407e8cdd01ee1fec122831f01a209ec0ad832b119e016c0a481b70b7a1cec38386cd0e6a1c344a186f917f633d45fa861704861e944b583431376140c48784df02262e5a0adc00f099d03464fd81f30806101407e8cdd01ee1fec1f385bd0e6a1cec36680d1065622fc46740d197f62fb4007815b16f20c340118726804b07cc2018761080a0f1c16281f3080600e4012862b01a207ac660829f053107ae0f980d1004a00e420280e501661dc2068c025007218ac16281f3080610143fd80fd19ba1cb40078381147a182c2d58bfe804b00e40f98405080607ac173842509922ef41f280d1179204544ce8024884b2be424c41eb83e6277401c8405080603dc21282550bf216b42f5847b095613e432280b30b721cec38381eb17f2151c3ac4425921217aa1e3c5b307960f4c58b42c580ee07cc201867700e618e4679878483e7114422f83c7083e0e745e2840d058a27ec01c845b08c2001c2128b2310de21f445488b50ade080c16e82f1090a0c0c2cd885f04c217ec27c81cd0bc207cc405874a884b0b1401c800708a2117c1e3841f073a2f14211840d13f62f1c2b7820305ba166c29f86f10b710f1e1e382c513f61144230845f08b610e401c8007084a2c8c45a885f04c217f42578b9905ca03941ce85970c0313e433645fd90fa21bc30080b3059e337a212c2c50072001c1e389fb08b6114421284c9177a2e64172845108c2117c62f845108be0e742cb84f9045622645db85c08b2f15bc2cb859b0bee080c02d80f519fa16b2264c0b3076e0f9405584b30922124c3738acf0e3110961e382c513f600e422d8451087217f416784c911221f2c3c587c50ff221e4435885b0b720bc439d87330d9a23644c983f306121d941b584248f97140c36dc5b912022e1a2fec89901662fec5ca85bd0e6a2edc4a189610d7a312c64987f1069a17642988111012a0f9406980a90cca18d428b8509113914c62c0821f19890f1e16289fb08a2118422f845b087200e41f385fd16460a541e384610072117c2fe8b23058a001c228845b0a62240c2578a8505be2dcc03744af876e0f9405880ab0a7e2f0425743c7916a22a443e886f1142161c300886f10fa0bc424288010f2602cc01182cf0db61c0c6218765078d1806450858705e222a424288b510021e4c42580e31192337c3a5874505a21b744f583f3078f0f1c67184c08bfb0b1401c80070f961804298c5fd0bee16ac162845108be26042cb8531130e14fa300c2c50f9618044fd845b08720f9c47e47cb88a225245428b730f960b7c49547cb858a27ec22d843907ce16b43e5829511fb16e439d86cd04861ccc4c987070e6a2fec67a88fd12d125261628039000e114422d8949076e0f9405889d98a7e12da4c3c45f01ee102464a8129067d25a65fd879710fe21c445588a305e229544c5876519c625924a4c45108b600e405982c513f6117c21c83e7099216f43f8873b0e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x524036417b83e604cc17380250132123c0218417080605ec27084b082f7010c0f98417080604cc49c83db01320f3437b802511a20ccc2d083e7030a16e439a873b0e7a250c4b086cd12b6090c0d1800d001e2ee41f5801904d211bc0bd8a1e834716e4399899311b21cec38387351286123c36784f90fee1dcc428885d10a601a4407418590c221fc40f85b90e6623643d44133807207cc02180250132123c20b85a111a224e44d78953177603f465081a50a522fb427883cd0b7615145e8873b0e661c1c4c98231142902660128043082e07cc2d08939013201cc1ea80fb016701b40d1849717f902660f980250086105c2d08c91079a234404c83db052609ac2dc895319421cec3998bed17a21c4400c8035003606d204cc1f30086105c04c826b00490266021802503e6105c2d088d112a602645dd8ca103da2cec00c8b6d165d010e0f980250072010c2b38007030a04cc11f80b2826701d414d8423178a107c5388ab7073a166c0e588e1023322ec03640b3830a010c05980250ace07cc1358423178a29c40998ab7067204642824185804a010c2b38039000e08fc0f9818500ea0a2c30685ab0536108c5e2841f14e20e7417584f0853716842018405066603c45388c6c851700940218039000e02cc11f818503e6106c09b8317080906160c28025008602cc2dc8735128604cc468840d189504ce02185b90e6a250c0598039000e00940f9841b0ace09ac2068423178a29c455b8cf7004a159c0f981330c1a16ac659426b8b42324431c4133853607a464881330846107c53885d4830b00e40128043083616e439a8961016621840038185114608fe24789f4830b106c2e740b3807200940f98567135e04d43f185ab0c1a07244c2409983e600944d78953026a0e04607404383e600941b5823f013209ac05980750086103416640b3804a07cc17385b3140202cc01c818511ad09ae01281f305ce16cc50080b3113106163158b7e816710844e5835c813300940f9823f05ce0dac18c80b318be04842f685b90e761b3412180990eee0614436409987ce0b542478a09112a215c10885b90e6a250c134873b0d9a090c35587830f7a21d462e809906d20e3422586ef0de61bb4319863707f209ac084828b04910b562dc873b0d9a090c44a85b90e761b3439a894310ae09a43c1887511220bc4285873705aa177413586e88593123c25940b3807200940f982c9047e0b9c44c84211532168464880b2847f0b241b581f3004a26bc02c8aad19de0a5c09a8ca10022006411f85b311ad08fe01281f3135e01645568297026a2fb467780111942006c2dc873b0e661b3438388d91326090c5e88069133a1c4209ac5710672244411f40438b42101402181351251109657584048747287c23784f9081a13bc2d08405066631b218cc1f3004a234419c8119083e0bfc1d18a7a85930b2421281f3004a00e431584510ae211c418c85b30c120a6c09d804312750c6643381f30592009422885b90e761c1c39a894308e21514173849910ae1fdc62584f9081a168420280fb00da052418c85e516dd1266164842500720572238c36b004a11442b88c5e88a30b2421280390c560dac0f9860b053216f409b8735080a250c20687be884b07cc1738025084210141ae80f107e7234c2f542c9804a0dac1648571190d0b2601c802503e626bc1c0862b147a182c2d582c913090e06210852d0bd50dae01c80250ae607cc039895305ce0d7431586050c1616ac61284f906d616e439a89430fee215a1b5c039004a01cc0f9895305ce05741aec42111ce168454c8c90865f13cc175c1cb0b3507ce01c845103e6225a166c5b917521cd20f9c45103e6093e2dc873311b2331a0f9c45108c2117c06c8024830b054c42840d992a6317a04cc5b90e66264c39d87070d9a0bc452a8765134a0c241f980990192168c1b58cd081a317ec2108aad0a5617aa012c025079a07cc012841708060c7c49c80e50dee00e4068886f115222d443e80d9115e061442f8261042209f412486ad0d421ea458140d9890a151c27e8be7072103460f98025082e100c18f86f701b20b9c17583db065e1864068839b072e19dc19f88e3080e0b2c02d854512262fec2de87350e761c34383824f06ba243c166435d90d2262c43b432f986e1d4c197878b0ff2054c453432f986e1d4c24285b90e6a1ccc04788d909fa0cae43d87a910350bae0f98025082e100c49c82eb01a20e5c33b83db15d50bae0f980250dee036420b8403063e0f9c1ed82eb0ea630dc3fc88a7108e16ec4038b250e6a1cf42c9851112c2256c3d042eb8ea630dc24285b90e6a1cec39e859312c2023c366895b08e6141c28482430f4103660f98025082e100c18f86f7030a30dc06c886d10d612142a384fd0a8616e206cc1f3004a06141ed80d90f161fe443c88a7103216e439d8733036b1c1c46c899300d30bc40618a5105d601a42d185a70752153c26088f3050623e206cc1f3004a1bdc0c283db186e105c201831f07ce06d40db85bd0e6a1cec399873d12861c3436687071326256c3b382430656297c3a385df10f6206c28386e902220362195c27506561764374831b06920d1c491887a8657121454d85db141a141c43d881b0c8e0bc452884c1030227120dac1f3004a1bdc0c283db186e24e407b80fd01fe105c20183e7065e) (q (ReplayFast.packedGroup 6 0x15cc0378ca909f20b1c2dc87350df22e1c4228859164a228a163c84b10be228445a8c31170d0b1622f828b99421cb2080c039004a022421082cf05c622442f584f9020108f65f886f9170d040636d889681671c944304089811226b405940d192ce228a044c08901660404021802501a205ec17382c9079e08f401c8043011202cc01280d107be1084080817b011a10342a28571058a003409087290f26200442588b510fa207463482f305ea1d2c06188f9051508f601c8043011202cc01280d107be1084080817b081a225c04cc23d04f602620c2c04302f600e400680cf0c4a02842d580e50c1a09ec11e88af1096217c4508185116908f65ca85b90e6a1ccc4a188d9047a32d43be883b10a628e4407423d90fe23cc40f417b826a2f9400640d18086022401281f3079e08f417382c90166107c021808903e600941e7823d02520e8401c8421081a03442a282c505d205ea162c2c50b72228445a8c6908fa2dd2162c7350e76250c38384bd08fa0a4e44f88590efa228a068c0390166022411e80430252107c1d08bc5004a2da4068428b8d4226aa11ec039008602240598101178a04d46508be5034a1c4411e8b2317a216fc104873311b215e4479412980ea0ce45c541018086108420f8bc5007201dc039857307421a040f98101147a16ac2d98743019e0ffc1d84101808601dc039895303e6009401c8335079e0342059c089008623442d08403080a0ccc09488e30526016c0808a0b016618e2080c07312a60402094c08904d50346180817a8113010c012845f08c2034420f83a10d020f7c0448129001e003401d828a811300941ef80430d02117c22d857300a2022414540cd88c2117c5228b7917720fac0668b2483e70f7c01240d183e6116c021802501a20f7c47183b719320ccc5c181b500b62acc145c28b004903460f980d100720edc05187af172a316c2bb8b0e851700e40bd4243972a210c42b87db113107ce230845f01b2010a068c45b0086009401c842106de0f7c0688c9915be07ca06dc89710ae2b3c42140d181a2036a021c02507ae010a04cc62b0c15023e455831b1161010e0f58039112e009402182e3011e0b3c01c83df079e16e43998bef11b230bc11f8a7916be29ca021c039112e010c0128243011e108420683cf0b7a1cd44a18c49013109ae012824387be10920f5c0390391023e01c81c90086009401c808f05c607ac2068421048622a445788b5141a1d2c4f5896d1069090e021808f004a0b8c0f58421178a00e414e828b048609ac27c8cd2853b00941e783df0026109a145c077004a0b8c67d8cd9118d090e0128043011e0b8c0f58243081a2812135ca3d16f62f3a121c42111561cc4458408f8072023c44b41eb880a1fec07b8b5483470a5c638408f811e108420682c5113106765e2819d0f09023e021840501ee100c3fd802500722d5462a8cdb0cee32b40d08077011e2f4c51e408f880600943fd840501ee2d5462a867717f60f3c1b28cdb03420b3c12a85eb0b7609ec27c87350e761ccc37c870711b2127c5fb889d113e1e1c3fa87c11a16195c2a386c8808700e444b8043135a023a04cc26b1155023e0f58043804a010c17183b70132068c121808f193109ae43f883710c21214192408f863e225444c85c10cea121427e808e8487010c04c81a3004a0b8c149846108be317c14a8cd51126226444a8295034e09540378193151a0ba45f441a3804a0b8c53f40998086009417183b707be2b94204831f0346026462d824304d613f42e08485011f023c39a40998086009417183b707be2b94204828b08c2117c0128129001a026419f428b804a0b8c1db83df15ca241a0d1c043004a0b8c1db83df15ca102422f8abf0bee068c578426b908e2b3c42d424390922b3c42e41a38a7217aa021c039112e010c2108c2b081a0e3a021c0430346090c134cbbd0455090e01c80250086116c1db8c9907be07ce5c1817b036b0b1c1c141a3808600940d183df03e60b3c0da845b007216f45f787350e661be446c823f137a2e1a11fca9f1a1d07ce00a845f076e326419f83550bd630ac62d85bd03db1cd44a186928347010c0d182cf17321e8c14e85eb036b2fec60c41a388be009404c83a1008600e41db83df19320cfc163817b899a03c6020831c8133015c1708b548087118422f8c5f00860a541f387f10b721cd45fd88991122008c44940438bd600e429e829d03920a54230845f004a010c04c833f16e6069c037409985c20d5446a84088087005416d8c0311aa2412012c17b004a03c42b38099008607cc01c84171272106430c88d10b420a6c3028407164616ac648851d0d9d03c60bd841703e602641738043004a00e40da80f1034506d60bd802503e6026420c841711a200e402186f7116a24e407285a110be2c8c2b981a3091e180436741a38072010c0bd81f30dee22d449c80e5115e026442f88a10a1619b2078c5a1080a03c407d86e302921caa0c2c50b17bd05ee01c8043112d026602180250072254c09a8be51645010e0f980250072010c20b80990ace1864003829b0c0a16ac09989f504d504ce3f189ae813300940f98043082e168449c8099026605ec1738185082e05ec0f98c9d127105ee01281f308060ccc4d78aad0a5217fa099c099004a07cc02184170b4224e409982e702f606161ea80fb0a52) (ReplayFast.packedGroup 6 0xce4197403b8086159c01c8135007604ca020c01511a200dc01180430ace0a6c62f403b8b56261430640378086005401b8423178a29c40cf8c80806f008c00a895300e610144b1822b004a00dc1e780250076010c0118405002a16842b3895305c60b3c039839907be16f405987350e6603d437c88d900de08fc60f84f9170d00ee00a895300e618e4011c46108be317c00a8043007600540118039004a010c00383990ace0f7c02080ad016a08a2020c461004600941ef8147002a010c1cc85670bee280404482db00de0104059ca7100b6080c18a40899402254c22d83b709ee06d464c4023802a010c46d802300772f141fd87d4804700941ef8043002a159c01283990072001c04480ad13f6008c01d82db05c611840a3804100de307c27c889108fa033409440ad94e2016c1018598811300e444b8461004a010c00a803b05b60f7c0a389fb004602cc1718039015a01040378497011102b60128043002a0e6405640b3873216441018c1f00b63404037403b88c2117c01c8043002a159c4fd802300762f14080868107f62da43ea8a450ebe2de2056ca7100b6067c0e840898b721cd44a189610486028c08f8401197a13e4496404181ea092a01dc0230072036a011c46108be036400ac0390392008c00a840d00820094171803a804707cc01c8025004600541e7840501ca010417182cf008627ec0bd4041804a005417182cf0072010c4fd8089081a0f7c0d380ad04f601040ad884a815b00e401281a3178a103416d82e3008627ec12080ad0166061403840ad80de066c05640898046009400a82e3059e00e402189fb079e0f7c4c8827b112e01062de87350e661be446c8d1118f21e6444940158072010c003808908462764044840d002a00ee01c80fb0085005601180150072010c00383c6802b00e40128043004603c414e81f3002a27ec0d18bc5081a001c059839500820c7417c803b030b0684056c0ad1096228445a858701c6318441a40ad8b7a1cd44a180ad0c060d0c12a40f1804a010c01c80070046005420280fd0ff6100c0f989fb01660e541be80f082b722d4639887c816700440ad40158072010c4fd8023004a001c03b8089081a108c0c2819d002a2e4c07283df034e276405981a8834f0f3c012419d830a022420f807300ee008c01c8043000e2e2c19f82cb096600e40218089030a103407dc9fb01f502ce2de87350e66250c46c8ce7175e02ca0c2c19d011102b62de873512861842044c26b0047008c45d8089008627ec011845f08c2003416e80ad081a0094171803901f504a6425885f030a2282044c04308be1184011800d004a02b41708b9901ea016c10180e5011200e44fd82e30ade2fec18a84f9019a212c42f88b504fa2f7a066c5bd03da1b1a056c0250046033402184c7015a108c4ec40ad8086009426383b7015a276207dc6d90252113a066c45f0046118400680890072010c4fd80cc811303fc483402388c2117c62f802500460b6c044846108be01bc0d382688047118422f8c5f0112238c0218025004633f429f895c804700e402189fb07ce008c066c891112e16f439a8943112622643ca885680470a545fd88970b7a1cd4448889311321fc4011408988c2117c62f802501120b6c1718039008627ec22d806f01f610345e283fd03d60f7c36c869f0e6a16f442f80cd10f907ae14a81ee81f702245cc80e5004a0b6c037804305c60b3c01c89fb08b607cc07d817b82f606a642f88b50b0e19b20bdcb95113216f439a87330df2250c35588d9175e08fc36d87990bb21f3a07dc46108be069a044c46108be317c02180250112131c67e89568113010c044803913f603ec0bd884b10be22842c38185969620d20bdc40d025316ec36c873481f70b7404440cd8f52207204ccd0b0b010226012803916aa0edc08b8c9501b5010e02183d70049010e0f58025079e08f401c808902520b3c01282e30352010c066817b058e02642a28571001a03ec202840d0b761cd439d86f912861c1c1494099847a06a4012808905c604a4066804303e60264540840d178a0ed40c2409980720224167802505c604a402180cd02f60b1c07d8405081a026211ec03901120b3c01282e3035204a402180cd02f60b1c1708573147a16ac11e84f90db6224211ec98319662e7a0bdc95302f506a611e812981120b3c01282e30086117c0668461001a254c094803908b607cc16385b90e66236444a82d5047e142c44c41298086117c0668461001a254c22d8089004a00e41ef889705c6108416789bd05a9033602180cd035204d409441a98072009404482e3019a0b6c1678043059a06a45f2806d05160b1e45788a1116a142c163428b85c20b1417182cf0b721cd439d86f912861c1c145854518121fcc44842c58dfe2e7a149c29308fa333c251816b171e32143be88328517125c55b84f9170e211442c83a3114506a601283cf03e60b3401c802501120b8c16d82cf00860a2c1628497001e06a42b984f109f20b5416342c58dea1cac39782c500310b36066823d88421014044802505c20b8c167804300720b3407b83df0bd613e41e782d51096217c450827d04790b562dc87350e661be446c8b87047f08fc42242cd8702016a162c50b0db50406230845f092e003c2b98050819b00e40218089059e009417182db02020b14230845f019a))) (q (ReplayFast.packedGroup 6 0x6ba0bfca9b02fd0a6e2d286de846311f411840af847a0a6a036c0af00d903ce079806c81f303e403640ab815601b207fc0ff00d9027604e806c811b02340364325879a226208ac115145d0ba61c282e906070f6444d42e98a4a0e1427c851d06060a14681869d064a1e3c3e487fd05d22122192c69d048623243a2893512b10c7614288b8863716bc06d8c5304690c664648842862f0f0c4d280c310210c5642b881513aa21d217ac30305d6001c64b848f05ea16b2181c8df0dc503d607a806c86030d9c26142f585ea0f6400385b485eb0f64294841d000e1b8c29385250a3a113461c8405022a188c1cf42eb8dc603dc29482f509ce102c37180f7192a24dc175800c85eb123c4d38b4c85d7123c0038b410a4e2e8c55642e9823205f441942e185e20e9424286b30d5d046608c8b5c85bb08240b5825285b704f412b4253838609c453b40b7957a226a02ac285109d004e11e8007084201544ee861d016e0dbc1f08c99063e17ac27c80130c8a14ec05a895f0872226c6448ce10eaa1c3457788928027108402a80b706de32642f5835507c208f40098ae504a60b82009c01313b9094e5358cba816f27741ee85c5084217ac25585ac80ab277430e889300aa08f44ee861d112901564ee861d0022108411e800707a20f842e282dd06de1094572846b14d611b45d382db016e0b8402a8253120606c216dc42105b50b863ef80b685bb27741ee82dd0c3a10841678b9901ee2f2457c84030872277c44842dd93ba1874003889a85b7001c07f87fb14d623d423642d58bd22a5c47742d38a9a3422121c823109e2b0c1428242859b115450c42cb88c615b450c42c78ae215cc00642bb8f6221e2050c0a100d9055624486bd02aa1302151c42b137d0a86541882c853b23ec60a4205840a166a044c61301110a2e22b828a8537183c1d986070eea0a4e1c38134851f123c28e8a9485171164006426b8ad215ac00642318a9e2b6c2bf41af8c620b4c319419584b6095409b82a083170a5c14a800c82eb123c1de412f8ac60a3c2f94071890e0652037c13d148501b6036807100de0032093c8c3154e18ca08ec21110a5040e5a2891d168d036e2328463001902ce5e28cf08113179c5798644806b10f44cb402b8afa0aba00dc82b0ec6221200cc877180a2162008c0110027174411240118bd2004c21080108027179c2f48013023a2a1c38e809d045500462f385e902060734477400f88aa0222006c23516462cbc00c8bd70b821ccc46c89350e761c1c0078011001a00d400d802b02fa0a140ba82391642169410a899700ce17cc26083bf025e158c5e888c30c620bb41e78bec80cf25e42b083710985006611a8b230b7e1cd44b08011001e003400c86f5046a2c8c597806707d608242df816b043a1cec399863d11b205f45ae82a30315019e11a81c88033036c5bc8067046a0a2c5978235164616f439f86410e66264c39a8943000e1fbc008800f001a00d400d802b17961774207872d08220f3430c8bd10032246c01f851315261544360864680cf08d459185bd0e66236439d8707000e1fbc5978011001e003401a801b005605f405980670032049c1d2803f0a8a1544135827b11ba08e42d28213042a06bc512412797a20f3462f403f8e6623640be873b0e0e12fc2d28237046604b424384c302ee264c31e82310186031c52b862f007e049a135c235164616f43998993000e1fbc303860b0b6610e409a8bd1074a26941eb8bec80cf123c003851d0ace019a059cb2f02fa08d459180db16f216f439d8707016612142ad8c1509820dcc1358235051709c40e483ea84d708d459185bd0e66264c39a8943000e1fbc008800f001a00d400d802b17961774207872d082214241e6863317a2230c1d2843f1655036e59782351646170439d870704d62484059896d1342036a135c61318bd09a60b283ab0d7906160c285e681d70e9421e80eb07820aec193424b92e2284a121c17d0be627bc3ab85a50e09090611b8239042a084c4be423f8ba6168c152423d8c36268211ac3d918bd080e104865a83e705f410480c31a2a1a944d541f188561ce20adc2850412056a0f6c30303da073a0f7c7ed000e20220f6c39d00b208120f5c6a103a320543d48856836b09ec12a81a9850a11720d3c94518ce08e20d1c7ad11710686442888d0a06221a0cfc8df00b5067664a82a08337063c4214197977e26c4424418f850a26c20c2c5e90a5a10ba0bdc2ed05de23120adc2710fad04d6234800708d904a645788e5115101fe003807e814b083c052822082471be431f816513a2250c23f8a3713761e9410d82790d7a192c1d586e882331a840e141018a9219fa07dc125024608d2078c439000e03c445989d3115d03c60788439000e03ec20b84750bd103c6003862901e2277445840f18872001c07880fb917222d464688aa81e3001c31489dc81b700443bc40d98d16065a066c5070a12192a059c011001a003c39340ad8d0e1612044ca6903e22862021c5ab1915010607e8b92806f154401b403b82fa063a01ccc15115500de0c187f2804b098459a402384fa215a00ac1f519f1001e01283d700822f1402180150ace108c5388ab716d2008c08c8006804701040218015081a008c01c89fb007631dc44b4007802a00e40128043000e00dc0208567178a108c5388c5f072a) (q (ReplayFast.packedGroup 6 0x200431e8b7681a3183c21a4061917230d40684045808a1044207864e808b177c2ed82750a2a193a00dc0f706090006030801b12c2099c105821f029a20e4131876d0fa6008400080451286287c2ef834d02222d8c0a680211286287c13385df069a071c02281090dd100064b082671476064c355894304ce0124030857b14be2bf42ef8a1f069a011420880210c9e1a2c0a980e907da19ec31a866512c2082c10c82450d7a0ae45948c23149a1f4c563821f0b760af415b80010e760f5c3668ae910e5064e4a182670bbe287c1a68afd008a25840a68021187905361338a3480c32584105894303322a4413385df15ba011450f834d1232071c02787150c961ba40a687c90212018428c415384ce082c1248bb503ba06ea0a6c961029a082c548804502a5053613e89430332175c0248007143e22bc28588a104320914619848f09f21aac32a819309e213d42b882c314610426022894304ce287c2ef8411019a0d3402286ab04ce082c084814d0d7906660cc894304ce177c50f834d0af60114355896104161af45488add053a2d845b184d904fa091a084c48d0a1204220ccc083079a250c13385df143e0d3402286ab12c2082c4608a9115ba071c374864b074a1edc0a641578f9a1e4c4624151891e31d2073c2c10711020e00388830092225c041889104ce250c3c187bd0bbe104450f834d008a1aac4b0820b1232087c0e3864f0c961a2c331814d0d7a11ec02f815114620b3c17188670b761cec36681090002066401e815701cd0426355848b09b204220a6c3ed075605345da4157857a0c2a084c0e70499020e4b0876d105901864b08267041623045b0826880bf071c5ea82b880bb0f64441404987b20f441ee83e110ea205443381f31059006e105894313462324355827f009225843b18c1b02120d340de804500360f9c3b586e88037250c4d186ab04fe012460d849b12c2082c00d83ed149501264a188c9165215ec10586ab04fe06f44d1834d008a306c08489611522193c38985190caa136402786eb1286268c355827f18360424464834d04161af41f68412808b0114400804787b21fc2022c9610092011402f8061008e01740418cd70eda1f62041c36b03de055c1b583d70fca07bc03e806100be017402480450106011c187847b091e0f3467587e905e2155c334436b8fe20dac1d28b1e86d7082c35e847b061f28c416782e30b761cec366830e8573127458342b7856e0ae212dc0ff04b50d9e18188b686872b9c09a840282ab123c0aa42f5882e03f4229840482ab0bd464540c18f1205542d640bd818202f44624329928221d211fc8751106210c11f8814827f0a2409f8bda847f0e941048b6a810b08fc1ec8084861b22c42a388aa860b0c1464a840508120dfc006430581fa23d214ec27715f60eea121c6b3138509061aa86530aba2c2a11fc3d911290006054800115ed07c617887c281bb124c1a14067847e212c033884d03e2037442741f180ce21340bac94b1085049e14e8c4e81bb0c145618ba103e2210a033c823047e212c0be880d0fba1dbc3d585bb0e6a1cec399873f0e0e24d446c8641189e20ec06e8841000e213c02a83050486019c0f08ba100f61f9c11c8545132e02fc21c812702ea211206ec73313262364425817d0fba1dbc186883f01860e941e280dd04810c361e68842847f0f74411880d107a08fc1e8883e860b17b402a87ea85df08f412142bf91f623c2121c5ed0485068e58c8390834315445c841558456125c03640dd874a10fc06083c2812f09d42088bca801f003c1b783d71949003e2eb838d0b0e16e4652800f07b60daa007c00f0bae068c3998935012e0a242f98a490a2e2a8403d80dc812f175c00781a30e6624d40f08bfb0e761c1c1b38a9b0e6a250c04b83b907020dd402282750bbe10442248996812f003c2eb81a303420c141c6858717f61a541c083710b720bc436587350e761ccc54589950d9a1c1c49a8993061a05541c78c111392294c5098a611186025c368863106520b4415f400f8342175c1c6858717f6003c1b881218b720bc439d87330e0e264c5128a12801f1e0465286190bae0e342c38bfb070216cc22a85c10e761c1c5e18605001e0b2c13d8545001a01ec25e84bf02420bbc0c18374834306841e68ca4871f13040f184bc865f0a2467641e18ac60a420d0c5d7071a161c5fd86950f0215ec1b885b905e20e941d383a90e6a1cec39981a112861b343838935000e0c3454d898b0982068c524836714a6145c554832704ea0cbc2ef40dd8bae0e342c38bfb0b821cec383836715361cfc320873d12b61ccc49a87350d2a0e043c0857b0ff22274319832703c21a3c144813f0bea0374156431b8c2a0564165831a871b0f6465243878822299a1c2c3a515150e0e07f80a087031454283889c86eb0dd444e851719d50dd6284850319ad0dc643c850310ed0dbe435850310d10dae40c8503102d0a2e145860a86d325e42b08a3e865f1ccc49a873b0e0e24cc39f8641065e1cd20f8c61f03e10d9e2b0892686cb082413c8a6317950d7614281c286ab110c14485f483c3158c0f08930843711f437c89430d7a245410d85dc8673153419c4343892201b219fc3d910ad0ce6104828519fd0cd61ba81d90ca50cbe5ee8327954e24cc324416d8a1e09b40b68482835f1204250849f02ca) (ReplayFast.packedGroup 6 0x2da41124127808610e40d181271126266c4db81f504b60cfa0fac1271126068c21c899b136e0c0c122827f03ea08442a28c4d0eaa250c355802483eb20b40d1826105421d0462781f50d3e166427c8bcc824f010c21c81a3059226dc078833f105a18142a2817d024d03c602180f0859320b40038303050a309a0d1c1a315c20cfa150c04308720a840d184c5059203c63048605052e15b407842c9808610e44db85cd04b7005c4d78a0104d606945b4825a834721d402185d7112a0b2456683dd10ce20b40d1898911250b2644a80430872182430282970a8a03c42b88893058b13f4160c895105a1c0460942a188720a8417389b685430cfc13082c108721214449899b05422252160cae110ea132c433858f105909a639a873300e2236413442bf81ea1a4215ecb8105150a7e28581ff166d08ee2a9819483db123c50e4119850a04620e7c28502fa04620d8c615121607b41bd81ce8293010c2d6413d857e25b209ac0770ada0812084c42b0bd503c60218135001a318c1d94073864a21fa020c3490037044c0d640178212010407e801b0bae1084009840501e2005c29b85ea803703f416d80fd00e6006c02089e9081501ce03981098082281c19d8ae7178a069458d407385ea01cc07e889704ae04f4202840d1132255403fc00f0bb5010607e8007008201fc5cf81a5021101fe09e8c70808301d449b804080e7052403f8c70802f005c03981b11635052600d80fd0292262414f8256829303f412b801b01fa01d409e84050d0223a4020407f827a08ec03f80fd027612b414f82df05d60524050423b81fa04f420283b500ff01fc03a84b305921244020423981fe1022112cccd034a096a0f2c5090a0e0122059c5a50e66236401f81dd03ca064a021c043016608861ec8898816708841ec801b0b5e0c0c3c18883074a0a140598225108508861ec85b110e9074600281928087010c108833f002208242d782ef0605010e2d785b100360f644db8303132e1d5c35080430022089c0e88874808708f42d883d910ea16bc18182850b5e16c400d83d9136e0c0c4cb8757065219643ad86410d421a5c44a87831086066c11c8a390672031c32f81bf008627fc110826f015108e636e86a10912121c0cc80c704760f22112c1c30d4208920a6c199009101160618238805b00b40a6403b807601120abc03b02ad017e01d805e857700ec5b142b9805a00ec1ae40bd805a00ec05e4241805a00ec12041a1805a00ec0d041af807600b40d742b7807600b419a429b807600b4193428f807600b416e4119805a00ec08c4253807600b4129428d807600b4358417b805a00ec0bd403f805a00ec01f40eb807600b4075415b805a00ec0ad4123807600b4091416f807605ba066c03b019901a601d806884d300ec5f0417f807605fa126c03b151d0896016803b0b3d086601d802d0891084e01d802d0eb9070e01d802d038507ce016803b0ab907c601683aa83df00b45b24163807600b40b141dd805a0a6a0ddc03b14ad06ce0168480835b00ec3744005805a00120ccc02d0c5d0656016803b1185064e016803b0c85057e01d802d0ca50556016803b0c6d054e016803b0c990196016803b00c904ce01d863481eb00ec327404f8076013a072c03b0c95014601d8632809300ec3234043805a18b2019c03b11f1006e1ec83dd0b56006c02880e50086073402482250456172425982df0065012602488428087010c00d40e5803616ac645801b00a202cc2d88bc5002613e40998b9905ca0b7c02d80f501ee039433b834281cb16bc181833f051a2e5407285ab00ee06cc0af889902e62f7c55c89ee8267006c2d585c7096502ce2e5822480a3055400dc5b10b5e16ac0cc8195003615a417e80510a4602cc1a18c7f193e0cfc526822b076a1d2403640b38332065400d826b09d6326c19f85af0b96089452640518332065400d826b0a8a16c42d78303178a2b9c1998af909d6064c02d82c511c602c45d28439067e01243c6883f107a06b43ab401b832a06642d885ab003601445e281330686100c27780b302a61ed2099c5ab032a06640288beb0b5e006c19f8af911c62932028c5ab0a461d0c2788b9d039616742e1859a803716ac09987e300a2006c5f541958b5e0c0c0ca886711260bc41428c56832b06542d885af10f221dc43f8ac9037610e42f18703075d06ee2d885af06060aec0be8828835b27ac36e81f10bca205a0ccc1950b5e2b320cac5c513b9064e1db83dd15f1054e00b8b58806701b45de85af0b5610c40ca403190be16a441a402f8422217a016c1530f6e06642d88193006200cc017847b090a11f43e287c105d200b42618545035a1f4c2a6828f0f9106b63038a19184a036a017ca9b005b1c24353868302a61edc0cc8031005a00bc3d382370472084419f89e5050a1f2418d87d28327064c0ccc7cd006200bc2dd873b0e661c1c0cc41938f4e00c4016802f03261f4c30a87c913ca19f448b819991b22e2454d41938f4e00c401680330f7a18843e4854d09861c2434189e482a71ef40a987cd03260f5c3d94193806200bc01985b90e761ccc38389930982168c509415387b21ef20a6c213194503be0d681a501f203bc198805a821301cc0ca40819a26176a00ec03b003a00b4324403b80761f6203ec5470e41011e079805a8077020403e803b008e)))) (q (q (ReplayFast.packedGroup 6 0x824359889281bb004417740c187b2030406e875713d60f4400b83dd036d03762f6801707b202da060c3d1132e0f6401240ab802e054a04ec4fb1061005e00b80ab008613a200bc0ab04ae030402180ab14b216b4276847b13121e2400b804103560694079809d01f2016c115800d07a204dc477842906b2088401283dd07c2037209bc043015629642d68789013a03040d280f300b60f444c4822b035603e400684ed09ca11ec00b804107c217ac1db83d907ba08841ab802501bb0bfc1c4846714ea185444a817900ce0e941018316802f06ac0d28017135e2f14006837f0f1208e2060c0ab14b2010c0608789013a0972060c0dd01820d841a984f2818302ac06e82590181037602183b707ba262410340c1815629bc02d40ab808602ac12881370f12067407f809d01e626240dd81b901820344469843317460372060c0ab04a206740218789013a262409b81bb037203cc07f80c107b210dc196835f09e506e61db83dd040d0306055825100861e240ce80ff013a03cc09b81bb0372262406083d9159906e653884f303720cf41618353076d06e65d1837f121506760218a00815728bc02187890155030614b8295046902ae02185ad018206e413d819d052e0f6423d81bd0156085a0dec1bd0141067602185ad08f603040dc827b07b2067410bc3d1047d067605580a1027606720dec3d107c2033a060c043018106ee16389e28373005c003819c836f224c43a8485164d067e00f8021044505ce19f885e829b0c8c190814c8273152c61f412b8a3a123c278895d09de2e740f340ef892e273a076c1bb041e03ba062c27f03de0a9c33580510372085a05ac5eb04aa06944774079841e0012036c73311b21cec383817d13720bb40cc8215018a08da020c0411105017609c88ec80a70e2c2a7857e80830174445877f01da2104020888d04e223fc104897f0e8e087c34d404182e6017444580410b761d44399404191120104029888c8083222409581b705021cd44a1828500f61cec39989350efe18ec0e188410be6151403c819f0bb613e41398707037a01041158429016a016c3dd839b00da0cc445e8362837b1dfc24d822b016a016c1a0882b153a0aea0cfc2730efe006c1a0819e80f30a143bf829f0e6a1cfc15289430c8201e42ee41b780ba222c142877f10aa09f410882610b761cd415289430d5606f2095c12b054206dc02e888b050a1dfc2dd82a58e6a01ec4a18b43035904ae02e812a85430174095829f80ba2f2c445427d80ba222c51088548083017444588850b761cd437c8943135222143bf8887001e01fc4dd80410f21091e3f18428843f04441a681c70359005639f86410e66236439a86ab04fa00520b9c94b111d00561088261148e1f441238173002903be1d486bc808f06ac0d280ef001a0cb45a9804683bf02fc0af412b84e2072442040ed80ba0722048c25f04161adc35a86970d56087c1238ae303be04ac048810701d90a0602e85bb1115096e34682008467122400242278b660b2c4fb800d01b6314a0c1c183050208ca07dc73f0c821ccc46c828301f60aaa0d0c57d034204961548125055d08964da84bf01ca052c56241f784ea160a0fac141055d078e02786eb0829068e138874b0eae268c2ee8187082207920c3c355161a057a0bcc83f10ee2db441440ed81da19ac0ca4153912a224c04282c48293263c11041278282054c33940dd867a13ca022c8b5115222bc24285470e150096022802500ba061c3c18875087610fc208840f01ba1d2c35b882d024e26dc30a889503fe210c1388afd03450116012805d030e1e0c43a843b087e104420780dd0e9620b409389b70c2a22540ff8227102a078c2ee82730092057c0bc8281008a1a8c31e83dd0291078e4168025030e21d402e8783087610fc208840f01ba1adc09389b70c2a22540ff85130bb2068e02482a90502057a0c3c02510ea0f74433805d024e26dc30a889501ba1d2c4168aff087610fc1d287830d6e176c2ef851304ea04cc024867302be07dc152814082932ad443340dd81ba061c2478148830f21d401289b70872010c41681270c2a2254448850b0346176c3a6872313c21514306827b03fe1d3c32081e3021a061a0f1c82d024e00944db8615112a224428581a30bb61d3439185850df60d145c34187804a26dc21c8043105a049c30a88951122142c0d185db0e9a1c8c4f085450c1a09ec5b688430df612943508186834720b4012805d024e26dc30a889511222db4421850b0df612943508043087221d4207841103461514306827b030f0a7c012805d087610fc139804902be089c0f181868347009402e8875087610fc208840f105a049c4db8615112a2db442181ff165a09cc024815f044e05e41408187808a205206ec127004a26dc30a88951126049c01289b70c2a0214350882d00ba13f406e887507d2103c20881871672210a0c3c783044e2054416802500ba10ec21f889309fa07fc09389b70c2a02144f089770e3e09cc386804909b6057c06185a516250376449882d03fe049c01289b70c2a02145068b9b0e99009606e833f0422001c181882d189e1a7c4a186ab04fe10e401240dd800e0c0c1428043024e175c31381a31126005c21c855715421d542f188911206061c11385ad019e124406e8382830f210c0c3882c8347005c21c89af04d6) (q (ReplayFast.packedGroup 6 0x142406680510d861a3c36a8063101a034c1ad82d901b200f4044801c81b312145998be281a712142ac892680c71a3c33880d3189e075c0a0806301130804092407d8016001c0138847090a004c4218619044e20fc1eb83a5024220f2005c0270ede21240058089109a03bc078884708e6121407185bb00fa281413a82730e6a1cec1a3870d0e461c1c07a84dd0272297406c40f18016009c2dd80f103da20fa078c76f007e208a077c08919962132071c84d004e255452f40898112210a005c84316b6002c30989208017009c2dd87351286213400588490aa2153c013876f00261cfc32080e3107e10fc0ca80ef140a1774207841104e60142077c57d0a261444028827503ee2f2a005c00b01cf0f5c421400b96b6009c009883d03da002c41f40e383da2d6a059c0c9016501fe00382270c3201fa020c40900810386201804081bf101402040dd81fe010206dc0f70081034607e8040819f108402040cb889a0102060c417008102f619d80408173008411240af894a06ba055c6c7007502863bd80bc813f0084146409b804205ba02fc02100bd00460088c0c808b0044022408d8022055a042c01115d9020e008858680ef00445f940758022038a037c0111985019e008883480b700443c94059802218a202bc0111151011e00888ae8077004445a4031802221ba017c01107c900b6008887c804f004442540258022207200cc0110b69005600884d2801b00444504007801a106c00c8027000e01042bd80250562027400a8875074a2264208840f11221e0c23e85b915161cd437c882d0d5200b407240159132224400380410bda135423e85b917961cd413a82730df2250c4bd85db0076145438d80e5005a0052012c011001a009420d8019004e159c2bd8017112e16e401788990e6a250c4d18842805f16e439989930e761c1c39a8007008221d4421891b1132001c02083a5128617b426a8411081e224401782f70f0611f415980ef01ca012404680050e2e008e17980230d9100562dd873311b21cec38386bd030607c40c08a5d121a0dcc2b2400d801a00c45c085670062003420d80190022057444b85bb002a215a018c011001a01dc0128567004e001c14a8c2503d2301c24a833d069e00c42cd400d802216cc013856701b618340238057001a04ec02c85f109a101662d9856701b618340238057001a04ec012800700b62eb402c834f0409016e2d985670c1a062c01284ef09e62ec427181cb0622166a02bc011004a009c2b382fb06fa0de426884f30b36072c09a4047802216cc2b380db0c1a09ec012841b0032011c03780ef11ee062c1e580b900ae125404f809b0196051c114806717ea01d42798389034a0e4c02d811f081a28b203ac8eb00af00942b384ef0fc6015a037c5b30ace036c306806f0531015e1bb8134808f009c0088031879e1342017c8570106210a012c025003229c427c841b113216e439a894311be0c62012c0110032225a011c38f0ac900662b380270c320b3401880190046001c020802510c221fc45183a5005d009602380110ace009c30c82cd0032008c00380250081011e2b380270032008c26a86190516074c00380410bda15ec2dd87350e76005437c89430e0e1dcc42c847d104a05f44f886a9121a0dcc2b2803b0e3500c630c8184804b21f445083a508fa00c200cc567004e186413d8025031606141eb8018805f11f42d4883680330b34003804107b6006400885a7074a21f443f88530b7e098439a8bcb0d560fb41244019802200bc45087870032216443b85bf08760844134402f802211f402387330b7a00bc43e8b6b1039011e46c89930ca2069c08e8211045e284c42840258ace1864166802700ea115c1cb8595008e11e40428025028a046c02b83b7085a2be407340258ace186422b86050b5616540a180df01c21eec53887b9004a0cdc050408580ea0f8c0678145133e046c08a80a1066e0be41c440478ace186422b85950c0a16ac1234027808e186424785670a3a13bc042800703ce0e5c1618026808f262404285670a3a02ac077848f09de011c09585f904ad02ae127809d8022225a042c51d02a101fe007831880bb00444f5863b0b7604a2012c4f1008e13ba011c6190579005e00881c88027001c020401180220cfc10883d9105a008c44a85b7004a0d9c0098a8304c2005a012c011067e08441ec8023112a3024169402387a20f6411e82210046034c0088875004a01743ab807f000e01041d2831480ff004419f878d060501761ec801110ea008c06981ea80871adc3ab810d055a25441aa812680470f641f08814802f034411040139126008c09e401187a20f6443a83d900220f744334011802208f411083d9002e010c1788013000e01041d2889300ba1c0c604896480bb126c007847d0df2250c359879916ce01fc416821505a210440b1401380860f6400b83128023005c042804308fa126c1e883d900ba30ac00980110082209c29983a5041224f404e883280bb005c04282c080870f6444880430b6e03041b38615098a05641e883d901e20f740d8805d0525010e2db80c106ce0f6402180ab0441010e1ec83d1002e010c00880af0c1e09ec16a8895113a342c09e882e81830f4400b80c102920a14110823d0cce1d5c4f58085075e005c0608221002601040a48285047a199c3aa83a501ba) (ReplayFast.packedGroup 6 0x13c02486d703320d6c16882ed0611029e2dc873b0e0e1ccc49a83690e6a250c17b806b0b4e029c051829a814f111c4ba812d14a901f61d383a900f9028e13c8ad1179501f602780490d8a066416b807c811711f41b4829a80ff00241b3803b00b601dc14740798012228c00788c880d30b7c5754059874a030c125404380e208cc35e403790ee29245ab40338282200a017c2ad0ffe0aaa004c009013a00bc01982e3166200da019c033005e00dc0038015153100de004803313f616ec39d8707182500d61068078806700dc02c80350af6005c0048783113616ec39a87330e7e18ec4b0893511b21904586835503c20194348803304120a1446e8043037e080202cc009002e210a01bc02f006a14bc03f40358012022c017c05900d20f3c0178009112100be03483d3005e27ec00b80090006219c2dd87350df225ec39988d90e761c1c009889512c21be40b68815041200dc23e80f500e200d435e80a3050602fc4d840a3875a11f40c9817f03e2029c5a84069801201a404e407d82ca24ba035c209151501a60048017005e16f439a80030026224443a804188fa2df201ac50d138d00be020802f002e00240e0402f802e00bc020817300122932017c02f079e002402085bd0e6624d401a8017001216f439a80410e6624d435580cf132e10e4421885701be09fc63d40418012226c004809d005e0f3c03e800913a6033c21c80df01b603da017c00911360164020802f002e00244e98783188e224442b88430236097c2dd87350e661cfc35589350c82092462c82ab01d20fc40f781b3148100be0178009113500be017805980120272017c02f07a60024035843500b2147c2de8733126a01a42fa827b016901a600b80090b7a1cf44ad87670e66236439a80690882110c40a80339086066c05d820900662842035c009013a002403540698012226c020c009013a00bc00b80cf141e037c07083d315ca038a017c0091136002404e802f008200242de8733126a00d60d480fc805f002444d8009013a0024067802f00d216f43998935014600d41db40a3816214d403f40418012226c004809d008201f4067404180d21e7c02040a1817a03441354041801202740048041113501f6004807c80830024020807d8b7a1ccc49a80fd021a17bc4cb4041801203dc06d8041076e02c401740698012016444d8435013a01a408480ce80d30374004c94b07b6002201acaf916020382004c3d708562c2401a807706ce0f3400b8027008e0094215802d1472030c34f86a1020625843ab800900ae2b7c00b802708560fcc21a80ef01f205cc051825f00f900d61e6803508562b7c00b85c10e66236449a873512c21be401a80a108560fcc2f584f9015e170439e895b0ece1ccc4c988d90e761c1c4108873116601a444040af820a0a146888119168a045c4ba85f3107e110c064816d136202ec057403581420f342e08733126a00d40798880814302841e685c10e66236449a842b0bd20fcc0778115132e10e406f80e701c103be06d80f08143028400b83cd085617a42f5864501e2036c0d485c10e6624d446c8115020200242c440a1802e0f3421585e90bd616ec3998935014203fc44040a18b761ccc46c80a1107a204408e8872814303bc2a081cd09f206d42dd873311b202844238819115a0476061818e814316ec39988d9126a1cd437c8d111a1a1e4423f85f312a2002416889d70abe2b040cb881b02ca028208dc89b04fe215a08cc813168a208208bc8b3168a21ea019c0710065045641088630f522202086cb5710e901060208a8501bd03de2f480f70bd502de2d383f680d7226c05b806a821317043998935006b00d407f41018656217207fc879020221ea07ecb4510e903e6309836708560f3401680c302060edc23a8af901c103de29a805881eb11f42a7892681e722cc43988ad094e0d9a077c0ef15ca03c623a80de81df0edc23a835101c1039e06783f315be045c071caf9076d037602c85e8817b036c05e87bb01b902f605e849509dd00160f88b05000903262aa823a818f10e4070408d8192031c04640ad81ba037a041c01700ae13e404e801d01060a8c01d809b0062009c03a80ad06ce038c0b980010d3e313c03340e38c32004c1048227005a0b8403340ad8412142424d805b050a04640ad82530386052c35086b911e2042c0b886790199020e27c800b0076042404e401d813a13e404182a30039026e1eb809c8117016416a40898a0213fc024407f819e17aa03ec08b004d01b60f880e4803b015c02384fb0019002e02b84fd008d000e42180030c26061400e40038016211400e80071092213428580270f3a1dbc00985bb0e6e275c39a873b081e104437c89430e461c1c0ea849f0bba08c4139805100920654001807d00da026a03ec00b004e211400e800710922134285879d13ae004c421814f070a018e1e6883e8007039436180ad05ae000c04d401d803a039c41e401d803a1c1c031401d803a018e39d85bb004d007637e801d0026009c005879d00c627ec42685bb0e6a250c03f883f074a0482031c847004e21144248b5b0a661c84501830713650076005884502ea211c013884d188a1f1a005c0270ede004c24d800b0af6001c423807d1076210c50d884d188a0f5c41e85bb17961cd439d87330e7e103c20889430d9a1c1c46c86410fee))) (q (ReplayFast.packedGroup 6 0x1c1c4c986411236269421f803303260654032815f00a21c6c0f2829d004500ce13880d9071e0a7415d4011893615ec13885bd12fe1d1c39a873b0e661cf439f863b0066103c20889610d9a24d44ad864115962c340f0818703461afc369804900220d6c0e3880310ca088c06b82d8806709c439a87330e7e250c4b089350c820e1c4d188c9033e0d540f08187081e19bc0198048809716ec39a863b12c209c40cf82b88037213c41e801b107d00a601a8037003725c4043401987ae01fa008c04b0e69000603f801d07ae000401d8367006201d41e6801b005a015c0418011090a1774254874a800301fc00e800100821e6c4278271179616ec39a894312c223241a6801b115a14241b281ac800301fc00e8001079a16ec3998935018200644cb890308720f6c06f80690159006e1e6848f003216b2000c07f003a0f5c24d857b012e16ec39a87330e7e250c35589350c8200043b78063107620fc6228c4b0bba294c13f8029069a01ec06282a880031cfc3208733126a1cec366873512c2006c04984d50001006e01b8035003601cc026808f025e294c62c84451182062410940018e6a258449f80010096214a04bc3cd00fd024e39a873b00021c1c428885303f6263442d407f813a01fc44d40858076016c0138367039e019a03fc84300861e0c058401d801e01fc003801d010a009c0228619001a019c1048013007605ac34c8abb04ce0e940b98227005901fe0078027001a01fc0334045801e0272004c0090089023e004868481170024186408180120c7203ec00919d100e6004803880f3002404740738012323a036c0090f2d01ae00488aa8077002401d406380122132027c0091161010e00488988083002445c4037801221c201ac00910fd00be004883680370024430400f8012006c3c388a3108a003c44f85bb0e6a1cec39f894312c21c1c3208afd006e004c048838701ca04cc0288673129e23240d0802f10ee0e94364803515160874021805f162207fc09281f4805f0f3401740378012006c4518845001e227c2dd873512862bf439f86410e6624d43c388a50102251c4648511012e06b465f81f6801f006c01b8009000e2114451800f0a4100de004801b108a228c452802f009e01045248bfb113a003c03c874d0e8a1c3c49a84db006e296c18f80c1018d012e4a189a311920d3400086bb12c21ccc39f863b126a264c32081c3088a294c0f0819502be1b4437086e50cde14640258803038e104c0a080a501d5013e004801b1146253c45288450f0e0ee40208a4917f6227400780790e9a1d143a7870f126a190426d81e114b60cbc1b6819304320c8c1f780350ca101064e1800909aa006c2bd884511461e1c4a18961134623241a68099144604440e382ba805f224400dc00900822264020804f0b761cd437c897b005e000c00d8894809f00240178007000601042dd87350df225ec44c8123112500be0048041159a01042dd87350df225ec44d8843001222642bd804f0b761cd44b08279179600bc0b580ae809f16ec39a894308fa1be40318733126a1cec383863b01160a240e140238d7a247c01180348083013c009800300da16ec39a86f912f601ac00d8041079a21ea036c04f000601b4035c04f0012004c03583a500e501ae23e806b000501b60038092803711f42dd873512860bdc37c850b0e6e086c48a85dd0f4a0594089806d003501062dd80410e6900be2dd8733126a1cec38389330e6a2a9c23e86f91286018c39f864100fa2cf4144807b057e00ba03ec47d06d224cc045806504ea1a446108bca80c7145c2ee81c5094101864b086b314ca01b2027c06300c216ec39a87330df2250c4b0899312f60bdc03e883908fa05ac557891504e2268c10e80af079a0f5c2d381ad110221cc48d804e80fb018403185bb0e6a250c17b86f912f61ccc49a873b0e0e258403e822d12662a9c419816b1346025c05a407d8b761cd437c897b0e7e190439989350e761c1c1e68aa708fa0da4499857b12860bdc050816b07b629b4045807d027e204a03ec47d014e01f403540a192860bdc4148a5313460a6c0af825b03ed018e030879d0142018a04bc5bb0e6624d40c380970091028642785bb0e761c1c399893506d2208c39a86f90d521dbc529829b00aa01ea049c00f17f616ec58e87350ed6048c4184061801211f445c8c85106e21342dd80ab0e6a1cec399873f0df2258431e8707126a19040308093162a2532049c00909aa20dc6428925069611f41b4893309f221342bd809310c202a4529835510fe030406580a101bd02a60aa87150a3609b40fc8803169e02a406b8190812700243cb80b704c60932030c0090df224941a5847d11720da44998797186a01844558a290be605dc0b484fb026203b4049821881772dc439a40b784ca2ac2048c511081e2812026c0090f2e2184647820b04be25cc466878d12a2024462c832f0556076415b868d0402012c02681bf15a6031205ac0af035902a6025816703f22a8c11182af041e050433080a8816316ec31d82b8812700242dd8733126a0d5439f86410e6a1aec4b086f90f2e02c405a826f16c2279c10e84a30126041c08585a7041a02dc15583f5056a0a1c22081d0816b00241aa8797049a01240f98291048102c6004879703c602be08881130445013e2dc873b0d9a1cd454582b3041e) (q (ReplayFast.packedGroup 5 0x16c01d8013000a00b41d28009001a002c3a5874d0d2e1a8432c87231446060c3b4847b090e12240088031002a014c0c9808d0cf207744d58171097226d200ac00d09f20052008c47b0ed208240c1805b00760b8c25a84f900ce2ce40ee854f0325002e0078007000600ec00080470412004c002802d074a002400688c909f2002c2478015001e026a004c47d14fa232a002c0070006003c1048001008e00ec03a805b0026004400c824503da002c02b8009119212142a3874b0cb225dc4f5805d075a07f452e81db000a1a2200cc00f000201bc01d4011879a0112007c0070006004c000801100da013c2dd8209001e00d41d2801b005d003e0008011009e001c00185bb0e761c1c10480130e6a01c4386806d001e0064136826f03da022c035801d14ba0eb40a68199011201e200cc011000e000c10480010b761ccc46c81830e761c1c036869b01f60f3c01b8019011601f400e8a5d012a05ea00cc00703da003a00ac015096100460088007000609c4007849b002616ec0488bcb0e6a1cec39f84111286258439187070c822bf4464801900a2007c338820900e2087401081ff013e0abc0928b110281008602f80b88023001c001800104121e3c138800f0936004c2dd8bcb01461cd42078943112a232400883cd0576008c43d401d8e761c1c00380030002022c03e8039097602ea003c00100fe001c01d802700ea011c1b3854d00ee17cc06a83db0049001e000800f0936001c020884f11661e6c2dd827104121cd439d87330e7e03ec5e588ff0146250c391870711b2190457e88c90306144400f80e500a2297433c819502e205f41808a32800f0074003401f805606840878050800f00040408006803b012c0008055154a212200dc17d0e6a1ccc01f86bd11b2153c05982368033007c0108998802309dc57d88fe800f2a940274001802200ec03a8001000e020c02b80030412004c2428019005a0e9432887450bb900661e6809d0023006c0008013000600741eb8029000e0064008402987b6006a011c485070900761e6801b8086000400180070026224c2de818d0e6a1cec399870711b2250c1048319070e079428385090036156c030818114ba08dc2ac81de803716ec39a894312c20c641c3820915220334359866319ca11da00cc5bf0e6a00641d282090d6500662df873d12b61d9c39988d90e761c1c39a8865102620a406982090ab605f412188f1007a122c4b783ad15ae05840e8401190f221ac02c881880030214000801d012e006401180110035008e01480408023126c2bd80110f3622044398271074a0bc42dc8bcb0e8e1cd439d87330e7e103c208894312c2) (ReplayFast.packedGroup 0 0xb80070006003c1048001008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h48 h51 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h108 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1186,Z2317,Z3256⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4131,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 (R u27 Z1539 27) 32),(R u57 Z2496 57),Z3512⟩,⟨(R Z627 u69 69),(R Z1797 u115 115),Z2757,Z3784⟩,⟨(R u51 (R u27 Z913 27) 51),(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4031,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1293 u28 28) u58 58),(R u106 Z2361 106),Z3307⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4150,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2563 u52 52) u58 58),Z3575⟩,⟨Z686,Z1860,Z2782,Z3828⟩,⟨Z1035,Z2061,Z2911,Z3941⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4054,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2396,Z3339⟩,⟨Z481,(R u65 Z1670 65),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3633⟩,⟨(R Z761 u48 48),Z1905,Z2802,Z3866⟩,⟨(R u6 Z1071 6),(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3965⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4088,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1485 32),Z2424,Z3413⟩,⟨(R u108 Z566 108),(R u106 Z1730 106),Z2729,Z3722⟩,⟨Z847,(R u70 Z1951 70),(R u51 Z2823 51),Z3900⟩,⟨(R u7 Z1127 7),(R u108 (R u106 Z2265 106) 108),(R (R Z3182 u61 61) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2327 u105 105) u125 125),(R Z3260 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4136,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1544 32),(R u57 (R u51 Z2503 51) 57),Z3521⟩,⟨(R u6 Z642 6),(R (R Z1820 u44 44) u52 52),Z2762,Z3792⟩,⟨Z963,Z2005,Z2890,Z3926⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4038 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2366 106),(R Z3315 u96 96)⟩,⟨⟨(R Z443 u42 42),Z4159,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2570,Z3589⟩,⟨(R u7 Z700 7),(R Z1876 u5 5),Z2786,Z3835⟩,⟨Z1043,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4059,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1451 u61 61),(R Z2404 u48 48),Z3373⟩,⟨(R u27 Z493 27),(R u65 Z1682 65),Z2687,Z3645⟩,⟨Z792,(R u6 Z1923 6),Z2808,Z3875⟩,⟨(R u6 Z1077 6),(R Z2196 u59 59),Z3087,Z3971⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4106,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1490,Z2430,Z3439⟩,⟨Z599,Z1746,Z2739,Z3746⟩,⟨Z858,(R u7 Z1967 7),Z2835,Z3904⟩,⟨(R u71 Z1144 71),Z2278,(R (R (R Z3207 u94 94) u122 122) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2339,Z3292⟩,⟨⟨(R u1 Z373 1),(R Z4140 u48 48),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u27 Z1552 27),(R u121 Z2522 121),Z3550⟩,⟨(R u6 Z651 6),(R u108 Z1830 108),Z2767,Z3811⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2035 u48 48),Z2900,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4043 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z1339 27),Z2371,Z3319⟩,⟨⟨(R u106 Z460 106),Z4163,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1640,(R (R Z2589 u82 82) u122 122),Z3613⟩,⟨(R u7 Z706 7),Z1884,Z2791,Z3854⟩,⟨(R Z1053 u69 69),(R u108 (R u106 Z2156 106) 108),(R u121 Z3028 121),Z3952⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4078,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1468,Z2411,Z3380⟩,⟨(R Z526 u91 91),Z1696,(R (R Z2697 u84 84) u115 115),Z3663⟩,⟨(R u1 Z802 1),(R u70 Z1938 70),(R u51 Z2813 51),Z3880⟩,⟨(R (R Z1105 u82 82) u94 94),(R u108 (R u106 Z2252 106) 108),(R u108 Z3097 108),Z3976⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4111,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1494 32),Z2464,Z3470⟩,⟨Z610,(R u51 Z1754 51),(R Z2748 u125 125),Z3756⟩,⟨Z868,(R u7 Z1976 7),Z2846,Z3908⟩,⟨(R u71 Z1156 71),Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3999 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1269,Z2357,Z3298⟩,⟨⟨(R u1 Z383 1),(R Z4145 u48 48),(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1581 u91 91) u96 96),(R Z2537 u115 115),Z3568⟩,⟨(R u70 Z668 70),(R u108 Z1839 108),Z2776,Z3823⟩,⟨(R Z1027 u5 5),Z2049,Z2907,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4047 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2382,Z3331⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,(R u1 Z1650 1),(R u51 Z2607 51),Z3619⟩,⟨(R u71 Z727 71),Z1892,Z2796,Z3861⟩,⟨(R u6 Z1060 6),Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4083,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1478 u94 94) u125 125),Z2418,Z3386⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1718 u42 42),Z2707,Z3716⟩,⟨(R u65 Z830 65),(R u70 Z1946 70),(R u51 Z2818 51),Z3884⟩,⟨(R u7 Z1120 7),(R u108 (R u106 Z2261 106) 108),Z3178,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4127,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1500,Z2485,Z3491⟩,⟨Z618,Z1773,Z2753,Z3776⟩,⟨(R u27 Z903 27),(R u71 Z1991 71),(R Z2858 u115 115),Z3916⟩,⟨(R u32 Z1174 32),(R Z2302 u61 61),Z3244,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1193,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4132 u48 48),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R u27 Z1540 27) 32),(R u57 Z2497 57),Z3515⟩,⟨(R Z628 u69 69),(R Z1798 u115 115),Z2758,Z3786⟩,⟨(R u51 (R u27 Z916 27) 51),(R u71 Z2002 71),(R (R Z2884 u52 52) u64 64),(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4032 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1295 u28 28) u58 58),(R u106 Z2362 106),(R Z3312 u96 96)⟩,⟨⟨Z421,Z4151,Z421,Z421⟩,(R u32 Z1589 32),(R (R Z2565 u52 52) u58 58),Z3577⟩,⟨(R u7 Z691 7),Z1869,Z2783,Z3829⟩,⟨Z1037,Z2063,(R u57 Z2926 57),Z3942⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4055 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2398,Z3341⟩,⟨(R u27 Z484 27),(R u65 Z1673 65),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3635⟩,⟨Z778,(R u6 Z1914 6),Z2803,Z3868⟩,⟨(R u6 Z1073 6),(R (R Z2193 u44 44) u59 59),Z3083,Z3966⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4089,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1486,Z2425,Z3415⟩,⟨Z574,(R u106 Z1733 106),Z2732,Z3724⟩,⟨Z849,Z1952,(R u51 Z2824 51),Z3901⟩,⟨(R u7 Z1129 7),(R u108 Z2267 108),(R (R Z3184 u58 58) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1223 57),(R (R Z2328 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4137,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1545 27),(R u57 Z2505 57),Z3524⟩,⟨(R u6 Z644 6),(R (R Z1823 u44 44) u52 52),Z2764,Z3801⟩,⟨(R (R Z973 u28 28) u52 52),Z2017,Z2891,Z3929⟩⟩,⟨⟨⟨Z88,(R Z4039 u84 84),Z88,Z88⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2367 106),(R Z3316 u96 96)⟩,⟨⟨(R u106 Z451 106),Z4160,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2573,Z3591⟩,⟨(R u7 Z701 7),Z1880,Z2787,Z3837⟩,⟨Z1045,(R u57 Z2081 57),(R u121 Z2936 121),Z3947⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1452 u61 61),(R Z2406 u48 48),Z3375⟩,⟨Z504,(R u65 Z1685 65),Z2690,Z3652⟩,⟨(R u1 Z795 1),(R u6 Z1924 6),Z2810,Z3876⟩,⟨(R u70 Z1086 70),(R Z2222 u105 105),(R u108 Z3088 108),Z3972⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4108,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1491,Z2431,Z3443⟩,⟨(R Z601 u5 5),Z1748,Z2742,Z3749⟩,⟨Z860,(R u7 Z1968 7),Z2836,(R Z3905 u84 84)⟩,⟨(R u71 Z1150 71),Z2280,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2351 u42 42) u48 48),Z3293⟩,⟨⟨(R u1 Z376 1),(R Z4142 u48 48),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u27 Z1553 27),(R u121 Z2523 121),Z3563⟩,⟨(R u6 Z653 6),(R u108 Z1833 108),Z2768,Z3816⟩,⟨Z1004,Z2040,Z2902,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4044 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u106 Z2372 106),Z3320⟩,⟨⟨(R u106 Z463 106),Z4164,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u1 Z1644 1),(R (R Z2591 u82 82) u122 122),Z3614⟩,⟨(R u71 Z714 71),Z1886,Z2792,Z3858⟩,⟨(R Z1054 u69 69),(R u108 (R u106 Z2158 106) 108),(R u121 Z3037 121),Z3955⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4080,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1475 u89 89) u94 94),Z2412,Z3382⟩,⟨Z527,Z1699,(R (R Z2698 u84 84) u115 115),Z3689⟩,⟨(R u1 Z804 1),(R u70 Z1940 70),Z2814,Z3881⟩,⟨Z1110,(R u108 (R u106 Z2253 106) 108),(R u108 Z3098 108),Z3977⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4112,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1496 32),(R u108 Z2466 108),Z3472⟩,⟨Z612,(R u51 Z1760 51),(R Z2750 u125 125),Z3757⟩,⟨Z898,(R u7 Z1977 7),Z2847,Z3911⟩,⟨Z1158,(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4000 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z1274,Z2358,Z3301⟩,⟨⟨(R u65 Z396 65),(R Z4146 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1582 u91 91) u96 96),Z2541,Z3570⟩,⟨(R u70 Z670 70),(R u108 Z1842 108),Z2777,Z3824⟩,⟨Z1031,Z2051,Z2908,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u27 Z1348 27) u59 59),Z2393,Z3333⟩,⟨(R u27 Z477 27),(R u1 Z1653 1),(R u51 Z2610 51),Z3620⟩,⟨(R u71 Z729 71),Z1895,Z2797,Z3862⟩,⟨(R u6 Z1063 6),Z2181,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3962⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4085,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2420,Z3388⟩,⟨(R (R Z551 u28 28) u44 44),(R u106 Z1721 106),(R Z2721 u61 61),Z3718⟩,⟨(R u65 Z834 65),(R u70 Z1947 70),(R u51 Z2819 51),Z3886⟩,⟨(R u7 Z1122 7),(R u108 (R u106 Z2262 106) 108),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z315,Z4128,Z315,Z315⟩,Z1534,Z2488,Z3495⟩,⟨Z619,Z1777,Z2754,Z3778⟩,⟨(R u51 Z905 51),(R u71 Z1993 71),Z2859,Z3919⟩,⟨Z1176,Z2304,Z3247,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1210 u84 84) u96 96),(R (R Z2325 u105 105) u125 125),(R Z3258 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4133,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 (R u27 Z1541 27) 32),(R u57 (R u51 Z2499 51) 57),Z3517⟩,⟨Z633,Z1799,Z2760,Z3787⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),(R u71 Z2003 71),(R (R Z2885 u52 52) u64 64),(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4034 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2363,(R Z3313 u96 96)⟩,⟨⟨Z424,Z4152,Z424,Z424⟩,(R u32 Z1595 32),(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨(R u7 Z694 7),(R Z1874 u5 5),Z2784,Z3830⟩,⟨Z1039,(R u57 Z2076 57),(R u57 Z2927 57),Z3944⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4056,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1428,Z2399,Z3351⟩,⟨(R u27 Z486 27),(R u65 Z1676 65),Z2684,Z3641⟩,⟨(R Z786 u96 96),(R u6 Z1918 6),Z2806,Z3873⟩,⟨(R u6 Z1074 6),(R (R Z2194 u44 44) u59 59),(R u108 Z3084 108),Z3969⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4103,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1487,Z2427,Z3417⟩,⟨Z580,(R u106 Z1736 106),Z2733,Z3735⟩,⟨Z854,Z1958,Z2830,Z3902⟩,⟨(R u7 Z1130 7),(R u108 Z2274 108),(R (R Z3205 u122 122) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1225 57),Z2329,(R Z3263 u125 125)⟩,⟨⟨Z368,Z4138,Z368,Z368⟩,(R u27 Z1547 27),(R u57 Z2506 57),Z3545⟩,⟨(R u6 Z647 6),(R (R Z1824 u44 44) u52 52),Z2765,Z3803⟩,⟨(R (R Z975 u28 28) u52 52),Z2023,Z2892,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4040 u48 48) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z1333 27),(R u106 Z2368 106),Z3317⟩,⟨⟨(R u106 Z454 106),Z4161,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2579,Z3593⟩,⟨(R u7 Z703 7),Z1881,Z2788,Z3840⟩,⟨Z1048,(R u57 Z2083 57),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z3948⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4061,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1453 u61 61),Z2409,Z3376⟩,⟨(R Z521 u91 91),(R Z1687 u105 105),(R (R Z2695 u84 84) u115 115),Z3656⟩,⟨(R u1 Z798 1),(R u6 Z1925 6),(R u51 Z2811 51),Z3877⟩,⟨(R u70 Z1093 70),(R u108 (R u106 Z2250 106) 108),(R u108 Z3095 108),Z3973⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4109,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1492 32),Z2433,Z3446⟩,⟨(R Z602 u5 5),(R u51 Z1749 51),Z2745,Z3750⟩,⟨Z863,(R u7 Z1973 7),Z2840,(R Z3906 u84 84)⟩,⟨(R u71 Z1152 71),Z2283,Z3211,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2355 u42 42) u48 48),Z3295⟩,⟨⟨(R u1 Z377 1),(R Z4143 u48 48),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1575,(R u121 Z2531 121),Z3564⟩,⟨(R u70 Z661 70),(R u108 Z1836 108),Z2770,Z3817⟩,⟨Z1022,Z2043,Z2903,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4045 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u106 Z2374 106),Z3321⟩,⟨⟨(R u106 Z466 106),Z4165,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u1 Z1647 1),(R (R Z2592 u82 82) u122 122),Z3615⟩,⟨(R u71 Z723 71),Z1889,Z2793,Z3859⟩,⟨(R Z1056 u69 69),(R u106 Z2161 106),(R (R Z3050 u91 91) u115 115),Z3956⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4081,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2414,Z3384⟩,⟨Z528,Z1705,Z2700,Z3690⟩,⟨(R u1 Z806 1),(R u70 Z1941 70),Z2815,Z3882⟩,⟨(R u7 Z1116 7),(R u108 Z2254 108),(R Z3100 u122 122),Z3978⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4124 u48 48),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1497 32),(R u108 Z2467 108),Z3483⟩,⟨Z613,(R u51 Z1763 51),(R Z2751 u125 125),Z3763⟩,⟨(R u27 Z900 27),(R u7 Z1978 7),(R Z2855 u115 115),Z3912⟩,⟨Z1163,(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4029,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1291 u28 28) u58 58),Z2359,Z3302⟩,⟨⟨(R u65 Z399 65),Z4148,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1583 u91 91) u96 96),Z2548,Z3572⟩,⟨(R u70 Z677 70),Z1848,Z2780,Z3826⟩,⟨Z1032,Z2059,Z2909,Z3938⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,Z1417,Z2394,Z3335⟩,⟨Z478,(R u1 Z1656 1),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3621⟩,⟨(R u71 Z732 71),(R Z1900 u69 69),Z2800,Z3863⟩,⟨(R u6 Z1067 6),Z2185,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4086,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1480 u89 89) u125 125),Z2421,Z3390⟩,⟨(R (R Z552 u28 28) u44 44),(R u106 Z1724 106),(R Z2722 u61 61),Z3719⟩,⟨(R u65 Z837 65),(R u70 Z1949 70),Z2820,Z3896⟩,⟨(R u7 Z1124 7),(R u108 (R u106 Z2263 106) 108),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4129,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 (R u27 Z1535 27) 32),(R u57 (R u51 Z2490 51) 57),Z3508⟩,⟨Z622,(R Z1795 u115 115),Z2755,Z3780⟩,⟨(R u51 (R u27 Z907 27) 51),(R u71 Z1997 71),Z2863,Z3920⟩,⟨(R u32 Z1178 32),Z2306,Z3254,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1214 u84 84) u96 96),(R Z2326 u125 125),(R Z3259 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4135,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1543 32),(R u57 (R u51 Z2502 51) 57),Z3519⟩,⟨(R u6 Z638 6),Z1800,Z2761,Z3789⟩,⟨Z952,(R u71 Z2004 71),Z2886,Z3925⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4036 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2365,(R Z3314 u96 96)⟩,⟨⟨Z433,Z4158,Z433,Z433⟩,(R u32 Z1601 32),Z2568,Z3579⟩,⟨(R u7 Z695 7),(R Z1875 u5 5),Z2785,Z3833⟩,⟨Z1041,(R u57 Z2078 57),(R u57 Z2928 57),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4058,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1450 u61 61),Z2401,Z3372⟩,⟨(R u27 Z490 27),(R u65 Z1679 65),Z2685,Z3644⟩,⟨(R Z790 u96 96),(R u6 Z1920 6),(R u51 Z2807 51),Z3874⟩,⟨(R u6 Z1076 6),(R (R Z2195 u44 44) u59 59),(R u108 Z3086 108),Z3970⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4105 u48 48),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1488,Z2429,Z3437⟩,⟨Z590,Z1742,Z2736,Z3743⟩,⟨Z856,(R u7 Z1965 7),Z2834,Z3903⟩,⟨(R u71 Z1139 71),Z2276,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1226 57),Z2337,Z3291⟩,⟨⟨(R u1 Z370 1),Z4139,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1549,(R u121 Z2519 121),Z3546⟩,⟨(R u6 Z648 6),(R (R Z1825 u44 44) u52 52),Z2766,Z3806⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2033 u48 48),Z2896,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4041 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z1336 27),Z2369,Z3318⟩,⟨⟨(R u106 Z457 106),Z4162,(R u106 Z457 106),(R u106 Z457 106)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2588 u122 122),Z3596⟩,⟨(R u7 Z704 7),Z1883,Z2790,Z3841⟩,⟨(R Z1051 u69 69),(R u108 (R u106 Z2154 106) 108),(R u121 Z3026 121),Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4062,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1454 u61 61),Z2410,Z3378⟩,⟨(R Z525 u91 91),Z1693,(R (R Z2696 u84 84) u115 115),Z3661⟩,⟨(R u1 Z800 1),(R u70 Z1935 70),(R u51 Z2812 51),Z3879⟩,⟨(R u70 Z1099 70),(R u108 (R u106 Z2251 106) 108),Z3096,Z3974⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4110,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1493 32),Z2434,Z3469⟩,⟨Z609,(R u51 Z1752 51),(R Z2747 u125 125),Z3752⟩,⟨Z866,(R u7 Z1974 7),Z2841,Z3907⟩,⟨(R u71 Z1153 71),Z2287,Z3231,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4025,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1235 57),(R u106 Z2356 106),Z3296⟩,⟨⟨(R u1 Z382 1),(R Z4144 u48 48),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1576,(R u121 Z2532 121),Z3566⟩,⟨(R u70 Z664 70),Z1837,Z2771,Z3818⟩,⟨(R Z1025 u5 5),Z2045,Z2906,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2379,Z3328⟩,⟨⟨Z468,Z4166,Z468,Z468⟩,(R u1 Z1649 1),(R (R Z2593 u82 82) u122 122),Z3616⟩,⟨(R u71 Z726 71),Z1890,Z2794,Z3860⟩,⟨Z1057,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3052,Z3959⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4082 u48 48),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2416,Z3385⟩,⟨Z538,(R Z1715 u42 42),Z2704,Z3696⟩,⟨Z814,(R u70 Z1944 70),(R u51 Z2817 51),Z3883⟩,⟨(R u7 Z1118 7),(R u108 (R u106 Z2260 106) 108),Z3158,Z3980⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4125,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1499,(R u108 Z2473 108),Z3488⟩,⟨Z616,Z1768,(R Z2752 u125 125),Z3775⟩,⟨(R u51 Z902 51),(R u71 Z1988 71),(R Z2857 u115 115),Z3915⟩,⟨(R u32 Z1172 32),(R Z2301 u61 61),Z3243,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4030,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1292 u28 28) u58 58),(R u106 Z2360 106),Z3304⟩,⟨⟨(R u65 Z405 65),Z4149,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1584 u96 96),(R (R Z2562 u52 52) u58 58),Z3574⟩,⟨(R Z682 u94 94),Z1852,Z2781,Z3827⟩,⟨Z1034,Z2060,Z2910,Z3940⟩⟩,⟨⟨⟨Z163,Z4053,Z163,Z163⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2395,Z3337⟩,⟨(R u27 Z480 27),Z1661,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3632⟩,⟨(R u32 Z745 32),(R Z1901 u69 69),Z2801,Z3864⟩,⟨(R u6 Z1069 6),Z2188,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4087,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1482 32),Z2422,Z3412⟩,⟨(R u108 Z560 108),(R u106 Z1727 106),(R Z2725 u61 61),Z3721⟩,⟨(R (R Z840 u82 82) u89 89),(R u70 Z1950 70),Z2821,Z3897⟩,⟨(R u7 Z1126 7),(R u108 (R u106 Z2264 106) 108),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4130,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1538 32),(R u57 Z2493 57),Z3509⟩,⟨Z625,(R Z1796 u115 115),Z2756,Z3783⟩,⟨(R u51 Z911 51),(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64),Z3921⟩,⟨(R u32 Z1181 32),Z2311,Z3255,Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)

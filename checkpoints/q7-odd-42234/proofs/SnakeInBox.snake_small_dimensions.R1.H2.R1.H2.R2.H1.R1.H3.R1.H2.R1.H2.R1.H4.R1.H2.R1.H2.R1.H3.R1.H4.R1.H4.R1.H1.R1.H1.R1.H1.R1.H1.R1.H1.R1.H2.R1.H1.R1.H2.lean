import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 25233924152) (lf 548883) (lf 548883)) (node (lf 10920724719606218129416) (lf 105563317338136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6644359235) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 12986944728738600517712)) (node (node (lf 6241394717) (lf 3408183) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 5436465223) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3277149) (lf 2885984291) (lf 2885984291)) (lf 12953559197) (lf 12544200349672429617172) (lf 139104127590605))) (node (node (node (lf 368669) (lf 1794235) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 11953868503918762827842) (lf 123709890977997)) (node (node (lf 819742003801809042) (lf 3211543) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62125695672361) (lf 119861129461846) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 1153045214564843680)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (lf 12416639145) (lf 14966972615) (lf 9150666052579048063176)) (node (node (lf 1315106069726666786) (lf 3359079) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 11732412989545260630046) (lf 12617996332616565440534) (lf 13503521126143398363182))) (node (node (node (lf 3422724115) (lf 141304224751841) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (lf 1026937276964839618) (lf 8265136760400524181660)) (node (node (lf 101715631349909) (lf 3244321) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564863656) (lf 126458870415456) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 129206509478091) (lf 1603340847750594596)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 114912858317001) (lf 1941613)) (node (node (lf 56628003282983) (lf 3441009) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779568160) (lf 66526426882073) (lf 62129856716849))) (node (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 1523770) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 3522857) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 1884262) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 1612349146651181094)) (node (node (lf 10625756950164884652056) (lf 3375445) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026797) (lf 6107603027) (lf 68726792429613)) (node (node (lf 127005875298467) (lf 3473785) (lf 127005875298467) (lf 127005875298467)) (lf 141300197695665) (lf 52232909905947) (lf 141303419347153)))) (node (node (node (node (lf 1597587) (lf 141303956185273) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 119856968712216) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 10256777031044749778962) (lf 3326221) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 12101460469257547055112) (lf 12986944727638820388896)) (node (node (lf 85837127663781805736280084) (lf 3522871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558569) (lf 6375989323) (lf 136904835915945)) (node (node (lf 6644097059) (lf 3408225) (lf 6644097059) (lf 6644097059)) (lf 16980091053) (lf 14295793812) (lf 8855504637150434525356))) (node (node (node (lf 1679517) (lf 208915598770268) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 1253401) (lf 3408153) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 131955757547606) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1044949476249747592) (lf 6778806339)) (node (node (lf 6375612447) (lf 3522881) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 11611185315) (lf 3539303) (lf 11611185315) (lf 11611185315)) (lf 106115691372719) (lf 14430027926) (lf 132507192090799))) (node (node (node (lf 3422773267) (lf 141304224555201) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 1490998) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 9298167940976408625308)) (node (node (lf 828746454143238280) (lf 3178789) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 132505178595529) (lf 62129722712109)) (node (node (lf 56628540203047) (lf 3539313) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421873) (lf 66526426865737) (lf 1657386792661942320))) (node (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 119859653066816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 1917034) (lf 34638307581975) (lf 34638307581975)) (lf 14027432139) (lf 131407277777063)) (node (node (lf 123705863954585) (lf 3490133) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 5839151171) (lf 132507057873101)) (node (node (lf 1035927981531660455) (lf 3219847) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9445602264933595545776) (lf 12765561280206010400794) (lf 9445818464107210014928)))) (node (node (node (node (lf 40134926082057) (lf 16712007864) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 68725987057749)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 14832345243) (lf 3440955) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 7449862223) (lf 132506789388457)) (node (node (lf 11476983971) (lf 3514795) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 48934106587207) (lf 62129856929895))) (node (node (node (lf 148439304618014) (lf 1711436585126035516) (lf 148439304618014) (lf 148439304618014)) (node (lf 102815948431523) (lf 1376296) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 84628054252196339615170568) (lf 3522841) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607919) (lf 123159932829786) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 6913024035)) (node (node (lf 6375596055) (lf 3490115) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 62128917192783) (lf 61030211084363)) (node (node (lf 15369314469) (lf 3342701) (lf 15369314469) (lf 15369314469)) (lf 864796144299327662) (lf 48934106603593) (lf 131407411994799))) (node (node (node (lf 10403111059) (lf 141303419248833) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 117660227125306) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 53332690034719)) (node (node (lf 32437673631771) (lf 3326245) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090965) (lf 131956697071716) (lf 12685090965) (lf 12685090965)) (lf 1053962173398221003) (lf 129757943210148)) (node (node (lf 35736342749209) (lf 3539273) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 132506252353741) (lf 68726792478797)) (node (node (lf 96218610196643) (lf 3473779) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 53332287234073) (lf 132507192107185))) (node (node (node (lf 14295441557) (lf 3482023) (lf 14295441557) (lf 14295441557)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (lf 963883583378350274) (lf 1008928926708908190)) (node (node (lf 981886983952629915) (lf 3440943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835849238) (lf 138555109113976) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 130857454854310)) (node (node (lf 123708011454621) (lf 3424599) (lf 123708011454621) (lf 123708011454621)) (lf 11658900736126696652828) (lf 1744981) (lf 130307900350637)) (node (node (lf 22542605918217) (lf 3441021) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 14832853147) (lf 9445818464106941382832)))) (node (node (node (node (lf 110512261243017) (lf 2072795) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 1153045214564942032)) (node (node (lf 12684861589) (lf 3277119) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 16040730831) (lf 136905372803273)) (node (node (lf 55528088969251) (lf 3424613) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211743) (lf 103366625961301253300994070) (lf 62129856897071))) (node (node (node (lf 13825851550) (lf 16980484285) (lf 13825851550) (lf 13825851550)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 84122774184073) (lf 3440927) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 136354072559706) (lf 132504104607913) (lf 132504104607913)) (lf 12175328513094859710530) (lf 59930162520133)) (node (node (lf 10805829783) (lf 3293509) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 62128917192777) (lf 13355938164705535475754)) (node (node (lf 25841275035683) (lf 3309935) (lf 25841275035683) (lf 25841275035683)) (lf 1581121) (lf 66526963769431) (lf 1080995317645164718))) (node (node (node (lf 46731190509587) (lf 1157563658807279808) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 12027736546106405347394) (lf 52232909938719)) (node (node (lf 50031738707987) (lf 3408169) (lf 50031738707987) (lf 50031738707987)) (node (lf 12617973908) (lf 128658296356966) (lf 12617973908) (lf 12617973908)) (lf 5167996997) (lf 1892455)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (lf 11584825526706189451290) (lf 1080987069898670284) (lf 62129722662957)) (node (node (lf 127005338443943) (lf 3375481) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 52233044189267) (lf 132507191877809))) (node (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 53332690051161)) (node (node (lf 4093878299) (lf 3309873) (lf 4093878299) (lf 4093878299)) (lf 101717107859607) (lf 15906480325) (lf 132506789404901)) (node (node (lf 1008911880453079196) (lf 3359067) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12685107373) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 26940786647049) (lf 3383707) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 999920078253801626) (lf 679987))))) (node (node (node (node (node (lf 548899) (lf 206716306915384) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 109961363914776) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 48933703852101) (lf 12986944728738600517664)) (node (node (lf 4093878293) (lf 3424567) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 6376005711) (lf 132506789404873)) (node (node (lf 3422855203) (lf 3162463) (lf 3422855203) (lf 3422855203)) (lf 16980123837) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 630829) (lf 138554170359994) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 117659019165736) (lf 58827831877675) (lf 58827831877675)) (lf 11953940561512800755778) (lf 139103322218715)) (node (node (lf 963857191877664914) (lf 3227927) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446957) (lf 123159664394326) (lf 62126769446957) (lf 62126769446957)) (lf 936859236700815496) (lf 1153045214430625952)) (node (node (lf 2214846491) (lf 3440961) (lf 2214846491) (lf 2214846491)) (lf 12416639129) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 95119098552483) (lf 3408231) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 122609976533143) (lf 13503516619794991923246))) (node (node (node (lf 1812127763) (lf 141304224751809) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 131953610063926) (lf 3288703019) (lf 3288703019)) (lf 1026937276964864197) (lf 9298167940976811344028)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 14966579355) (lf 3293511) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 123709085573325) (lf 62129722712165)) (node (node (lf 56628540153895) (lf 3457393) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 53332287332425) (lf 62129722499121))) (node (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 12684992677) (lf 109964048269376) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772796967) (lf 131957099724906) (lf 31339772796967) (lf 31339772796967)) (lf 6241755205) (lf 1612345298024710182)) (node (node (lf 10625756967207516225564) (lf 3391829) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738222026781) (lf 5704933443) (lf 110016382146554406048989228)) (node (node (lf 127005875364007) (lf 3506553) (lf 127005875364007) (lf 127005875364007)) (lf 141300197695649) (lf 12765570287955625001034) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 17181909224) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (lf 111063963566275) (lf 68725718605901)) (node (node (lf 10256777044239291965458) (lf 3162383) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819226795) (lf 1638472) (lf 12819226795) (lf 12819226795)) (lf 12101460473106039095304) (lf 141302345490653)) (node (node (lf 10805813403) (lf 3211577) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 7449731147) (lf 128108608430249)) (node (node (lf 87650737709102135901454371) (lf 3440993) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091037) (lf 120960574849172) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 208915598770236) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 128654135607336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 13745439023113) (lf 3424537) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333678124) (lf 136353804124246) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1044949476249731208) (lf 6778806307)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (lf 136902151184567) (lf 53331750412365) (lf 9150666052578913616040)) (node (node (lf 15369281699) (lf 3359083) (lf 15369281699) (lf 15369281699)) (lf 106115691372703) (lf 122060220711062) (lf 132507192058063))) (node (node (node (lf 82814444134824463330082835) (lf 141303956250849) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 105565599039546) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 1826911)) (node (node (lf 828750302635278472) (lf 3195173) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840787) (lf 1835104) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 1318945) (lf 3424585) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 132506252353743) (lf 68726792478821)) (node (node (lf 10846928735012546469922) (lf 3359091) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115691421857) (lf 48933972287513) (lf 1657386792527724592))) (node (node (node (lf 14295408787) (lf 3350935) (lf 14295408787) (lf 14295408787)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 120407194820755) (lf 3457325) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947558) (lf 136355548954736) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980293) (lf 128108608413863)) (node (node (lf 123708011454623) (lf 3539285) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 5839151123) (lf 132507057873069)) (node (node (lf 1035927981531652258) (lf 3375485) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9445602264933595545760) (lf 12765570287405265141786) (lf 9445818464107210014896)))) (node (node (node (node (lf 145138219417609) (lf 140754200363192) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 100615985504407) (lf 3293455) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 141302345474257)) (node (node (lf 10805813397) (lf 3522875) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 14027448523) (lf 136904835899593)) (node (node (lf 93469629776035) (lf 3539297) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 47834326425623) (lf 62129856929871))) (node (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 102266795671606) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 139103322218709)) (node (node (lf 84628054252200188107210760) (lf 3162395) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751766697) (lf 125358956118106) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 7181459523)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (lf 12953526441) (lf 53331750395977) (lf 59930565173323)) (node (node (lf 15369347237) (lf 3211631) (lf 15369347237) (lf 15369347237)) (lf 864796144299327646) (lf 66526426882133) (lf 1080995317913796814))) (node (node (node (lf 84672462880915) (lf 1157563659344281824) (lf 84672462880915) (lf 84672462880915)) (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 50029859676187) (lf 3211559) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416491669) (lf 136354743648356) (lf 12416491669) (lf 12416491669)) (lf 1053962173398212802) (lf 127558718357668)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051498) (lf 132506252353737) (lf 68726792478765)) (node (node (lf 100616656707747) (lf 3506547) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 66526963769369) (lf 141303419363561))) (node (node (node (lf 14295474325) (lf 3514795) (lf 14295474325) (lf 14295474325)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (lf 1035941177416278210) (lf 1008928926440472734)) (node (node (lf 981886983818403986) (lf 3178801) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579116744491030) (lf 2031736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 123708011454617) (lf 3473751) (lf 123708011454617) (lf 123708011454617)) (lf 12953559227) (lf 48933972369477) (lf 139104127639757)) (node (node (lf 31339370061863) (lf 3473789) (lf 31339370061863) (lf 31339370061863)) (lf 1597507) (lf 14967070923) (lf 9445818463007429755056)))) (node (node (node (node (lf 11275534473) (lf 2072763) (lf 11275534473) (lf 11275534473)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3227925) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (lf 114912455598217) (lf 1013431976714698912)) (node (node (lf 14832345237) (lf 3326271) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 13893198023) (lf 136905372803241)) (node (node (lf 55528357404707) (lf 3457381) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148527) (lf 12617996333166656897046) (lf 61030076833871))) (node (node (node (lf 1204243) (lf 141304224522429) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954875284611965122) (lf 139103053717709)) (node (node (lf 88520954929289) (lf 3490079) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 138553095848026) (lf 864788446912544936) (lf 864788446912544936)) (lf 12175328519692063703115) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 12396644407632502292552) (lf 13355929156955920744490)) (node (node (lf 30239321546787) (lf 3342703) (lf 30239321546787) (lf 30239321546787)) (lf 35738356260913) (lf 53332287348761) (lf 1076488969238724782))) (node (node (node (lf 46731190542357) (lf 1157561459784024256) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 12027736550504854511682) (lf 12913153249393756454942)) (node (node (lf 10404224882845128286226) (lf 3424553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12349374612) (lf 131956831289446) (lf 12349374612) (lf 12349374612)) (lf 6241755211) (lf 61029808365639)) (node (node (lf 53330676293661) (lf 3211601) (lf 53330676293661) (lf 53330676293661)) (lf 12819325083) (lf 1080987069898670280) (lf 68727060930637)) (node (node (lf 127005875314855) (lf 3408249) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728433) (lf 52233044189259) (lf 141303419347177))) (node (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 48933166964805) (lf 53332690018385)) (node (node (lf 6241361947) (lf 3162419) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 15906611405) (lf 136904835916005)) (node (node (lf 1008911880453079192) (lf 3391835) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 12685107357) (lf 12544200349672429731908) (lf 132507057823917)) (node (node (lf 10920724719606218145828) (lf 92369177608216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644342851) (lf 1810525) (lf 203416228479026))))) (node (node (node (node (node (lf 141841429446674) (lf 206716306915384) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 116558433779736) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 12986944728738600452128)) (node (node (lf 6241361941) (lf 3473719) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 7449747535) (lf 132506789404841)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 14765695172) (lf 9298240007368016167116))) (node (node (node (lf 147339658756124) (lf 2072701) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831894059) (lf 119858042454056) (lf 58827831894059) (lf 58827831894059)) (lf 11953940565911115702338) (lf 123709890977949)) (node (node (lf 963870386419859607) (lf 3277079) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62126769446953) (lf 125358687682646) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 6913040483)) (node (node (lf 2214846487) (lf 3473729) (lf 2214846487) (lf 2214846487)) (lf 16711622839) (lf 16040845519) (lf 8855486620552901755048)) (node (node (lf 11342749859) (lf 3424615) (lf 11342749859) (lf 11342749859)) (lf 106115691405487) (lf 14899929286) (lf 132507192090855))) (node (node (node (lf 3422740499) (lf 141304224686305) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 136351656640566) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 720660063086346376) (lf 3359011) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405347) (lf 131956428636256) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 1603340847750348836)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 132505178595533) (lf 68727060930667)) (node (node (lf 56628003266595) (lf 3482023) (lf 56628003266595) (lf 56628003266595)) (lf 11806208974138999439392) (lf 66526963769429) (lf 1657386792662171728))) (node (node (node (lf 117108257235091) (lf 3227907) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772698647) (lf 136355146301546) (lf 31339772698647) (lf 31339772698647)) (lf 7315497029) (lf 1612349146650951718)) (node (node (lf 123705863954589) (lf 3424597) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 5704933395) (lf 132507057873125)) (node (node (lf 819750800968704162) (lf 3539321) (lf 819750800968704162) (lf 819750800968704162)) (lf 141300197630113) (lf 12765570287955625000986) (lf 141303419314385)))) (node (node (node (node (lf 13020446866) (lf 140754200363192) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 68725718605853)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 12101460473106039078920) (lf 141302345490641)) (node (node (lf 10537361557) (lf 3359035) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 6375989319) (lf 136905372803301)) (node (node (lf 11208532131) (lf 3473761) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 120960574849172) (lf 9298226494919463764140))) (node (node (node (lf 13691617436) (lf 208915598639164) (lf 13691617436) (lf 13691617436)) (node (lf 96218878664867) (lf 136350717116456) (lf 96218878664867) (lf 96218878664867)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 18143619751945) (lf 3473689) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 138552827412566) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 7181492323)) (node (node (lf 6375596059) (lf 3424579) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 53331750412361) (lf 1925227)) (node (node (lf 11611218085) (lf 3391851) (lf 11611218085) (lf 11611218085)) (lf 105015911309487) (lf 122060220711062) (lf 132507192058031))) (node (node (node (lf 10134659219) (lf 141303956250817) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 109963645616186) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 53332690034775)) (node (node (lf 828750302635262088) (lf 3227941) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11289668611578869858322) (lf 126459138850916) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 35736342749213) (lf 3457353) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399003) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 10847144907794660253730) (lf 3391859) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 141300197744829) (lf 66526426865689) (lf 141303419363565))) (node (node (node (lf 10537345173) (lf 3416479) (lf 10537345173) (lf 10537345173)) (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 1008928926708973774)) (node (node (lf 837756402579759250) (lf 3506477) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947542) (lf 138554572243056) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 106113677893785) (lf 3359063) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 6107586627) (lf 139104127639781)) (node (node (lf 1384489) (lf 3391869) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 14967087323) (lf 8892402629997261095088)))) (node (node (node (node (lf 145140366901257) (lf 140754200363192) (lf 145140366901257) (lf 145140366901257)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 68725987057741)) (node (node (lf 118208171548823) (lf 3326223) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 14027448519) (lf 136904835899561)) (node (node (lf 1351717) (lf 3375461) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 52232641372183) (lf 62129856929839))) (node (node (node (lf 1695903) (lf 17249050845) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 105565330604086) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 84628054252200188107194376) (lf 3277083) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 128657491050586) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 7181459491)) (node (node (lf 86441664369572614550798358) (lf 3195205) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953526425) (lf 62127843418185) (lf 59930565173291)) (node (node (lf 1026915284316102818) (lf 3244399) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864796144299262110) (lf 48934106603545) (lf 1080995317913796782))) (node (node (node (lf 1220629) (lf 1157563659344281792) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 50031738724379) (lf 3227943) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684927125) (lf 138553766936676) (lf 12684927125) (lf 12684927125)) (lf 1679437) (lf 129757741613220)) (node (node (lf 53330676293663) (lf 3195211) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051482) (lf 1008921229322191048) (lf 68727060930661)) (node (node (lf 127004935774371) (lf 3539315) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 66526426767385) (lf 132507192074417))) (node (node (node (lf 954848893111279762) (lf 3547567) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 138551351017536) (lf 3154468903) (lf 3154468903)) (lf 1035945575865442498) (lf 1004422578034032798)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 2064508) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 127558852591782)) (node (node (lf 864779649745649816) (lf 3490135) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187757) (lf 51132995625029) (lf 139104127639725)) (node (node (lf 26940786663433) (lf 3506557) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 14967070875) (lf 811091)))) (node (node (node (node (lf 13423018121) (lf 1925339) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 118209782145171) (lf 3277077) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 1153045214564941984)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (lf 11511056563710617518104) (lf 14966972619) (lf 132506789159081)) (node (node (lf 55528357437477) (lf 3506533) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 12617969311018801217558) (lf 61030076833839))) (node (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026932878649893058) (lf 139103053717661)) (node (node (lf 101715631349911) (lf 3178785) (lf 101715631349911) (lf 101715631349911)) (node (lf 1080961229026328744) (lf 1785946) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 113813212455107) (lf 59930162274341)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (lf 16711622809) (lf 12396716465226540220488) (lf 131407411765419)) (node (node (lf 56627600613411) (lf 3375473) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 66526426882121) (lf 1974385))) (node (node (node (lf 1243008891927830546) (lf 3162371) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 12913148743045081579550)) (node (node (lf 10404368998033204142098) (lf 3457321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12617810068) (lf 136354877866086) (lf 12617810068) (lf 12617810068)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 53330676293657) (lf 3244369) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 1080987069898653896) (lf 68727060930605)) (node (node (lf 100617059360931) (lf 3424633) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728417) (lf 51133398278219) (lf 132507057856721))) (node (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 2214830101) (lf 3227955) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (lf 16980091067) (lf 12544200349672429731860) (lf 139104396091597)) (node (node (lf 10920724715757726105608) (lf 100065759117336) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 53332555817045) (lf 2039929))))) (node (node (node (node (node (lf 1335443) (lf 206716306915384) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 117657945423896) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 10256632915856673923090) (lf 3293453) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (lf 12101460473106039095364) (lf 12986944728738332016672)) (node (node (lf 6241624093) (lf 3506487) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 5302214727) (lf 136904835915977)) (node (node (lf 3422871587) (lf 3375457) (lf 3422871587) (lf 3422871587)) (lf 139101174472861) (lf 14765695124) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 123156577386536) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 963870386419851410) (lf 3375385) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11215908654132681343016) (lf 128657222615126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1044945627757707400) (lf 7181475939)) (node (node (lf 4228128799) (lf 3506497) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 8781650092566125297862) (lf 9150634525732254580904)) (node (node (lf 125905424130211) (lf 3457383) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 14899929238) (lf 132507192090831))) (node (node (node (lf 5570224147) (lf 141304224686273) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 828750302635278484) (lf 3457315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 123709085573321) (lf 62129722712141)) (node (node (lf 56628540137507) (lf 3506545) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421881) (lf 53332287332377) (lf 1657386792662171696))) (node (node (node (lf 10537312403) (lf 3260675) (lf 10537312403) (lf 10537312403)) (node (lf 15906349229) (lf 117660629778496) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 3260715) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 138554169589866) (lf 30239992635415) (lf 30239992635415)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 106113677910169) (lf 3473749) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 6107619411) (lf 139104396091627)) (node (node (lf 1035923583082487970) (lf 3187075) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7121298999747529801888) (lf 12765570287955624935450) (lf 132506789224625)))) (node (node (node (node (lf 1122313) (lf 17181909176) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 128653061865496) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 53332555767885)) (node (node (lf 100615582834835) (lf 3244303) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3391803) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 7449731143) (lf 132506789388489)) (node (node (lf 11476967587) (lf 3490145) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 1761367) (lf 1957999))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 84628054252200188107210772) (lf 3490073) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 1753174) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 6913024067)) (node (node (lf 4228112407) (lf 3457347) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 62127843434569) (lf 61030211084387)) (node (node (lf 125905692598437) (lf 3457387) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 53332287348821) (lf 131407411994831))) (node (node (node (lf 10403094675) (lf 141303956119745) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 53332690034767)) (node (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (node (lf 12685090981) (lf 128658162139236) (lf 12685090981) (lf 12685090981)) (lf 1053955576194228418) (lf 129757943210180)) (node (node (lf 53328528793629) (lf 3490121) (lf 53328528793629) (lf 53328528793629)) (lf 33539064487979) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 10847144912193109418018) (lf 3424627) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691389105) (lf 66526963769417) (lf 132507192107217))) (node (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 1008928926708973726)) (node (node (lf 981871590655615122) (lf 3522861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437233557518980268054) (lf 1966192) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 130857454854342)) (node (node (lf 123705863938201) (lf 3408215) (lf 123705863938201) (lf 123705863938201)) (lf 11658630518499585654812) (lf 6107586579) (lf 130307900350669)) (node (node (lf 26940786663461) (lf 3416479) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 14832853195) (lf 9445818464107209818288)))) (node (node (node (node (lf 145140367032329) (lf 2072811) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118009301034123428) (lf 1245208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 118209782161559) (lf 3391763) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 128106595147913) (lf 141302345474209)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 14966989007) (lf 128108474212521)) (node (node (lf 24741763391523) (lf 3391845) (lf 24741763391523) (lf 24741763391523)) (lf 35738356211759) (lf 12617996333166656897094) (lf 62129856897103))) (node (node (node (lf 1695919) (lf 17249050813) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 88520954929301) (lf 3490077) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 10805829787) (lf 3227973) (lf 10805829787) (lf 10805829787)) (lf 16711688377) (lf 62128917192781) (lf 13355938164705535475786)) (node (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 53332287348809) (lf 1080995317913600174))) (node (node (node (lf 46730922074131) (lf 1157563659344150720) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 12027664488512367419458) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3375401) (lf 50031738740763) (lf 50031738740763)) (node (lf 12617973924) (lf 1867876) (lf 12617973924) (lf 12617973924)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455803985946) (lf 1080978823360118984) (lf 62129722662989)) (node (node (lf 100617059377319) (lf 3252619) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 1794139) (lf 141303419363505))) (node (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 1572928) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 1843297)) (node (node (lf 1946378261) (lf 3244337) (lf 1946378261) (lf 1946378261)) (lf 105015777091735) (lf 14832738501) (lf 130857387475110)) (node (node (lf 1008894837821505688) (lf 3539287) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187741) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 31339370061861) (lf 3539325) (lf 31339370061861) (lf 31339370061861)) (lf 5033730115) (lf 14698504347) (lf 811059)))) (node (node (node (node (lf 13423149193) (lf 1925307) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034107016) (lf 109962437656616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 123709890978005)) (node (node (lf 118209782210711) (lf 3326229) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 1736788) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 9445746397716005126304)) (node (node (lf 8117414157133615939732) (lf 3375425) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526455) (lf 16040714443) (lf 136904835670185)) (node (node (lf 1315075283132653602) (lf 3539301) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 11732417495893935570990) (lf 12617996333166656798742) (lf 13503521126143666798638))) (node (node (node (lf 1812111379) (lf 141304224751857) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276696404162) (lf 9298167940976811344076)) (node (node (lf 88520954912905) (lf 3211553) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880044) (lf 125359358771296) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 120410416455883) (lf 1603340847750594628)) (node (node (lf 10671579287) (lf 3211591) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 12396716473473078771788) (lf 1071986469458493610)) (node (node (lf 30239724216359) (lf 3408241) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779568176) (lf 48934106505241) (lf 62129856946257))) (node (node (node (lf 1243039678521843730) (lf 3187075) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 87421711769747) (lf 3506473) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442385556) (lf 138553901154406) (lf 103366442385556) (lf 103366442385556)) (lf 6241787981) (lf 1612349146651181126)) (node (node (lf 10625612834976808796184) (lf 3342673) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 5839167571) (lf 68726792429645)) (node (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 51133398278171) (lf 132507057856689))) (node (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122169894) (lf 123158724870216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48933703852103) (lf 53332555735073)) (node (node (lf 4093911069) (lf 3359031) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 5436465227) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3490139) (lf 2617548835) (lf 2617548835)) (lf 12953559213) (lf 12544182333624451366932) (lf 139104396091565)) (node (node (lf 10920724719606218145800) (lf 102264782405656) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 53332555817037) (lf 25233924184))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27743ff4ce588ce1c1c2544ce38b8a1ffa670c5c719bf05743414cdd83861b8266dc5c319b314e43404b9f83861fec3708b9f1399240e4ef890299af277c4d24cd5812e0ca40654cd398d62012668c0970195333e2e68319100521ce64f8873138d3336222896c999725d44c88906999325bc4f789cc998f0c645eec15d10061a0c4eecbdd13b933161af882c96472c8c6584cc38386330615281fe997f0c6c4024cbd9826276265dc0810b3532e615287c6996f10742bd4cb58abe15ea619cc3316a132ce19d880c9963157c2be4caf82a61a1a656cc330d8132ae59986c096131fec58488049953078437b492983c21bd243ac8751251329e5f4882e994b0b0c1764b0b96162662651c32505ad328629c87c4993f14e43e54c9d889e1b8a64dc31f07e1326620d86be992f15a442e4c9581020e441764c938bf610342c54c9183861b8a647c5630aca2c72646cb1705d9322e353874d083e1afa644c701107e203247fc8ff13f2229a643c74b1055321616187fa99071a9c640c7430d7d31fe00288d310c327a44304c7d82b62236446803098f702042ce4c79849a091c1e24c7782aa0e641e14877934221dc4ec87fe98eb1c2c377487f90fe0092639cc69105931c63a28b0d961a2772637c41d0d7d217e5c486be90bb217c42e4c6d889e165a635c9e3171e15f2634c9f110df21bc4ee880298cf20a4436c86d13d9319635f8b0d1331318e20e8c618d7e266c2bd4c5f8446089c2f285e301aa036462ec4b5095e2c724a9c9e712a5316e20384eb0881316617c82da98af18f45e84b9383b608721c3c3871725315627a84f10d9d314e3d681df0de1314619382fc984711bc6114c4f89f600b431c878c989b038c2fc4c4b89ee10ea624c09f0071311e005846d188b1bbc621c6f50f5a0792620c4f7088130fe00880b48c5f04e40a283ec8c5b18bc3164c3d867e05cc0654c3b87060b6261cc4650ddd30de332869896731eb459c4c3585720fa2619cb330ffd30c6132802c90db21b4617c9db0ffd30b60d28c2b83a2086a614cbc70ffd25364e2894c984f1994612c4630b55308e3d586ee98431d043674c1f8d22032a60ecb8713b5306e131802c983306dc3784c17867a203a60ac1b7060125b643b896d0b2d25c64ef897096472c8c2cb4c1393f225b2608c26305b5303e1528200981b2d544ca4919912226dc48c4c0b83621c443684c098d5a301e22786de980b06c438887650da12e661998b989307279c4c14c0386e60b5a44ac33305720f9a435c03110d62252600c5390d0d2ffe2b3864d0bc92ff65e9848c92c7258c4f7898897f72f744a54bf9880a11ca5fbc32510212fd63bc802c97e707f4470c87511c1236e4ef88da97e3052414783b497df2e245a84bed886e1b3a5f5c77d0fe52f463be8bd097d32c2c4b24be78d4a1b8a5f2c3a305fd2f8e0ed86f097c3119c3774bdf851e00e25eec86f131525a64b4882d10e627d25edc70110152f66192880e97af0cdc4074bd58cbe169a5e9c949132f27bc4cb4bd18efe00b246bcb1511ad2f3e4f188af932222ba5e6c71910152f2e2198584923f23fc4fc891e979320045e3c86f13b922ce4f388b2978b27744ef892297871c7c5c24bc18eaa2d3a5dfc4bd08152ef61c1831f07d52eee15c83ee97730b5436a4bb793c2269c3704bb5887200b25d9c32505fd23761b2882c90e321c446e4bb1885a16125d7c78300592eb61a0880c9757063c11d4ba9905a2e9e4ed8ba593de27b25d1c84f10152e8619b880c973f21b44d14b9d863e0bfa5afcb5f03f92e6e33585ac97330ae41f84b9792c621b45cac9db10052e4e1c2802c97230c841804b8f90e625a25c6c843101d2e2e420880e971315fc4cdc99b138a259a5c3c9ef12c52e1619d881097071b7c5c0cb5513b12dfe599880496fb27744ef89c096f718044164b79889a1b7a5bbc94d138a278246ac9d711a92dd6195880c921b21dc4864b7388ce16a25afcb5f11b92dc64a788de96df1bec405494f90e6253a5b6c4550b2e144436f4b6b866e21344064b6988ce1bd25b3c03108b62d96447894193ae25025b1c6ad0ff52d862b3865708aa165a5afc87116bb27844024b5b864a0c025acc84b10152d5e22a86ad0f361b7a473c8b5136e239a5aac9f913412d4e27b802c96a310743614b4f8d4a1b025a6c2dd16970e045a4c37f00592d1e2b087fa968b09b41144b4392a6279c4994b418da61b4427c877b00592cfe36986d109f210ea59ec52316692cee35387430e712ce63d58038966f1a9c3a58736935727e44d54b35852600e2599c99713de276a598c905134f27144d34b2f838e0724588cb1100092cb602a857c965721c44cd4b2981020bb2593c1c305d52c8e591896c964b21b44b1857c964721dc4b0462d8c5a00b2590c4ef005922364468881804a218e4318880963f1e44370485d90ba001258ec005004a21744f3887e963700144ac89e710b92c661758b1793b22c564fc88fe8eeb222c4f389588ee71dd43b9802c9627119c2d24b11806221844f4888c961f22340184b0d90522c2e43789f09613272c4fc89d8960f11143714b05812e16a2581c1db0de92c06038858895ff28d457ec31714312bee57d8aa30b9e29ea57dc5b90b7a29fa57ccaa50b722afa57bcaf715f22a342dc8a9095f317142d98aa295ef2a6c55585af158d) (ReplayFast.packedGroup 6 0x3796290847493f327e46e8cae90e962b5a6aacae915de2b8467ec7910e6d27e657489e715ad27be56c874b0d7d27a65748ad714ee0d9464349e78d4e1afa4e7c9cf15c61d2c56849df8a720044245466f95ae28c45708cfd149119b633685250ce200cc0a387b90dce16a2336c66f006a19b24ebc147014527564ea89d70b9e175450549d794fe174c50149d5958e284c2e88a8693a710cc25149b78852128a4c8c9b7132127464e88a19061627ea4e8c315061227f24e7c7450eaa2b3a4dbc9b71546170450549cb8b12046c2c249c5813a0bfa4dbc5b90ba6281a4bfc00712fd26465638aab0b76284a4c2c02901d9164e2c982ee92ff01ac4bdc2db05b2098c0da49798e0e20424bac39106120efa4aac15d062a0f124a1c2c307220c240e182eb123e0efa498c19d169d24761408dd0804b24740124005923a001248dc91d1235234648e88d0913f247444f4031930a00c2497c985128522164db888490d326dc4344867936e219a45bc9d7116d21964eb8864919b275c46648a393ae228a44dc9d7113521f64eb887c925b27a44aa48e593d22392465c9e911950b364f382cc91c7279c47148eb93be23aa45dc9df117524ae4f78d54809727bc025491393de25ea487c9ef121d231e4fc88c6912327e444848fd93f225e2129c92b04a523ee4958912916324ac45848b9932222e209ac991026904264c8810891e326444bf48ef932225d2201c9c50805224e4e28892831727140c547fb93aa1fea476c9d30ff523ae4e787fa918f272c3fd48c593a21fea201c92f080522ee4968402917324c420142cd91f60b3245bc8fd059909fe478827e84a723bc129489791da094a449c8eb04a5062e463818a912323140c54135917604d2444c8b90269042645b81088097225c0254031912600c2442c8910061009644480249107220c0124869910a0092002c8690009219e433800490cb21940024de389f600b26f0c6a7168d34fe3aa8d3e981b1a946064d658d4a35926efc7911811204e1a28812975b1c545d64d61865235826eec7131021376e19b8c029b430ccc6d04b4584862d126a8c4eb1aa137666af8abc9baf1c544084dd58b8232ea6e9c7f7058a067c3604dd184aa0afa6e7c46f0ded2d8e0b986a2939b27bc4e68b629b9b149428b87f09b971fac28c87f29b93006425449af938a26ba6e3c467094137164f688029b8700640664dc1836e111437a4dbf835e00b24d6c9ef135927b64f689da9b7b159c5464dbb8ed21dac016488b911600c26dcc48b091a0fd4212427d84fa09ec1754db7809e0b62443c025130a221a6dac5670b2d36ce3fa86be81d303a40064db18e8a20aa6d7c601151d36b63f584f50fe1246648c803090c321840024939930a24e247ac2a710c7009443188f4926f275c49b4dab84e209bc175493593d224d26cec1951b3936a600c80ca9b4f180441449ed93de27b44154da5838e1ac437048138e3e204a3bac7750061368e20686c29b4306c46014d9f86be0fa26cec1b70429366e09b810b02ed363e6c786de9b33103429484a29b2f1c544064cf98eaa362a4d0ccf91341365623485a49b2713242054d918ace2a3a6c7c7f50b39363642885530fe1362e3e3882b1b132e944df4bf5886a1b3a3c3c77b17e91e163c2802b0f0d361e1538031111623ca49ec9e71279361636086c50d5210826c1c1db05f926964ef89a50dc136060f083049aff00a40138788876705140a485a687630ecc01983b09afb27c44c58617105a03fc3414d7b810216fc2ce4d7988e2145429187ec9aef0ebc59e4d7586ba207c146823a9ae718f431d802c9ae318dc31c802c9adf14042cb4d6d87b20f3417e4d6b82920ed26b4c5390f221d143e24d678b5e32d26b2c80117021b8a6b1c2db05ae046403a4d618756024c17f4d5f904229826aeca5906ca29ba6adc4f50aa9318e3528c629ab30c246abc2c307220baa659c71b196531862b085c318c135564e687fa9aa7069c3684cb78b86158465b4cc98e1a1b5a5a3c41d168e1afc59589d095b31a943538ad8990b32146648cba9117279c4454d51880e133a606c6df181a1afa6a7c7fb1992165a6a5c4451a9535360188087112226dc4524d4b80ee16726a4cd290b2d351e3a588289a8b0a943e54d438eaa10746a0c82917d215ea4b2c9df12c934fe4148b0b0d8126664ef89989157277c4554d3d909a2f6a69dc84d17ad34e624589f11297277c4a549099256242269bc1b10da934d60d882149a671a943aa8c6e9a6310742c04d2f867e0f9a690c9ef1a4134b62278d2b8b2e1b7c694c9a712e5349e4e1892499b316dc66c4d2583aa1bc2691c5d5100d34864f688289a3f11142cb49c3938a270a68ec5b7089e14e42434d1b8b9234663ff8c1d0af5345e0d886ff0da5345638787f29a271a9c36042e985d21b92447c88f00613446227859c97072e0c3ff486d90da342a687c6f90d9d34363c787ee931f26444c74d0b8e8a20a2684c7550d7d341e0ca86c09a0b159c65d4d0382ba32ec680c683130f304c4c34cff90021d545864cfd8d4a324267dcb5513d533e64fc89bc99ef01c40664cf5961a20025e4cbc913e133ce5d2898899e30cc40654cef8f221ab436f49dd8b9e2774676c5390b9e1a02439c873131d33ae03582dc998f174c6634ce980e20d1a673c7410d7d2d965b2803093bb)) (q (ReplayFast.packedGroup 6 0x1a22655ccab10013f064278bd69f7f23240cf4fbd929e249a686c6a5038638144808905132e21c44a689a70d7e07fc24686e10e820a5c2948d0c9f7702540bc4fb98d521aac42e4fb78436087c14182be9f6b0d144074975854a25d27d9c0cd019204e40bc4fb18abe31b44c38cda9dc7129c77184aa92c7258c3414faf8e3e20427d6c41f082e2c727d5c8c713d53ea609e81789bc709946f14fa78ec20dac41847718ee21dbc0164fa583861abc177808310c93e8e19e8fa180e20b627cfc029004e1e327cec59d1a521b8a7cdc45308aa2c427ccc389071600b23fdc9090ff53e5e3158abc80c301840064f958eca1fa27c9c40508e9250e1b2894284eb1f145be8800845309d40c282289f2306c43684f8f932e26fa49ac53b126a256a7c6c36d02ae0f127c5c82b10520db41b584df1e653e2609e81749f0f13642104f419e821afa7c2c1b11f071dc43b782d705b604640164f81864a0bf27bdc8811ef53dfe4d087c69efb04fc0504f7b8a1a04cc5874f7985da09e41774f778ad2111c2ce4ead909a3ab27bac5870b1204745da4b499bfa2d2258fc6ad163d3dce36486cb09f93dc63d286f0986f152c61b4f6f8b5214845fc4f6d8baa16fc5554f6b8872343a7b4c5510d453d9e2b085e49ecb14943dd4f63856e1fba7b0c5b31ce53d7e2de87fe9ebb16cc2af859b197a200a7adc84f1c293d664278ea89eaf27ac47e85e291f723ec4fb4f55806a028a7a9cb8f11d93d4614e83be9e9f05cc34e4f4d89223d2e202843c9e93187c2c34e619cc239aa7a3c69d0d46145c2ab4f458cce3d0e33280389e832cac4624f3f93861f125d7c781175d3cf608986a29e7718cc2c34f3982e6335279bc87900293cd610081fd04de0aaa799c53b1e6300944af4f2f8a521a8a796c6050af53cae36f87f50b2d3ca6380881088b7174422d4f279e3e3c9443f86150eb620a2792c6171e470da44164425884a24dc4414f2185421f2a726c98b1afa393443f4f1f86ce1d744154f1d8d0233cc41448cb919600446f980790912068420888609e3709cc13d81fe9e3307fc0fe824705553c5e18a815d07853a3e1d58e8e9e2b1ac40de86e09e2716146c2c40709d610f249ac935110206746c24f118dfa2fb2787c87d11053c3634081290d113c2e29b84e50f8939e60ca8e789e1315842bd4f078bfa3be2782c8191c0d3c0e2238ef09e0317ec2c24eff8d4a2b8277ec27103fd3bee57a8ef990322af2764cec902c1347e2af8d1e9def2e944804ef58da21b54389843a9de710dc2c44ef18ad2165a777cc13128d3bb63b0887e9dd7157c2cb4ee98e0e2f82773c93f08ad33c604b8cf08803100422c4ee58d0e393c0a9888c9dc714542ac4ee18a36133a76fc7650d9d3b7629c8e6a9db7238c1154ed98df21ddc3684ed7812e391c1ea80ca9da3180c7684ed58b6e14e466c81010d0d3b4e29a87470f893b4606a85e49d9f00442444ecd8286014a765c15f1d9322144614ec78d0e137c3414ec583c61bda761c40d1cd53b060ee82fc88b70044245845b09193afe37e8be09d7b11142454ebb8eda1b5275cc76112612c660e18b1910013ade1b2815d07813ad62dc8aae9b5f18446d74e41822e0332095ce4109710376095804301b93ace40e8ae893031a94361461d8c3a21a44c04eb1921e0d52726c6151c993abe585882a9d5b1c345ba4eab856e1fca754c32b101d3a9e21b86d69d4b10dc2c24ea38ad6010c2cd4ea18862161274fc9a711893a7628785969d37016c05a4e998e062f8274bc5630aca218274ace3308da2cfa749c19104713a463348e8f875200e2746c55f155d3a2e53b839114913a2604b8b729d0f3a0c2d68e858cd200e2741c46f00713a0620e857b0fea2d4273fc27304f607ea73ec3fb1255104e2b184130af539ee2bd8e79881a1b5273bc5c5100539d620e86c491cf0374473822a9ce7157c2cd4e71827a0fb2737c01103fd39b63b886d49cd700442464e698df21b42733c7570a6e1f12732c81915e9398e3d286ee9cc325344564e5f8ac6159442e4e5d8a7217443404e5b8ade219222dc3f508b511ee23d84790d01396604b85a69caf1acc72ac56d1255394e0e081bd1621394620685849c9f17fc726c5330d01392e62a85549c930a941df4e47812e0bfa0e7c20103fe05fc0e74e45927a24ca721c2a50f9139064a9887e9c7f258c2bd496d92da276271ec40d032a1b4a71dce3b152216c453f4e3b8b5e16dc53c4e398e26202a71bc343102938d629184709c671bec3774e31951638be1528c9e9c5b10c42054e2b8a2a1552714c29b0f91389e433889c9c4b1c044064893833a0d8414f82231125388e3a086c09c430cc44074e1f80ee0bfa70ec0d91639021e43088a1010d386e44d88829c331c1c4054e17902e2ba24a1c2a5128500162118005127538561a1880e98bf23f44d58c5f0e71224e3a788929c27228c4474e11836e07fa707c15f10d2230a706c60f1c17107c2bd4e098ace166a703cacb155e193455e4e0585860baa701c5170a4212a2700c39106ca0efa6ffc5370a6222326fec07307020b626fdc0810b3d37e66fc8a19063627f26fcc313062227ea6fbca410e9628fa6faca270b9e287a6f9c31b002208026f8cacb0c022af26f7c787005a10e436a4ded851a0a440c94deb83be1bda6f4c7030ddd379e290851d0815) (q (ReplayFast.packedGroup 6 0xc5c5ee47b58df63a523d9c72d13dd190e3d980370f6918fe31f80290c8541f63fb907c97bb174c5ee4c338b9230ca74acebf1d2942c635390b0a08716d48214f6b8ef23daa84bc6a7212d421e3d690869f930c9c7e44f8787ee3e1a749c2891d25441e28d9106a0d7063c8354f7d80a23df28b6c4a70a2a12aa61ccc3900714136028904c98e717143088c72a2d722c44b55169866237728b3c4370b153b9e3cb8ee6a2cb0b0c177516380aa0b626b3c6111acd458600381ab1ac5457e30088dc98fb055463e515d96fa201a8adc011062a08028acc09706460c028abc7910f8945566b190e1000e42ba8a9c5cf0ffd21be2e2886ea2a31c345b5514f86ca25d28a6c07122970ce416d51498362451e19982d6a28b093412481fa9fcf164c65d49a99fce26a28a1c6fb10213b0e4a58ec30b09430e35290c2a28316e481b513f831e06d289ec41d032a160402a82dea277020c177513980e20b726d9cb87132e36ca89bc1d305f944d61c88ca4a2670ce40388dc2a037174c3ff436fa0360dba898c007031a358a6d9cdb30af544be0058440a25b1074895c61118c944a61b5882aa24f1aac0bf86c0a24b42843d151238ba6201a871c6a721c524e649c88f8a243265c35f48d785de235c0fe511f80220c540ae82a50a721a1c4c5898d11b6252c4e182011cd61af464f511d814642ba88dc24b04a20f1288cc4e709c21a2288bc09d00a5445635286e0a2271d2c3538c870d8244461af910f832a0b5a886c6011a8d442e0c681b4a2130c5c40049a583862692883c40908e5441608083c08553218c1544d8f889e363a881c12f11193486690896ea203157c68c50ff86da186c41650fd8c3210642bd50fb8662204287cc30d05e141d614e9074a1ef1d7415187c6a1eb1bec40650f3832a236c10050f186d61d746e250ef864e360a74ec5111d3943b60d582dc981f004418a8c0e98cf1d546334c219052103461050eb86ca20aa874c36b077d439e28185110f8943960ca8b4e96071bfc58150e38e8632b2870c2db009a358a86fc305041a0bfa86ec7ff16661b0a43bc5bd10ee377a86dc151078143665c38c2ea1af1d2c36050d591360172798cf310a79434e3038d0a98cb1d5463250d18e8a3502822cc132089433e81283c0a19b184468550cb9ad218444df8ba51a15432629c841d0f8a3e3c35f50c78c9643166098c6ca187184420e8c64a18327cc41450bf932e25ba85ec323019542ee06680cb009a029a85cc0710b0d3e4e2548f9309552eae1d1831f004e42dc086811306ba0f9c40f828117560b5a85bc31f05b142d61b28a32a1670ae43f550b18e861cda2c9c7f90b2542be180902905fd42b608d8c4b2157002403a50a385b60b5c08c90a2a1530b5c853c37906f600b2852c2db05ae1b44369811909f2428e133802ca14321ac4dd509f8e122e1284ec829105a1d6c1b4887e9e572d546098f2aa1370cec19e801aa1330a4c1db80350f6d34b62df8d2ca12f1d0c637509589f604740164e5b8ada396a849c10b01dd42462fc8821026e042c076508f801a01342c3508d8e06119c37785a50f5a3d12845c83d0b161b3416e50898aa61a62843c705210b07643784c998ebe3262841c84d056e0fa2840cb1316e6051c050507f8aa62144351507da03e0b14432507b804a26c43b1507990022ccc641507782b6184c341507585462232778c3f51de13cfe79f89e0a0e73f743ff507184be0afa837c86f124541b608780eca0d7095c11c506987060f4408982d8a0cf206c1db5065822e05da69ac3331a69418e5b68453097622e282ec6a520b6416473f905ca0c3154c38184a4a0bf1674286859aa0b32d3c4989058a0bb394c58781fb0496220273fc1c11cfe1b8282dc19d20b3066458e5057810202ba60ecc1d0afd415604f82fea0a71a3c251505192b6413e0088e6b203a1222826c13f0145412e3e7869ea0931c145f15047889e41162b3864d0b2d246603b8304874324641d0504380fe19647395041853e06740fd5039802240e281fc09f060940f63038d18a0770eac0514c1580ee305243cc54b0fd1004e43c8012a073112424450378ace19342cd50358c2232d2819c1db1b0640bc10a50318d622192817c285057d40b6194809717c940ae04b8bd4a0530a3c0f350278522079a812cba51241408e0b5869a8397234c0e5502184f209bc1df501f858e159449548f791aa23da80ec5010a7d406e0ae8cc720331a24281853ca02f103c58e50158b6a32ea809c6071059404641f8bdaa01f1584303857ca01b212c5ed500b854a402629c87c8a00f091c1df50059e1e004a801c803178b2f141e050018272029a7ffc70910213ff620b88649ff722bc49348318eaa20c2698c5cb1a613fe6426871910293fde0f286f69feb00fc06d4ff380fa0bb27f8c8031fdf32f42ce4c35908e30d27f6c5b310053fae30c8828878f0b6c1e382dc9fd30fdc25b4fe792120bba7f2c0850b353f8e58a82ee922b21a448a836e9fc3173c4364fdf90023f7646389d8976f070c1888bb710012e7e3c886ad173d3f6e2b0857c9fb316cc6584fd7878603fc1df4fd5890a16027e9c4dd09be32d27e8cfcf0782040407e8cb09f9f041c0818cb09f9b0a7413e87c69f97193466c4fc983ae0ea41814fc7974a1ae44144fc58f4a3a6235ccb8712561ae42bd4fc382b2) (ReplayFast.packedGroup 6 0x184455f52eb96562784974c7ff15e54b9e16b82dd067201d2972c6a721b94b8e4b38b2b13f14b8697092e3140a16ec54852e38b5e16d450552e195462a342e38a06a5bf2a8c5468aa9154e4b7630890d0a5b718447f052d98c2229aa96bc66b00714b563a192d38d4e3d02968c44f0abe121c4a788eca59f03346eb801e9db7214476d4b81a22a2e0440052cd8e1e2fb2965c5c50b662b2c32f8aaea5930e6c1ce8b0ea58f06c4962c33305bd4b0e0a98683026202ca960c1c1257f1e74370436f863639dc4ed8ba515ae476c57484d506de48a640e8abc86df39dc4f1898f13b62e945c386110b9a15849148da7202615ec7e3805700b61d8420b8881110e21fc42e895b122e0b241b752bd90a205cc19a92bd07e22e6415882b71e8a1a7435092ab0aa2007c016811b01994af619a817310a22d2c1bf85511ed21a8484a86670cca00e415883ef236e1fba7b4c8511ed14aee27884f70d454ae63aa8caca56f0ea41f74fe792de24047f352b5996a15ec2b08aa0a567109c25292b189d2102a957c02d169648ca25bc1a5096d4ab627b8b4aa557154c35052a98e2247aa953c5670c9a16e42cb52a58596231a951c40d1e014a8604d85aca2bb0c5c152915ca53f2c04038858709ee35cc7cc929d835a0b7a802c15b02ba40128aec5cf22ba327a94dc6ff0de1387606a8e1ca5330c5c7245297851e079294acb870af54a4e37e8de2a52328bc50a8aed13be2b2247dc8fb06a9036e45980daa51f007410a528d8d161612945c2ad04294a26236800ca50f17342e48a02a50b05745655283812e285a940c3ab07523a0a93fc46d0ded49f635186650aad49ee1939230a4f3076c193870522ea43ba93bcb130a2e26da93ac2850fdd49ce0f089290dee14948db8d81028e00e459c8ded03561caa8dbc525236d3a6e0ab8e9aa4e31ec43d78038a4df1eb401c526d8fe21fa413082baa4d7233444152698f0e1fb2933c3211b05362e1528d8aa4cb04540ba526386be0b62930c3212461497e0f18e830b59497601e808aa4b712f429384f1081549662e9906f2431486e1b28eb72436248280ec489203a123292bc21d0436097415f5255864245ea929c02d08721612928c5570d35358e6b18075004e06d2927c31b0022201c5e780b0a49b0c6c0088b5ea4971bc40f18c38a493097415e52478a2a11c2922d1cb0b0d490e0d582daa4832e9c46e523f85b60b644bd8f73169548f60d990a30da948ee5708a311a2e2b5a91cc2af0fd948de14182bca46b0ca45f24fef8b66157c7f791f2a46701b416c523183b60c02917d159012e391c6b0922d984e2f7a915c6070bd148a62b085fd19a5489e4268bcca44b1c7c1978810a4470c848515221a442280418689fca4430c641898a349f131a8c7c48698a43f074c0064e3f8bfa107471f918ca43b096411e521b974a2dea90cc2a51e2d485e0d282d69c6b1bc471a86f4a42b0d3c39c52138036128a07dc39101f5484611b8038a41f1ab47ef520d806e37b4905c6f70de21bf423847e583c2074c39443778fca1a721bac37706ea00b2904c6fd1871481e257888c99d30b5c67482dca40b113c6a75007849a401a901c7a70f5200e2900cac70bfa2ae28ffc25112293f762af8fdd1fd947f62b18565165d47ee38187ab08ca1bca668c32d19a147e6345863ea3ef18ac313802ca3eb04547d051f38b661ffa688c5bd1a2102f617e80bd0609479603891e4a1af1a9c86b51f184ca0b728f7c5210a4a32a28f6cd730f1547ae0d88f910da613e485151e98b921ffa8f3cb55162a32443fb82ee81f70c3407d8800a3cb3e8416d8b4923c7098c08e838ca3c3099c13282dea3bf409487551dd80da0cd416c51db8c22351a8ecc7070941412e3e6904aa2eb0c0437a91750de1475e3258cdaa3ab36243e2519da33a3ada8e9c5a723a3013405051cf889a14b424551cd852207928e5c6310c6a00b28e4c5b718d9378e21b8ea50d9e1b4c4e58de2a38f146c20484cc96d31c2c5b451c5813a0c128e1c1a71bd9470600480a2a30b04fc8c251bf822605d28dec6f90de146ee2e4841d090d46e637e86f0a36f0a4c0a48038a36b118c2d251b38e3a45c28d8c851216546be3cc8f9aa35b070c0e3819ea35721fc441888b119a374c7e64edb82e61a82114c22911c621fa07dc9e510ea276458a89db121e2e941b282c311ba43ac78f8e0506aa0d4c27380fb0e8a21fc81081851db53fd62f485e3025a3fd28d4c71d0fe5469e3538b08a34b0adc1f851a385862c228d0c09b0019467e3a085290fd1467681288dca337157c2d88d42a3330234006519782d61a728cac2550575464e34781711b761fba496c1d718a1239602480da896f075410d410983c61bc202cc6111a8e27cc4d78b3b166e27ac47e89c313e226644fa874b0d4e319464586c10f8a1f1c20b8181048a14c41368dff161e23944968e9710c22d1425b80d900b23b441b4867d021146463308038a31f10742278c0ca31b16bc3268680a317157c8c4cfab1051461e52d875514ad461602880eca3070c2c1c88eb69b5f1a9435f4ab19b5e2a443038ab0a30313cc324517f8a2613a42ac517d812a169a8bdc1d705f905ee0bc817b02260064064517988ea45de25384a909e211028bac145167945ce00c821ea2e3006410e516f852200e274ac09f0b4d2f766d7882893df)))) (q (q (ReplayFast.packedGroup 6 0x2b2c353912ca6ef0524206930b00714dd642387eea6e72abc5799371166647ca9b8cad715d2320c577536f87a64dba994c04f26514cce383871f26654b7657b8a9b15e22aac2af92dca6cb01449b28f7ca6db01440519365a6520332887c28f05264cc440c86f7221e4d949b183a926d94dbe1e886a2a6db10349a7871f06824d04427880ea6d727c44cc935099032b545738c8115d94da64e7882aa6cf2c2c8755365a21e2064998828f05261bdc14293610e321fbc425934195ae2a7c5458af515c237448618acaa21f4cc414782930dee0a149b0840d221e1c84391849d13d24d040ca833304294d069a08af315b2169456b90dd26462bda9b1c40d13d320644f49350a6bf2a0c2e48a96a6a327e457a4985887e110c0048984a21f443c9af935107614d8624c84f108854d469a19331051e0a4c37b840d26c20ccc9a85361881a1c9c24c83cf26a34d4416b535fa21e0ec49a19331051e0a4c37b88190066316c2fc935f0e3a0ccc21f82d900124ca29afc40d050a0a4c9988727093216949a392f0a6a7065486e5343850a0a4c5a583cd09e21fba887d331051e0a4c37b88190066316c5fe840d07524d7c014802b267a4d842fc93530642443c9a1536181da46140278b91036a0b729afc40d08861c749a9535da1221a6a9a9c81926a54cf6014802b07194cc62488405087d2ff64108bfca61b06a41344bfda61a4c9401c828b17be2ff43658192a64b05240a0933d0bf12ff640e840d17fa4c94998871f0e322064999535987520bdc42c880ea6674d141d4934ea6634ccc019828f05164c940c98007261a3544998849d17fa10349ac535b8ba6285a9acc587032a2b640198af326b219cc0198ad7155e437436185c1266e27a450b8307075205cc85d535995e6065432f930595964c142e98071142d4cc699885f8a64b2ff49868d512666002c2068473264a4d640ca88190066001c6af8ad715d22bd486b874b165627cc64390eb06be29dc7d183a9034a02842d49308a6b306943934bfd85262ff42488dea97fb4c346a8829300664ccc0058007081a10f401484f1264a03b40ca85f9103237ac238865f0b0e4d64380870900e22ff29abc9cf26ae2b525fecad715d22a2c57a8acb1462285c57790d70a7200442e88bfca6b320649ac81a50e554d660ca828505261fbc42b83cd260e2754982cad715d21a9c982533390424cca11ac23503254d5e573874315d94d569108800a6a72bcc979caf525e64d2a9a8c19526832b5c5748af30d4e4d029a7ca3115ea2b845748aef149227e40e1899516aa2c7a9a6caf515ae2a7c6e8885ea69728c48848a76a6674c3499986cb264a4cf640e8d50a6674c349998491001610342208c5b265e00a4992800701da17e440e933ca6930ea49a2ca3115ea2b5c5708a6115d229dc57782a50f220d9467c533d80720a4c0ca88191bd62b6499e83b1268a2f5c4278ad70d862cac4f98af5153e2ba48ed8acaa68b00e46f59344a6872b649a1534790a21fba9a2cad9032a4d0e5798ad72683437499fd2cb153d4cf61498deb032a0ea456c89e926771b0c56b49e990322cac4f98d5f13d22bd299cd0eb14ed4cde59589e1266b20045795333801610fc21d86cb09d64c96992932f829205042fc532580722f7c1458192a61b20849869325086600d401b83b7265e0ed2998d3290b0d4cbe9958586a65b2064978532ba63a01cc0d4802ca65304340765325806a208401b83b7076a4c3499293278d9610e498e51ef806e00d4003881d03c2064c8f7823d004e03b42fc851b0a3e32a2992c035104200dc1db83b50016001c206843d005213ac27880ed0bf2207440c86690cc214948f792f11ad20f3c426880e993b2abc5708c9d15154c3e56a8aed19062b9a986c821006e00d498686cb261e12fc1db931d07694c8e34c83d50d35307660e87fea6431ab437053119532157c5544adf95e22bb45738a2f148e2b7c5dbc7910d5a2eda987d30d0d96208401b803500160edc1da93111dea0cac015881d047a064c17d87130e2a007c98752fda5fa2aba988c821261a00d401b83b7076a1b2c988881d26264c7e21a931d96964c6e18f82d6a63329442af8a4ea627002c21d87e526254c5e00580070bf203b4014843b262b12442d25313832600ac11e531190424c34365800b0e1e1c4421d84f1006a001c01480ed0056007c01b83b5076e20742fc823d0a4a064c1e782fb261f0b5c1e580cb22c14c364108037006a002c003840d0882316c01480ed076e0ed498692f9903a206475485f9109e19a497c52eda5da2a4a986c821006a316c003800b088200a4076840d103a20642fc930b8cd219849785309951628c45748af515ae2abc5708a49142e113c3d981c301020c3c8f38994879f0f4c1e787eea60f0cd47d0530595e6437456b53038576215c3f74d699ad22bd2980c33b242d35a66b48aeea5ff0cec16b4d6995962a2c5748ae113f23e3c6b452fd95962a2c54f8ae10c223ec256ccad9159e1ab456652fb95962a7c2d78aaea5f32bd4971d2e325ef4be455752dda5ba2baa96fcaf515ee4b7c97b92dd0ffe276c5c392f99596359c54f52dd95ca2a6c96e8ac6a5ef2a645758ac50c223462978d2f115e94bd675a87fea5e7276c4cb89f8a5e34bc475acacb1d6a2bca57dcafb15e54bc697589f8a5df2b9c8718ad4a5db) (q (ReplayFast.packedGroup 6 0x4d644ed87ff15f21afc59589f310522b242dc8aaca6b34d5c9ac537595a62bc46328aea893b206424e533390863aa2985c8431c294be615b9374939f2a4c8808ad2893b0f2427b8443093a4d842fd840d276e05244e7803927664c2a4e7c9cf0e324cca4e7caf5050a0a4c01b8149139e19cc34587ef221d273e14282930bf6197c324811b022e4dac57992f9139e0c1c38e87ef019a215c1d48df8a76f10341e484f72662110c2fd93b30b4a17ec9d88dd126d54ed61618fdca7671c649b7d36f15e94ec654e8aad15e24e8e2af85b31a314dbe9ab936ba6d620a29acc997174a20a464043c9903a0f229a1d0a705b93dfe1868800879320841e44eb1854a1e443a28f7e97fb2bcc43bc7ff13b62e1c97b8af4879320641e443d595e62ba45458aef15c221dc55743c987aa0f2421c84311d621b2c5fe92df801a33ae5a58ceaa4b30c7c5a482d687933ac41ea86cb07920cdc16b8e91879a2f5a1e7cae915ea2a7c5458aef15c2432c56543c997fa0f5475883c91d224b7c1db8037051e0a4c3659359079e4d0c24c843524b22d2c339936f05ad4d0e142828f0d961ca41998d3505ae00745a5842f001a018c1e352598d961244215800d0b5201341e343cfa5be0f241db803705263ac41ea86cb081a1c3c388934305ae0c1c19a83cf26ee197c92c53598df21bf437b840508e2168c5ea92db95ea2ba454f8af315162bbc96d8aca9d234b7c1db80371aa21b2c2fc9329078d0f2675883d50d960f2437d871506560b5c8aa83cd1c410f2675892df07aa1b2c20693591d223a3c18f82d70cc2149428b82db06be0f241e68af700aa1fbc96e93a3153a2ab42af8c1ca7474e8c3ff53af8b7a16cc53c53ada74e2a7a9d5c4eb080e10ea9c8c5a7272216929d4c4050b494d661ea86cb25be3ac47ded31d063e13ac16d93290bf13ac640c8bfd07aa3ac4218938e9d633ac432592df076a0f547de870d0df61c4c9ac93a5953e4e949d3ca8b0b622aba9d2cae915162bbc5578ae1089e157c35687911a554e8e4ed8ba525d620aa9acc28f0762197c9ac8b5aa73f4e1c2d45399812e0c027deceb10c962ff496f83b5050a0a3c149803707620f543658fbd27320c8c180807715e64e7c4ec93a1a67e1ffa9cfcc13153e3d845575399a5be0ed4149828f006e4e2c37b8673076217d4365840d264a0c1c17b832124b21264387842b10aa00347c4938580ce014a92ccaf3100227844a68a9f151628c450b8aaf15c24b2c2278ece9f7b0ec41c7865f22b24ddc42b87ef264a0c1c1908fbd14ea2b245788a2f142a49645765325a1c20c027dec3b1071e103418382f706423ef424885a89f7b27542d484451f7a4c1654f8a6114ee2b2c1b28c729d634b7c1da80371aa217e440c93290b0e3ac2948d29115113ef65398a87158e28b45758a13002248647de8488a5d72ba43a28aeea5bf00d46a8932e9d630ec41ea838f076a00dc1478d510bf2033c99492eb0012014407383010b4e2d6c18386cb081a0b74191835f267a05d421d84990e1e1a6c57b92dd25be201c3fc93191d62276a975c3b5006e35442fc80eda6521b2c076810f05b91f4e06282f701990f5641088190fa64c945fe9363260a0f541db9099006e0a3c9c293990cbe4e2c975884f0dee203c1a0936f09321c92975d2eb08524e3a975c40d155e2a2c57993710b7a4baa9ccd32507aa0edc01b86730b0e4e7c1db80370ce610346b49309a172161c8e8806b251216a21ead32507524c248c883d4a6471c246b443d5a6124c9474886730a42149420692f10656161c75483d5264635a42149398a6471c1c38486f7003e0bec0658aaf15962a2c50b8aef14624d4429c85b717a72f4c7355309a6124c949c18d510a264c8a984c3a9264a1034984939325e20cac9c18587080e36149ccc00d0e3e01348575309a64a4c249c087071b0a4e0a9c0c40d25e14c261d4932527254c169b19325081a4c144289399076e00dc149828f050a4e143f7865f09324e049d0871b1c2a4c229d0d32527320edc1499385260a0a149b188510fde1a3c142840d25f20c1c9a183f0a7334c149b19325075246443e99363260a214499290891b0a17e49948f48a72b0c7c4bd5305a6c61f4c9928bfd272a0edc01b8293050a4e149bb83cf0fde213499283b7006e19cc147829327322bcc2c39305273f1244214939d8b524e6e026800ca60b0a141478037081a2fe439385a923a202e410a819526094e662c386f7080a4e329cad363264a2ff420683a9272a3a149cb92f0a72b4e549cbc84d1d514e56992840d25e20ea49c9c5a70b4a00e49c8c09d08d200329c7c587271b01ac006538b89224dfa9c4c32f101d4e1e04e800ca7031c0c9c05325806a4c929c2c7d3006e00cc6a893838bf24ca42c353818dee4dfe2028470a6fb2bcc3ff89db132e4d429bdc33905b14dde24c84f10aa91f4e41087d29fef1c247fb53738b862a8a9b6c1c3163d4cde5748aef26a22abc5708a8b132a2d546ef532da3e6172453d52f9a66e4d42887d373153d1f4e40c910f26c24cc462d840d25f205042fa8985093a00e429387d30e321c1c32147d38bea16940a083b5076e1f4c32186e9265a0c04028909126d94cb69b792f08fa7169401c85270fa61a6499652f9a21e316c20685f902920edc1da937725f200e29bccad7153e2ba45458af515de) (ReplayFast.packedGroup 6 0x39c0064add94ba28b456e8aeb14e6250c52240bd903202f29bec903122149ae935819ea47f48fc51c52f1983a041468c4deb807237ac006523f8722299277fc34712f502f640e80bc9a132b5c77f8d08a43f07440c94c0d8346064a57cc30707dd1646075800c86df4d5c57c40bd86de0bd4206923f27e64f94206921f25e212443858587017a275c9ab8ad714c22bbc5748ae1155e4df452482c30f224b542c88c0c98a306b416b49d78cbe169205ec49921be31440268855001a1a8c9f881d3017a197c4eb52f1887a13c46c2840d27ce197c9fc521fa7ca10349fa84910866161c97885a50b5219ac334939d007207449f591d100de00b40d1822d0325314686f8c51009a487a9f2c43f266210349f2940918b64d849f8869b0bf24d7442a83e307ba36da9f2d40b27d9081e86f832105fa081c0e9800d009a4eea57ccaf725ba2be43ff89db132e320435f92eca47f0dbc17a872b247e10cc24c8723280a4f947a4807300d600b4a0386e928224f9c33087b7051a00340d48192a823147c6a85407893212440069407035217cc9f8869b10aa0f8c1ee82d6a80b48fc39584910e461034a0285ed0b0e42e40359411281a1ba429282fd0f6e00341698deca8234204978540f8352064c12c82dca81b32a4006523f98b63104395840d281a502424c93f10bf21a6c9ae885507c6001c027923ea81b5014206940b95e64cfc9be5405a80a1caaa04c65f221d501e0068deb26ba4646331919087af0b6c16e933d07b20f5c3515405881a4fa2a01c66b26290dbe40e836ea803198c9f853ff82d641fa9b1c07300d62d2c016930d00194bce99482dc80d301a40064f4185fa00340ee803886df20641b74d9f8a1e4b221b7c2f5081a4d8c1b7865f27fe1c0c38e8d9f15b22b5c5308af3155e2bd49a88dd115c228c452482c3132a070c1888f4116aa2c542c986e29b3f1034331866100724d4459589f315ea2ba45798ad725e6321c18f88510562367a9ffd36306de197c9fec40d27f14fee50385bd14054fe65458af3155e16f49be53f78f5a0ac49a353eb98a227a29adc1e306090dbe9b187bd081a17b49fa84910e3a0dbc9ad8af326fa42e499f535b95e62b2c9ad8b5c86df10341b78b0525e10dbe23b85ed081a0dbc219858727d627a21b7c36f08812b1e5638a130b8e2a6a1b7ca9f15e62bd45658a3106de285a9fac40d27dd4fce2fd911ca00303344bf90010191447656b8ae9223a2bd29b1c40d26c613dc9f28f4d27db16949785363a6c64fb442893f11b0a10f421f84f127cd2d765798a4926a2285c595831316b94fc624c8698a7db10349f48d85087a17e4014918527d94fbe5458af31596173c9be53ed881a169c97853eba6564e329f4d31525e14f9e2fc869b026e4e0a9f2c61f18814f8e9b5882d1a8e357217ac82105e94f8619b82d89d0b3a142d253df8e1a1c6421e53dd85160a1413453cb95362b945438aeb15562bc42d893caa7b728dc2e78a3ca1bb2b5c5658a9f0b8a43729eccae915162b2c5778af31fc22bd2684cad715de342457a53d795d22bbc579886d15e94f3e9e78a9ea7ab051401c53d394821d1452153d1970e4bda17ac81d05e94f3e9d18aaea79b237453243c986222c6217ac3c90bda0bd29d0c62500590f369d08af285ef197c9dc42f5879a0f242fd840d05ea1014215843110320bdc2d28af5153e4eb45748aaf15de4f2e2af90d0a78f01549e393c9905a2bd29e3c9f112ca2a7c9d68580878f0b7416b832300e90bde17a83c9001220641e684310856101436584f7081a1c4437c870d2772189417b83b1078e2d2c9e2c07525d30cd416b42f7a77218940059029001217ec17b510193e22f1c97442f7a20240ac2d682f72649440657993bd00ea0c8c16b93c5198a2a745448aad0b6244029e2c9f1178e4efe9d687fea77b0b6c16e83071002276c5d28cc515e94ee632483d182364ee217ac3cd07920bd41e85359806a4d629ddc32105b50bd62c186cb277e160c36591f705b617c416e82f505ee014c12c93bca58f2d2c96343d1879a1b2c1e484f718963bd424884990dfa1c3c40c84f727760ec49df811b0c920f441e9cb4b05ad0f461e883d30d414efe1e383b0a77713dc9dd811b0c924c7442a86a1027646fc1da828f0516018c9dec19300194eee32184f7277618949de83a907564efa9e1ca9f278317342d98a06a77f17bc2938038a77b2154350813b276605d29ddc6492773047416e53b7972e32d25cfc2c3173d4ece19182da879b20741e65389828a4e060a0937580a600329b5ca5711ba29b21e6c3c90bda0f3293acb4b05b11f4e5a582de893b0a4c93a43cd879212748fb86290b06187c27b87d3079a10a438c871f26d60cdc5a5897f26df0b7c0d4800ca6d70ec49a4c85917b10f363e983cd079213dc24e86290bf6103421e800b26de1c6c38090291a760ed41d8814516b544763a5936a8fa70f2427b8f4d093a1694314861f27010f361e484f71e9a127431585a50c5247dc2c1861f0bf6103401b803305260a3c1429377079a002400584290dee4bc43e9936f109a3d8a3e9c3b102f21f4c392885927111f4e38d87ef003e20243e9911c879b0f2424e861f09ee3d342d291f70c52103421e92f10e321c7c383934907622f5c1d8828505160f341e98269035225fc0065359806e0eda57cd35726ea))) (q (ReplayFast.packedGroup 6 0x7a40fa82f50d9608f438786f90e220f1c9818439263a29845798ae915ea2b845188a8b159629dc85c86ad0b9e0d9418b8a170ffe37140ae801113b627844f189e50ea21d4c5d2894d134e22bc43a8f25239e4b0405991031d6d0f1e21d867f0cd211cc0148bfd063e4cf42d4809d078d2ff6723915495bb2bd454f8acb259618443ff89db170e2e942c08deb105919fe21d802927564c5c2fc91850b5a0c14239803703cd07d605e823d0df21c44387881d0d9610341eb843917fa4c745798afb14c22bd45708a3115162abc5658add14ee113c3ff8365062e276c4f089e5174a253443a882d090e122433f81f507892ff62eb840d0d961c3c37c8711087219dc2b8931d17f940d69fd8f6d0b8229ea5feca6115e62ba457a8ae114622a2c5578a770b7a113c1b2831715ba1ffc6e289db13c227943a88753174a253443a882d091218740fa810107890f5e05e823d0e1e10341eb8bfc976f2b9c5538ac3206a2a5a1ebc0bd047a1c3c21d84f127561be40f486cb081a0f5a1f1c9cd17290f5e1eb8055265217e43258ae1153e2a2c9d68aaf1d1a15fc8628960847b07a440e80bd047a2edc1f1920d10ee10e4365908f260610345778af314622a2c56590b90b9e14e450b8b778ffe2ddc73553038cbe4e0c6a8851b0b4948361f18bb7241a4b6a939d3ab1f79483621d8029275647be32f8fbd8bf246142d34e878e8a1f1a1f1cbb71d0e0f8c7de508f9696451a7dec877176e3ef421c840d28053ef65db887715e619dc21c840d0bae15c45308af514622a2c5248aaf25d60c442de88011b8a2d2c9eb89e106ce0da4983894d0c3a285c26f8e6a9d0f2edc1f18bb70d9610345798af5153e28c49d68a4925d63a341888dc5183a37ae1af8c5980aa0b725dbc6fd0e2e0c0a2fac65f26290c0e5778af315d22b845188bb7149108f60f4881d017a0bd4181823d0bea081c39445f7a37e1a722fac6cb05ea17d404e800d23de354401c8ded1bd6168c9c193168beb4d6c743449194c22bcc57a8a9f14ee28c454592eb06ca0c5c2e48dc4847b1b2c21b8717086a4c5498e823c8607207405e849106060f8e37f83d4860712440f4881d017a1b2c17a83e30872496405e82f50d9620740f4849107c610e439483030aba17d42fb91ef211d17de6a88673007217e40f1920d00a3014400645f59b024d6c01c800d060a01ac37586e900a617dc2fa8526860702f417a86cb103a07a424883e308721ca47de83030cc247bc006939b00a217e4a08851b18b21bda181c85507c6155c1814fbd817a0bd4365881d03d212441f187291b024e3a1f1c72926060f8c18f8b9d1f7a0b6c339852124e64e6a1f1c43b09e200a49d5872907c646142fc86610072078c90ec31f05f90f8e9ad921d0072198417f83e30d354c0e21d840d10aa4cf49818afb28024b72981c43b09e200a49d58729243a46142fc8661271600e40f186f7051a064c9cd82dca43b4d6c01c86610d31124640e80bd0d96103424c84370e2e10d498e8855282e1a6411eca6115e62bd454f8a7714624b2c9758365062e37120f4c81d017a00d46a88adf09221c3c37c871108e62e6c9ae81e9047a2bec5708a311492070c56e423d8cc621448cb41e9806602f424887110df2207401a8d5115be1c3c2398b9b0d9608f49ae87bb03d217e433193772606215c3f7825f19d107a601981e901d600340c9921d19d14fce7458a60a6bb00cc37c8711006a354456f82f5060a079c00381b70e1e4d7457d8adca6bb198c84883770cc64d7256ecaf315d22b843ff86ad13c21f964d38c9c847b00d46a88adf08e62e6c019840d087600ac278823d0fca07a40c9800d01d617e43318bfc8fcb2b743f28bfd95f62ff281fca5f14aa184452747e590a21f9256ec033005600a401a87bb267a4c0c33185f901d60f1a248c81d006a354456f80bd05ea124421b8add0dfe11cc5cd83d495bf051c56f4add903a00d46a882f5017a124421b84390d961ca481f93f30cd617e462680eb027e00b400685ad17aa1bac4298add04b2064a9f9c437087210349f9940395f62bbc5798acb14622a2c3ff853916964c1c4f08a17129a39aa9f9c035086e10e42ab93f2a07f02f417a881d092210dc394803500661edc81f8876a8031ffc9e8c9db263f2e94989ca6115ea29dc97590eaa07f00d498984710dd640fa989d40d01d602640358052892300d46a884910dfe1c5c1e7803508e6198c2fc813f0b5a0f5256fc13f0bf1124601a8d51092210ec2788adf27e64b6a746ce8d153d2b7e42a92db0fcb198ca0a85f88923124401a8d5100661b2c20684990dfa10d40f48adf0fca4fcc429940515ba19ac57b92dd0ffe4f444ed4add8bf231340758137005a00341f6825503251f9656f840d10aa2b74a0094030fc9124601986cb09224c7c989800d01322e7298fc6cb263d124601a8d5100661b2c2489313001a03ac2fc866325b5124642a840d09225004a0b866b0b49505e3f292dca82b04dc34f540980de491243bd40915e51f9657b88768607161c35191bf0182019405b83030fca0032a09c32105ad502657a940794c22bbc53b80fb1491501621a8b4aa51f0c9c01c81d71f920ab4047928ea7e7198c811424b8f92092c3e253c3a7862aac54d85b5142509de1ac835504ee08aa9f6c9e1134e32429f5c4990d354f9e1618d4ea7cb) (q (ReplayFast.packedGroup 6 0xbd4206920d0012002c203840501da207440c836f079a11043e9882121221a6c2d2849909e2155c9b080370df61c540f383c7060a0bf41988f5488830f34203800b104200248488405081a10c4214842d09224c8c3929383006a00cc56f87b71fee0bfc1958440892338ec34d43cd880e002c41085f9080a1c3438c871b0e020f344c2803315be079c5cd8305078d0f36386800b081a10b4220871b0e1a12421b7c3cd241a207407682f5081a0dbc74287d3a4a24de438387d29d0b423c1b7842b0cbe192c887436f9d0a00cc01b840500160024206843108520dbc33985870b5246443848fb510b24c5c8954fb5901e3ed419780a0a25700cc1a0892d055a44ac05051918b5200cc3929309012e47ba1b7ce85006e10a42168557086200cc206836f109e11021b7c36f0d453a168c892db1d0a4bcc920871f26f14906979800b24824de4383931583ce3e0296bc66925ad4bce00587150df6079c7c092409d0b46442028407001600242068431085211049918e8525b61c947fb832b05fe42e47aa4e858cd63a1296dc5250f6d494621586fb079d4906202800b081a3fdc1e78713269d443e37d93a4879b20641e6508385620fb2248cb4b066e420c0da82d6879b03b440e88211a761c04386937286df161c407811317ae03040ba40eda41a10341e6881d10321244076910f085610a498a836ea21f2064076881d081a4fbc0768819103a10c496d40ed8012101c84893eb080e17e440c881d1042101420680ed221e2b7c5cd93f8a21f4ca47a4898481db101c41085f90012424421780ed20db00d492848778b4a0f52248d20d079a206440e82f5081a124443b870f27d121de40c881d081a4fbc203800b103a20842fc840500121b2c37c871110ee00cc56f81e71736490243bd06d25e512469068009080e0f348488376887f1a9c43b8c8686ef0ddc34d43cd90322084906840d103a0f34248843f27ea10a440e940a887f124440e840d0cbe10fc214910e887f10fc248c81d085610c496d842f086210ac365881d081a197c9bb86ff09222bcc54f8e8d275a307402a8b4ca6ef20741ea43cda41a4ddc206881d079a4ef29bbd377241a20741e693f4a7af0c4451c53cf94f2173c5485377a41a20741e6840d26ee4ef6214940aa6ef48341e6843f8cbe20749fe43cd881a1b2c21584310df210fc325865f26ee27641e6537798262a2c5578ae11d1a4eb46365373881a4b765308af525ba0d9453b536f856200e29b1c9db132e4dc2996d32d0ffd29fe2e48a7ea6bb157c6364aff95fe0c341888a1ca6b7145c29287eea62f0d7c96ecad715d235a457a52c78ffe2df464f49cf8462064a1b7c36f139d49ce4288698a4830c1421d520d904202f2881c373260d2ede5658611152d0dbe57b92dd06de1ffc35389db170e2eda6b4c7b31616321a4e7caf715aa2a9497689ce95bb2bd45708aef146229dc57492eb0f22362a11ac235007110fe56e8af2817b20642f980bd087e440c6b48707087a13dc3808709081a42e440e91efa6ae2b5c5778a3115962a2c50b8ae90a7217445e989e69eab2b7c0514d69817a17cc6b48d3b13d135a688185f3081a3d546b4512b816e0f9a6b4c81d1ad13d567aa843f086602f438f85f3066e2d2c4bf912b0b064dbc8fb512b9eaa10fc2198b4b017a0cdc2c38073005a0b5c12b825d26c5440e05e85f3211f103484750c583c60bf2847cfc108813d5605e85f30e3e20749a249e9881a110640e89e8887f02f42f9843f0e0e1c642208afb881a1f4e56b8af515c22bbc54f8acb0d4a44aa220c0bd0be610fc383871f0e320bd420684410fa620749a747d380560c947c08fc122164cf416b45f3903202f438a86fb0e1a1b2c57d84390be6160c7aa83370fa53d5630f885917b237aa2f9cafb087202f436585f3066e0f4a71dc557006a145c9c145f385ea02f4365870d0df61c4c57d85f30e2a37ae57a894394c22b845778a3114ee250c52445f397660c9416d807100d620745ec88590be62b7c98180a28be720742f991071aa216947aa4afb817a1b2c77a881d15f5356638a83c695f713c43898c4b0df61c343658afb00524cf411e82dd05ae018c4048f89079d2bee7e083ce90ef2c2c35f42f79c7629ec9b98a8c847b0b7416b833d00e902f640c80bc83d32e1c65a40bd95e602f417b81e90dfa312c2c184f70d960bd45a6861f23ee1bf437c85fb047a0b7412f82590bda169c2d286eb0dce11bc14a940f001a026c01c423d95f62bd43ff89db174a207411e42f783d202f436582f70e1e312c2c18af30bf64ef217bcaf303d213dc05e86cb05ee312c3948583258e4eec43b42f789ee17ec365840d086e4f3c17b931497fb49040fa4a23949e4e8c52841f590020c5c0fa47e594ca4e8c533467f838635621ebc093007108f641688291aba1d1452d88dd14e107d651191f3144107a640c80bd081a20740f4823d0e1e1be438881f507ae10ec9818a6115e62bd45708a311516292456590b90622173c0e182c30ffe285c58c89db13c20044926839d07362e94438894d239e07fc2468b0f1e4a091c299888088772bcc5748ae114622a2c5248aaf0d5a0c442de844f0cfd0f5e05e823d0e1e1b2c1eb840d275610ec01491ef15e62b74939467fa7da20121e3ca6115d22b845188a491d1a0b0c0e186ad0fca23120fac0bd103a) (ReplayFast.packedGroup 6 0x3c545f38fc70a1e157c22b4efd9cbe4a9442e4b5d953e4f3c0cb8ad715c21a9457988510c4a18843f28b4b056e3bf438e9287066606b495e8a8b05be48f420e805500ea4f1c5ae934d000e4a3c9c88e8c9dfb4f3c3f282b710a217ec54f819715ae2b843528af30e4e28c42a98efd0d4205cc0b58a1700360c6c40289db13c2265c5c389a719ce128c222866f0dbe0c7c7a0878f155e4d1c7ec805523c14fae82b8a48a27b2a2c89e8c329dfb173477e53e9872a2c3a9edc4170aea24ac16582c910b94f3e40c93cda70627c457a8a77032e208453090eb103a37429c1c19715ae2b843528af3178e4d2c3ff871d15164e0c2e48a9e9ce30524738519385621ea48c953cb92120bc29e3c2b90c4a36ec9e2d2f326194c0e30f85a706ee04e498150df8146437a981c61f26061612909c17324254ef63bf8385107936de15c833307d24ef427785f91b6e42429dec551017a13f49a3849d097e1eea9dcc00700e94ec619981ad04294ea619393a1a26e2714006538393322f1c67393090ffd4dde287850523754dce64c87f521f94d3e15c833310a22d2c1f453098c924c22991c37918a14c5e53185c914c94c364288b98a6132c044ea52f382d61a549019346a57b0cfc0b983f0a50f21440b58b98a5074f345274caf804a22044af8b0f0a7a32ba928c2332619132e2658b9a80cb019400652158a021b7a89fc1990401444e4f1898f13b6265c0ae85d322321a2426e8dae991f066435e85811a32040c6474f41863e118c22f8e8f138a3d02887c4e70d7d44164f2887513b62e941b69105105943a614f90e899cf1034673823ca03b095c89f4d118c363f3c4164c71883e1d7c35f4bd582b61a222bcc997174a444a181c85102e64aaa155c8451079042e09b810b02e907ce30f9088832f2074410881915c22bcc57a8ae9032e2bbc97581f30e2e06c454582ab1b624c4c1af914685571e4488741f3903a2ba4570819715de1e4440c8af315ea4bac2eb8dd91ab228c418187291b1629dc18f920d03e647dc75241f38f22362c53b8a9f03e62f54565861118e2338a0f9c7910d5a3a340f98ba5135a24ac90a8db0832f1c3c54587110f7a2074574881915ea2bcc2eb8dd91ab2065c2bc8a77063e483415587e7a3ee1612155cd590bae3764579881915ea1c44518881d0e1e1ef40cb8ae9151615e453b831f15c21ab454f85c90ffe276c4f08b87174a21c44d392c10fce2b2c3088f25105220b43a087530ea20d7c36a888705b206540d588f900aa42bc1558fd91be64a0c55747e795e61c3c5458a9f0b921ffc4f188af13b2304c6ac85d71bb2206457a8711103a1ef40cb8ae90af229dc18f920d15c21f9c3f2901d155e3a346889272a03b214454f85c9063e28c495e865f142e458434f831b002242bc0a58fb580ee02ca2bcca3115c21ab41b283171002276c5d288dd105617ec3a087530daa06540d585790b0a2a7a2bcc36514620c5c40089db174a20ac46e84e713b2304c4f0894d15c2172487f8611004a220c4af857900ee42bc1918a170022493480e81bd081e15d47da88648af32b2c2e48877155e40ac50b8011249e15e480e4bd5863e48bc32f8bd50b4a458404e924188be003291ed287140a175453c47e790a20c7c2a887e70a962d2c74783e8a4473a3c17f520d805648f28f7c55100594646911933d282544ae18b831913f507ce3c889a3264226fc4ed8e8703e62002887c9f113e6335c5e389c319de1ffc23f87c4a11f186c30c887e9b170d946c54f8583623e1436a5083811e00327dac2cb12553e0e3648f829f4b1abc36f42e98b7a113c1748d8e9dfb3b6c50b443b90d6257c21d48918262224258cc6b11f49228e0e08efc8b3f16f418d801100fe20144ec89e3182622bc2cf8891825202ca21dc4890916137429f419795c22ba43568a8b14622bcc21d8a490b1e0b0c18881c3163220041ce839b0722276c4f089d9139a21c44d38b1526423244177879b0892011c9648031111e218447c88a3044e22440cb8089055639ba7aac61f21713566363823c9a23192c6364bfd874a00e25cdc45f081529fe3f2869c94471a641ee869a930b0cd495748778abe34423f2c62127411f4e1d290828c93187c2c245f383664d0a248c88b11e60aaa221d3cf0b8a29fa220c40b00190dbe7b1802c85eb06ac00640ed9002276c5c38a9f1fb22aba05ec40d01da17ec27b823d017a1bec2218629173502f640c823d06de03b42fd881d104202f4220800909ee17ec20686cb0df21bf437f843127524f2c1e887e516964f145a6423d903203b411e881d092108f640c82f50e2a03b427b89850fa620842f9842b080a0024365836f081a169440e83d10c9208f47ac8d58847b17ec6f5823d06be0c949e382da85eb206441085f3085610141b7881d10ee20744c288210be61b2c1b780ed05ea1c4420685fb2752288c00584f717fa18940168b4b056e21441f682690d2a08fc1468f6297fb13dc9dc47e58fca4ec2511d3b115e61f965118bfd0fc93a16548853914f138ee3528c0696172c2c53b4df58d5a1b8a4c2c0ed0c5217ec20689851737207488e4b0b86ca29824c2c4312419110e37d870708851f4e3868719088517b65708a3115d229dc5248a6126da2cc433f44918bf61106206911c880f37d418893da879b2c2c86b43c797521ffa1b7c5ed01db))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea63cc87bf1e1a2c3a32ec12502c10b8e2e985cd152107ce144819103d5066e131825f0429065e72c91591c8e19a43358bde802f065c0f9872303360b8c00b45f5874e2ff2171cacb15de2b5c57a875515c21a94579833305c62a7c6478a170ba6406c95c89db032a2e946db45978bf6319a171c6110b8a319a00bca7703362b2c0f98aef032e2b5c57a8ae10d4a2bcc390872303da0b8c50b85d302ba406c18c92b913b6278c0ca8997115e339c00b8aaf0b2e2a7c3aa8c671b8a17ec1af858b282601549f54597a036276c4cb8ba50eaa0c6489489d918262c544f089a713862e1c35285d3257206540f6855f0c2243fc638857d16da20c4663805506be195416f91ab0642292200bd01b13b6265c5d2815d0eaa0c6489489e3131e22bc4f089c30ba61a9423b85d70b1e165c54f85890b0a01542fd80b51062444c00b836d1e1d165e18c85d30eaa184487f8c71198e21fc44190e7130621f432e801725850b8e0cd8acb032e2b5c57a81f315de2bcc391833905c6276c6718207153d15ce8f091f685c71d5457086a5132e2e946738b01153e1844414419b83e6065c3908af303361ffc1718a170b82173455785f5153d0b8e0f981970e422bcc0cd87ff0b2e20043918f55153e4cfc2d98aaf1a0e268c1838aaf245e29245778ad715ea1d5457086a508ee1ea44f889991a122f042b9841711d6060c17182c70dc22f9c4308ee68f5305cc4148db70bf606b434d854d255d165e4008a7710aa3dfc18c8b5d1492285c54f902b0b662aba0cdcaf5032e2b5c57081f315de276c4cb8bc11a1219dc3aa86a50bae066c1dc8ba5105620a4126810709c63d2430e419ba0c62abc57a819715ae2b840f98aef13b6265c5e081950d4a339c4f2887513c622bc4ec8c1313c2269c4e18ba50cee1d54579872108ee1c8c0f68a7710aa43ac5ae8a61153e3a342d98c7116da1ea450b831921fe2244739859700fe01ec53f90f7033646ba53fc87f1102222c4ad87990a7609d2448c67708ee175c3258891048231e40a58a7e912321fc440898310f6196c00b88908f530ce400c87a90c9639cc2cb8077088a414c06547a986721ea4854506393b6341e0cb81f30e422bd456b8ae115de265c5e086a51a121d5468383b90bea2a7c6388f49974a20ac414824d0c3624549ed887e9b6f20ac1af82d69a0f065c0f98ad715ea2bbc5d287550bae29dc8758dd8840f42e40388b01040e47da647cb0121724ab498341d183a24a2a2fac5f50c912d7630f8f551e92161403984991f112be6089811505b11ea6310854d0d3107ce40c81f2847b206c53041f3832e2b5c57086a515e62bd411e871d151607cc56585cf0ffe276c4cb8b87174a339c9e687a9153e2d742c247a98b9e184420e8c33105a16040ca835f00aa4b120f9c23d0e3a2a2c0f9864b032e2b5c5798ae10cbe2abc2de87a9153e4f3457c88050c3e198433180392172285c1898a49125b0ea44964af98c3e2b843528d068f5316f49ae8cbd265908f657a81f3032e2b5c57086a515e61c9c518882114c236dc3d48acb047a2b2c5308af3153e18446718c8f17511ea656b8ae10d4a197c330866310a2154c557803905621ea457c90630c3e1a8c0b98a170b8220144ed899719ce1922831caaf15c2175c54f933f1d1a418c4024af986360c4450b8a4902e60ea457c50638d4a276c4f089d913c6265c5d2892b134e304c75c8c711b5e0b2c8318417105e0da482c4db79042298457a81970e4e11dc0f9864b15ae2b843528af30f7a29dc9c1934b06ca262c4f889db13c227644f1882d1056265c4d38c130ec2339c9528acb21ba36dc981cb01142d4a9632f8649155e298457085d7153e4cfc74690628f530ac43a08dd10f524d1a947c9e121bf269c3374db78ba6331c0ae86150c2e36dc34350dd8c961a9454f933f18e2184483b86811b6f22044ad853d0a0a48520f9c81903e53676423883d07e205b45e84b5d866647dc1bf8c5083e707cc5658b5d279e065c56b8ae10d4a2bcc11ec23d2172285c80d8d0793b6265c6738584847b065c57a8ad715e617ec8fb823d0ffe276c5d28d471d6508f65658af30ba6285c5808071066a081e8f0823c83e72d7441093cf032e2bcc42881f30e4e0ae442881f31516187c57a8ad71eaa0ccc50b801d0baa341c5a5881d0aa23744981869f02d60f2c6ce88050626292486f8009040d367657086a513b627844cb89a70d82367464e4d0790a207cc5458f55142e175419982b90c3e4a1c98683e902e2341c59589e1100a0c4c52483a918a20b6401c802d265212fc2fc4d0795ae2b84352881d05ae37446834b5d9042298457a93cf032e2b5c57086a515e62a7c5ae8acb0b8a184486e4b5d953e065c9e78b5d251e1c745458af30b924a9459589e1100a36dc9a8cb4b0aa249ca6dbd3cf05722144579930d257a05c450b8313149220746db934d805a06b498e52a5953e2b5c38e8a8b083a20749a8528f90a24224393513d9dfa21fa831c6a512560b24165899718e2186c43f895327b621743d9906296bb17ec54f882114c22bd49e7819715ae2b843528af316ba2b2c2e290dd99c6276c5c38ba5105a0d7c647871d066644f2647cacb153e2bcc67189db174a3c9456b8ae10d4a265c638836710fe24f441489e1134e2e1c4ec85c50e4e28c423b8c8f21ba105c77e81bd0592) (q (ReplayFast.packedGroup 6 0x38fe2d78e3ea23f174488f409d800e0272927c5d5249d47761c091dca53f0ce494f522b8ac248aa5d5c37b1755232e2ea88caa4271ef49e851298ec244a271fc55f1c7d3ec62e18fb08d1f1a3c909541788da16929b2c13f26c94ede2d993b6a49b175492652cf9bba4b3a8f3c1c323cd071635881c4a3271a448c954158b92201293bc46324ed4b0635692c0a45f0c8c917518d8bfa46320cbc323032d4d762d8935ca7630acc9d852f98efe4be28f6c4fb23d9411e2db9046a823078c74153bd908e4ef2a07c31f187540d63fe90349fd313647f450ad8b0642b2849c137212542561339094a2e70cfc8b950039e16108a0aac39502aa400aa06c1550d0507163cc81c50dc1502e3cb8b0e8f3b1e740e49320a8072abc5308a1714ee3a3452482c30ff632529edc4ef0f114e460d986d0a1931d0c86445ef903217ba968c7f31b9615522f7c5ef25a22e8c405881110960c949c852d1a5a20cdc9ed527594c229dc5658a1727e6292451892751d6d500685281b1043e086c15681eaa7f32b2c3088aef25f62b842af8a17103a4fe457492eb12fe1fdc1648d0b21a227c44f989eb12ca26bc65887370e72016c26c83f7044644f29fec1b12825325e2b58c96a14b06ac85242f580c60bd29fdc4f70d9d4fe656592eb15d21ab48614815867a20529fac25d0fe54f6e9ed8af4a7df06ac59f53db94c217bc9ed93ed867a20429f5c40d25ed4f6e2f78bf7153e285c565861114ee23744fb8875230629229e7c2c314914f363568ae8a7970cf46ee523fa47e28e45328a0506162a445468a651472281475b891f19293a7e2d8855f0d4a3a7a9e3c32510193256161830b19294e4619d8deaa33f04e40ba4e9f9d3e467a9c1c9f710ea460a9b3c2c30ff619fa9a2c345142d4b462f78810a33f157c35288c51656107471d92d10d7e1e3c8cf410d95ea184454f404f809e043403a532b868a2042673c36519cd2cb63fc8b2d05b1496627d84f30fe517be40c85ee813b02748574f539ea615ea8f0c26505ad33ee4208bd88bdf17bc570494392ca16023f3d2dd15ad1f763528ad68bdf33ec2f78d590b0a1f9c00b85ef0e2a1f7467d8d5915ea47dc906833712852d260d991e10da917be00b85ef067633ec3ee881d0f0a02f43248585101e189c8fb8b4910b117be67d80170fba20743c280bd0b0a16240359345066e2bd43139345169647dc56c85ef05ae06540d4800d08161114577897f0dbe268c4cb8bc115ad25fe3c88ae88fcf33ec00b832512fe356490687e692ff005c67d87dd064a20743c280bd0c9249649128b010b0a16245ec897f0c4e216499590af26ce028c7a085a4a6cf00cc1d59314a4b320743c280bd0c921c942c28bd90c4e47dc42c81ad24b133ee57a881d002e33ec38a87130fba4d9a9b5c51309d2155a9b3c3cf15de29845188ae925d61e446c58fc114ed33ee57a8cfb15ad4cb69cd897a99f71f7400b8a6119f61c7c40e83cf1f824cb2962c41d151533ee3ee8017103a4d9c962881d0b4a11149b58acb153e2ba43378cfb23b54dae3ee881d0e4a16942d3809f1e824d1299bc25d04be0b72962cad7103a1f7400b92c50e3e2a7c545841d266d4b163ee881d258a005c9b3cfc126894cb657792dd8eaa2a7c54592dd14ed47568ea8828a5c705ac01c52c5a58a2bd296ed3671a654ae695c8ad6a58b298456b87dd002e4ae63528aef153e3a345578acb25f61d5430890c310520b0c4f88a49133225941928bc10afa4ab60ca92a580aa0b6a3eec81d0fb949d648f867ea00301c419e9000a35735ec040830f279625da5f7c41d05b20b5c02a819517dd40ee0c6800c8fbb2bd43ee87db017a005c425884d0e1a1c6c38c92750b0a16242fd805514622a2c56b8ae9159629dc6a389f111562c0450b80110ba20c540ae80b48fbb2b8457a92a50fba005c3868ad90e361c6456b8ae91ba24ae45578acb14c22a2c51891ab1c420c9450b897f0af240ec49089a314ee327418a92ad1d6d46ae2278a31149219bc8d582c31346269c20d8411118a265c5d2856b1e4a416281dc3371c4215e44d18c9d036e2d6c81d8f80a57329845188ad90b4a111469d8bd914ee2cc452452ad836e0e3c7c052a5802e1c343ee91aea4eb005c38691af8e324d02887ca9f15162b5c20e92e28fbb443c30f86990b0a1f7405e4d69883a0d946b4510f802e1c34887871915162b5c54f841d25b946ae3d9899516aa19ba8c5c0090141443e7e08016a1ef16cc54c4b978b662e5c7ec4b499692314286ec081061e0bba861c611231523ee161836521d60e4447d4cf9853a1e6467c506383661b52829c51f099d3236561815d141d239e0d893ba84db0e446464123877e0f04136812311cd3e16271910e9e9306b4a0944418a46147c220473d8e7a064a787c3331f0933f63568cfc9e1b2b4452b8a6d01f628fa773c13b028a032a6dbd36b105220b48c3875506ca29c25fec33324e9290e9888bfd1485342608189149a0f0acc1f34b318cfe2cc46484ce78d4a184441689f1133231c44f5890d12ca170c20e8b51218615ec2c087610ff2158c1aa835301ee060489e4bfd858624aa498c74f12612ede2c5897b05b606a48fb4b5d8dc60b9c463474ba7c640fc9768bb70e9643ac53291db14d529fe0b8869e9123024400640179032005a418c9a713861e6488a826f0f8d) (ReplayFast.packedGroup 6 0x52f61b08880a9771beca324d69a1d6293a521ca4314b524e63c88a930ffe1d0c87189db13c2265c4e189a719061f1c58f8d69048e07bc49c82a6a973105c82d90d6a96f222c1b5887ea47f293c91f8a9ca96b2aac9f38a44a92b1c2ca4a40c187da03041f454b38e06005aa58c32d00320aba8f8d09523e152be37e89a49b530cfc6d454ad83561b52a55c15d0616415a7f4c1531bfd2d0e7c38b431fd14c3e9ab8997174a20a498754a989c6137434054a795ce1a9c56a54a588c2102a1ecc3d907ba42ea8abc1b31cd93dde3fc83549b1f392c3f64b2f86460bfa2b5c44f010235ec7bb8d8f0fea1fe42b587970dc62ca41cc8b2e9f6b14e48ab4481888a12047da54a3856a06b410f54a18ffe2ccc6d7549f96962262a4ec33923d52c86a318d510d9e50dc590549ba442200aa4cc6c701794bbe9778aec9e7f1d0c79f87fe9a5f059c697549788c21282a4ac1d90de5524e0ae8a0ca4af076c92b549193322f02a47c1790226045c2c34573a17201c419e8573067a2c0405e88109fcf27c45d289711fce37eaa46c33b264526864d0900a9d6f2ca448f8eb6a9170b0c4d449df8b76277a7c7cf8f0f8926a622781c3061e02044d48c90a10b1ec4842548988e25192a43c1db065e52168ba8d82a63321044054d639ac625ea80aca51149e4c64519901513fd520e53a8a2f15122b2488f8a14a9030cf44bc547f937e3512a3ecaf902f1432635390c89b1336246a2547b98a600e2a3cc5210a4a1bbaa3bc28705061bc2146c289051a1bc2a3acaef197228c2a39c34312f151c6235840a9c9329dc7248a30a8df51945ef8b3d0de151b623291d8a8d71c1c9bc54698dea1bbc14887b6a8cf2bbc56b874315d1519637a916f0ddd518e28f851b0ddd518637885230de945c638f834522e117be04e87dd0cbe20842f7545f95c22a2c699caef1a662b5a9a0c6ad0e7145462af90148fbb02744108fc10fb93b0608983f09643269459086ce934b1b4c13286ce913306cc16e4197868a375a04ec899104217bc33586690fce20748a8922726822b6440c8a9f00722b2c9ab8785066e3ebc40880bd134a065c04e83a900363b04006845f094651768bf840aa6831f9ca2e9151903a20649a087e722a2207440c83cea8bb0cdc6ee545b95de51663aa8ad6934b2bbc57a861110522b845188a4913e225fc4d2545789f61e2aa21d44315c151160f5821ca35f025c19894451c8d0abe1578ce783ae08723f3c8210fce20648d7945719ce1c34a2c4ce7a8b21c646735459a7da2b84408830724ea2bd2a2bd4530fcd339e53093f315c22a7c53b8acb15162bd46738ad6a35f1f9c40c8325103a51548d78810a8ab0c943868810a8a71c6c5c254518fe61fa414382baa89f009449d8422a6931e1c3674d978952129c27885588fcf1f9c9a48821103237aa3f3cbc32692208440c8d97003a51343f34d9790b2365c3f3ca6115c22bbc3f38af4a89b1c5419d910ea69320649a4544b96b62f7c5d94fb59f6a16b2a24c71f2837506c54f517b875a45eaa23c7431971506e56c8ae115ae2b2c5778a8b28362ba2a22cbdf0601510e56b8bc115dd4bfe0d892fe9ffb2594475857b058e0b147fe54419ba22bd2a1fc2c710c9508654f9421159550f61d7809917652c8e2af8b22a877018c0468052a8731de45fa54378052009c3c55435804e06cc5a0543395c229dc57a8aef15d2292451892eb12fe4db44d08cb8a8630cf4a17d0a721520b640d9806d005950863088af4a83f1b5405e86d0a8070e5c14e83c29f4b114c7d249df889e277a693c7c71a4e0f129fcc61325fb05643414bd597aa220296ec29d0f8d4ae638f932a9ad31a9460386df1cce114c21048998ffa208444c4c85888a128240ac3f1050a0faa3eeca610fba206457094210bde2a7c7468aaf0c96205464283251bba20749d24c859bd62b7619d8dd6902b212c3868815278e285c2da8c848fbb2b8440c8aaf0fba35a453b8af515ae2bbc1b292dd1786207456e4d69953e212c95c93c70e32207453b8af515ae2a2c6b48ae8a573157c4258a771492500c161881512561c6c480867f1461226644c8af2a40b18445c38ba51842359a887c1b1214a2dd610f821b050607aa47fc15d0616325447f905691332b8444c942115c2298440c8b7515ea2abc54f85ef0c964ae488793cb27f1443e97e8aee96eb29844268819240a3ab45ba8719103a443c57a5205955e2a7c2af85ef0c962dac38c82f714920b0ca0f4c859492321450b4e738586481244ccae114c2226440c85ef0c962a7c5578a7715962bd42d786b10d5e1a941b28611105a27c44fa896512e2263c6b38cb126ba39cc340803d1fa6001244cca61153e2264557542d9032216244cc5ef1596192c53b88991cc950ae2f68aeea853018c00654278e861e442d7855f1a5632e422989c1138e2664475898f19161b04165907720b5509665d8ccb192933165c38ba51256331459648998b5e18442af88dd13e227d44b2897111d6263c6b38cb11de20b2c16490770d0621740ae889900b94b6687592d91051508e56b876d15d150863568eb2a83f353c2278a8a9ab71fc46ad87ea9ff30d0c7fc541d942e32ec524541b8f2243226cbc3451b2d506627a8558a7a305a434e4dc98aa6372206ec8b501b92fae2a78beaa5fb4eb497e509d9e3e42720aac5b902a9))) (q (ReplayFast.packedGroup 6 0x1c5c03b833f0032023485d814b02e602dc57b8c3b15962a945468a9b151e40dc65e87fe954b2bdc5658aa515722aac900864d1a0240da552c7ff13b627645d28c13154a542456f8aad0eaa2f7256fc7ff13c6263c4ec8c1313b62e1c7f79037088a2aec5588d671b321a2223acaf7153e2bcc5578e070ffe32f47b0408d814e1c7c03b833f003202340b38dc300da11d454ac445153e2bcc7f78aae92732bdc5468a9b152a2a6449c8a9088eb0514683805508ea4e6c21392b1094511d60a28d07028e1c7c38b871d00ee002c78b913315ee11d4251852922fe13cc56f8acb22f21ffc4ed89d9170e304c8c68a8d206e2a3a8c6caa12a0615f28bcca9b15722aac81b8987231911d6005814500ee316c6208adf1e2e11d2550c5610abe2a82899c54d0946310434d4f17834a339e1c192e688eb2bdc4298a9f15962bcc1f58ce306be541a053d511067e00640538035012a024c0b39401226611d4005917888eb029c19f81671b860064a88806d006a02547c9809316ea06b4016814505aa153444a8195226650045e18af72886206c40b931e814f544419f8019014e370ca13950502da2f0c23a803908c6117428a8f170956001c0478c3b16ea07ac0ca81ad043a00b415c8433288511d6a139511067e00641569173043a06940eb847501224902053d511067e0064038806300da02dc615939b285a129c22e845f0072029c1568ce69857002c0d290a5185600e478b846322ed50b69cd8427169600b4159942caa230cfc00c870b2a1e544401c8465284e12a4031851917c62f8405355118e160cfc00c84b7011a05140b3800d1b86118403684a9094e13c4683cb4b1a0e00b2a87c1d9055a0872a86c4650a821292a84cab7158a40dc5544aa595662afc81b8aa4aa0f276c4ec8ba51826541c5568ac9206e2aeaa83cab11059541647387172801510e5578a9f15e647cc4ed899728862bd2a81cab10bfa2aeaa16d42d043a0f9c17d81eaa85b00dc01982ad043a2f7c1f35427867e00646e184a9094e05b427893a796964a740164c2d985a00e223ac1eb006e00cc23a531f95d22b5c909caf31487438c5214f17801a029c783c1a503a6086a23ac4750012029a77dc145076d336623092b29287360c0ed917485330a641c98f168fbb1bf436741f594c207d45578a7715de01c402a8a3115d21f7456b86a70e861f9ca408ae10bda25fc67d8d8b15e91f9e56b8e8d153e4b149d3885e8fbb0cf45778ae91df6450c5458ae10bda377c71089a310824c7a0faca7715de01c402a8a3115d2336453081f50fba2b5c77d87e712853beea4091690bd91f9e19e80710fce1beca16880c99b32b2c5578a7700e22a7c02a8a3119b22bcc18b8b970c2217f477d4cd980e24bec5658e8d155e29dc5778a9f00aa28c45748821157a381c2fe8cd915ae1a9c3a1857d10be266c4b08967170e105c60988fd165626247b386c120ee3a8c82d4cd980e2208453b805514624f2c4a1ca9f15962af42fe8e0725f62abc5778a8b1e0e3364206894313153c1e5778acb1c0e540c9d247dd80e24bec5658e8d155e2a7c02a86b70d4e1d0c42f92c529022b843ee8e07284d07d65658aaf14ee2bbc54f8a3115e60c5c0fa8b971e0e484a453c04102062c7208ec11d086e272a08ec073004e2a2ca828a172a0e29dc08e8a490616542416e92ff035628c400885870bf635cc8e591f702222b2c2e8815d139610c436586cd001a202c029885900ee02cc45388ab13161a0c344864b1c0e14a42d2809b088a479c5708b391d06542ea3b87ecaa1301cc0138f74823b01cc1928bf705b60b64365811d0b19541e19b8dfcaa0b065c00f91f580e60cf48fa80cc9f6319dc5578e071f61540e15286fb0da61b3c0ca8741193e270446d915b27da285aa80cf07153d53fe2b08abca00b259c5c3894d131212348028688a9fb26344b38a9f0b021a2402a814b01992e2e5458a9f0b92172c2e18af3142e2b2c19e8b8aa9f70d147ff54f986763ffc2f74d59953e161440891431ab153d633b858f157a381ca7a54f794ee19dc2c7881b1042376457a8e070ace53d63008d02a9e729dc33b858f10422a7c7468abd1c0e53c62fe8d0291ef05fc1378247039a23dc15354ef866647aa7f2ce8d1fca2abaa76c127024a0bb2a75c24711e953a685c8a1689ff13fc39b4c7f839a020c63f54e794ce16cc53252c5953e4b1456b54e58616284aa71c2c710b909b6161826ca9c31bfc7c854b98e8a322ca5c89e6a9bf06bc5a054dd8ea21d4c44154db943a0c6c5004feb8eb63faaa6cca970b662a9a764c2a5037e3b241e14d41a47e4b846a054d793e220a2868c40d21a15356477859ca7074e0c46e49a19342337281fc77b0fd9281637c86ee85c70b8c50285c51415297e52d8a5714be40fc633508f9e3e423c84e505f858636947d28c9720be21740e4839b01060bcaa66c7992999534e0c881e4a9a31a9c8394c2f910621fc432905f01063de2521cad9148630ba49cc7ff13c2269c51c879d1271095e12b823a925f06c419c82d6919f24bc46754cf85461d243e354cd839244524cdce0d1336322a714c7951c51532e0ed929a965f024c59754c98e92531e15087c6a0bf222c42e808320bd531620692f0a987106444654c188be1692887c019221d52fe1618fc69b7f36fc5a04fe58caa3f9257ec30d15f9) (q (ReplayFast.packedGroup 6 0x5245d940eb813203ac5d98053265e019c5a94cb399661f347c84f939016212c5654d8f9cd2308c0d582d3001a3b34a32803908ce1eb4a3b8d8e9d9b026c76685a69f1f38d45fc803523a111360e1844d0f2e1b9208ac115026e05e27b7d0a708662c026ccc0a1028e169223dc47b170934d62d485a5028e366223dcf171a6a1c5438f8709108211ec6b98585081a205c5778acb15ae2a2c5708ae90a7225fc3a18f8f1b5d11ee4208f6f0b4a192c40b8aef15962b5c5458ae10d4a14e4574897f0e861f144e089c71332335c4c789e70dbe1034780847a9edf00ac7a688350b093c9e628802c9e2f0cec4074e359ede169a6ccd1d10142161c004863b087934d638d8d07907e202a673c0810b7640da65ec81b15e9320640b8af498b7425c70b456b99ae25c448185bf0ad530f68238abc986b251c6099046985306cc0164c1da84a29225fec00b17eb063471a4afb83b62da255bc77725992a96224844d16212a5630192fc951f0fd422b4a43969e1f1c893824703de49aa4b1cacb0ba653a249cd201153520ee5588abb159217f454e4497892e007a409c6b51255190e02a897a8b5f3e8c038883b1f321656219858c8a831c24a434513a55a15fa27aca6111f629da23ac5f9189a039c01c81df00190f96a3184ce87b32a7c746857e87a72f8c58183ab16790ace230842b094907460168baf17e903063528cac814f1c5ca4e409d8e2e47aa046c08d067e00640648c3d152a36a402a807100c6052c0b380a701820acc0e883d307b213d423a809d002e0f9227ac2b3011a36a40b38019067e1c2ca87803888eb11d41f2cf93094e365c27894a300590f660468019067e032403180c11b52059c15981d107a6029c0a5807100aa2a5461e800d08c210241ec83e508eb1c7c23a43e5811a36a400c833f0192018c61e8a9500e2029c06082b302ce07441e9800d08c210241ec909300723f2415684451f262dd410e9401035a0b545ef916f051200b41ae84f50e7e2b647038aaf1596292454f855f0b5e4f9c53043d9813a005c84891811f250f4e92085aa856703040468c2507b2030400c833f011a032403180711b522a5461e83d3013a005c1f282b3005a150425f84ab09ee42421f2c3d9011a006461e833f019201c404e801700c62a5410e9173031a00340d6845d256600b21ecca9500321c2c23284a90a8200b40d682b322e50f4e01b808d1b52059c19f801907a61c7c912881307b20f94980944487a7029c0468da90296006419f80c900c601c402a8c3d08ea144ca4e83d28a270cfc00c82b90a9208748b984a9031a117400643d395ee0f4a23acaf70e2e1c741e9caa515960f4c3ff89db13b211d45c38c13231a2a345478595254d0f4e57b8a9b15722aac900918d0c9a258a060c08d00320cfc064807100aa30f40608e030a42145c385871f002e128c20683d288eb276c4f18b87131e46343418ab115390f4e5798a9f15961714a7f8c1c818302346d4816700320cfc0648063187a19cc0e89241003202346d48167187a03020e8c1a503a200e2060c5a90ce5029e00c833f011a03240318071152a3c5c00683831b52059c053845d00720ab440c80c123660a3c61a40c1811a006419f80c900c601c454a8f17001a36a40b3845d00723f24156845f08c230f40608bdf074a34d48b88215102e065456b8af724262ba2060c08d1b52006419f80c900c601c454a8f17001a059c22e80391f920ab422f8461088a0e0c61e83b9103603044218e0715ee0f4c0ca81b1102e2b645748ad71272290c55094b514b90f4e00c833f011a03240318071152a339a053c019067e0234064806300e22a5478b800d070630f4053802d035a4b9a053c427094e128c38e945c811b02346478091152a0f4c78b800d08be1694a8880a70e3e005c0468c8f152a0f4c0488f17001a117c1c18095012e006423a80390ce20ab442492bc88eb00dc28b81eb09464ec4213802c87a711d41e9808d012a024454a8097067e006428982ad051e08549d881a5005a003421384c51735144e40f83b687a711d4053871f2a22023438b8c8f012a024400b871d067e00643c28513001a0f4c0d2840d26c24cc462d81d100722b6454f8af30c86149c3328acb19c6276c4cb930f15623202289ca95011a025c6479511014e1c7c00b87170032002c22f85130946109c5a5802d035a4ec49ee81ea952b0cfc036816d1b85144e9b0840b09d2144c2684475811a0254048833f003211d41e9845f09464ac419f8a951b8605b49d34a95867e01b405b8d0687a700340d281d10072118c251854107a511d66479511014e1c7438b847502e62bea52fd3b1005911d60468c8f014e1c5c998840d0e3e544404a80170e3a0cfc00c8dc300aa01b46838427273605f40d281d100722a7c579847510a62b2c1f585c519c60dcc60e8a5f185227643fa85610ac627c455d8ab71dfa3c9a23ac66522650236a8880a70e3e005c19f808d01262b7c5fe805500da02dc23a8cbd152a103454f8af3155e16cc5508c1c997b151c2a680390752341a54ac019014e2b7c38f8077152a128a23acadf2a22029c38f801700ee11d25fec08d15be5444053871f002e1c7438b8077067e00646e1940f029605cc552caa5153a2bdc5498a9b15322ac4633408d811a2b7e0388589217213dc5fe408daa22029c38f80170e3a) (ReplayFast.packedGroup 6 0x13dc34f50b588ce1bbc37a8b1305223d12840cbd100e63cea615c019067202540488c2b0019414e6cb8519095140461868e76a0130254048947b00193ef62d1814728c93eeea3c9465028e16a2790c7491e413e4e02d857c90773ca4192883a97a710742e3853917a6425a7bed24907cd23fe19e91f500e223fc06480cd10863eea777c33d19e2391c09d947c9dd3119c6728ee90a3251a275bd1df1c013a2e7198df7a39a1bd26ebcb731d32025459c4d91960611b40ed86ff28c2532c8e2800d1b02470c6244d8f89ee0b741e885830c8135e634c86a1022e05d26b3cddd213612aa5d4c05500e215f454f49b1865e375a3b1cba9100100fe199932280032e945c38561202620a42bd8251020613944348025113a24ec4d8803f00ba00040208fc7084500fe5c385610af61394489841d0ec60174020803f12561ccc9154d63800200fc9158f670a13142425c4d418b0e162421c86449a43056c07c83c4986b30d44ef4cb3854a14e4008815d0d12262c4c688db1296270c660848b0dba40224e8d4990c9123fe8fa8573160242e427b86448d0b403456588251e520cf419d8325201a1c045b58a1714921a142dd858f11fe0d24a7b48ff9492298416189d08d0b3504342864b1e520cec18388ff00a61c045b58a7715ae28c4557815d1626169c54580770ba200440598cb311511a16794909b11fe014c3808b6b1a42350453b8ad7155e0574342898919672e9446e8cb29abf311453046858d061a142e8852919ca2a2a6a0cf29067a285a690cf29067a285c3808b6b14ee16ec794832511fe014c380815d0d0629244c48ba5131625c42dd88251bf611144148e632881337e1b194bc991b32345374ccda3f600e2659ca611913351c622c81f15d128f62b394f4941729ac51e8a0b192a29524e8d3f3159629dc5248af5155e285c53089d11d6d23fe3808bf711fd310e6f88af4949725ec0268d6291ff1c045c288fe947f208455e48ffa0222bd42fd8a4b147e18046218f29067a1c045b5858700aa2abc50b85bb14ee292447f8dd8988717ec5258a3f0c023ca419e870100a6311c2c3858500d601cc00690811b0a308ca3d8abd104219ac7de4be9a71a162a529c00b080a3112525ca3f2a0210fa523ca9f140f17f455e483ba02210fe380843f27da006c806805316d628fc503883b15ea29dc54f8a17157a171c0ae8561148e23744148a61103e5102523ca9f13e227d44b2898f0af61a24962852919c9281e51f870116d64fb44108a0715ea298453b8a492706285a503c10d147d10fe8068acb155e10fc410900d1c0e206c503883b15421c04806805325f62bd454f8a1729024b146b3911d12c233347314a07887e208440d900d10761c045b58aa11c0e28fc53b8aaf01524b846818a48887f40343808b6b1d1a10fca4092e1140e20647038a17148e2a8c5358a3d284a2952523ca171c0e4b845238a51149e28cc52594f114a5291e9708a771c0e30745574a078e022dac029900d1d1a10fca408a3f140e285a51fd00d1595281e91f92e115ae2bd453b8a4914c218448c182c31f8e248221fd00d00a61c045b5843f067a32245658af5147e2a7a21fd00d00a61c045b590111f26281c2228e63087d281e91f82f7140e28fe30892c514ee298497b8be911b9281e5448a15145e291c54e8aad140e00446bd8eef091110fe21f8a3f146b28d485a8a46887f28fc21f4aa198862a845464a3fa58a3a345748a6115ae510416192d2887f28e451f8a41146e291c659841d087d32ce6fb8a4696a7403c2bf8a079512107456a47b58aa2514204dc6072239014e5ed884b00a606ac73487770e821c04852833d064a2d041e88b6b0f9a026c3da847180e6161a04dc11d0da64b842068af51596292454f8aaf1d1a285ca7986111a81014e3808bf700a6026c2368053013610145ed87010d9e1f348de81b70e8220fc2228b53140e1adc5b586d91e520cf4238409b8e022814659809a989b2a7c96c8a6098872a846c84b538856118468b809a940f1c04a1a8f6b023a00b223aca071546337c533447188e2208423a47ad94ea181c532447595162bd455e8a49153e2abc7468a170c0e34846bd4471951648ec5248aaf1d1a285c9f991aa84a7088c12940eb9d163812029c70100a6202a04dcc431409014e425883f0e02003456e943516d6014c019809b0052037c899943b028a051c04c81e50de21e94829823b22d6208c7948c4d060e357a04dc053006600d441f809b0e02003456e94350f0e00b4367843509d611c473186f503ca50f4075882280a7026c3808add286a2dac073847500a61e1c01686cf086a4dfc6bc86ed806e0aea23ac6f128c249ba073ca050f5652ea029c701001a019c014883f01362b743769143064a0cf40f280a5006e0a3402980e501ce133441187650e7d026e380800d18461eb404d9465007251bc8b7846728ee0a345a987770f0e1d943bc83e50e022d64033941127da2dac79483071b1e3df42d1916b104611d46afc5fb15ea29dc6af8acb142e4fcc8ce516b86f60d726c7c0530b4e039c3384b538fda1fac4258e4a81371c046118add286a2dac019809b05762d4c84991331d7e392c93447ad8e02003437886f50f5a3a0c04d909322661e1c6c7513381be4e12849c6670b4d363e3808d8f1e5142468b580b496a7026c37681e52542)))) (q (q (ReplayFast.packedGroup 6 0x1b42363ca9b194e1bf437f89d5206a1edc91e802b03661b1c40e881f1cda33ae2188d7f00d633ac76682db068e03c488b4d7f801a08cc6bf523da396494a363c6c71536329c37e903513aa00ac0d986d5017a10c46cecd9d1e764d0c4114d9d80562a6c4ea806b0b0600346bf8191045a3674237855723db00e4773c6670b4e04e434d4d9d8b4a4b6c37b46c79536329c37e90350d8e1b245da8585261201ac8f684fb1b33096c6bf800d2512102c2d2851d09a135fe0c981e10dd636642d44ca795364a4c4ea90350f6e2b1c3b882ad976a01ac1564bb58b0e47c48f64ac78da21b3c0d98bb48f6f01cc31a8586855b2a6c94989d5055a00340d590a50da610e43db86ef0de211bc0f081d503be00e42ab83470cce2d340b58ab98b061a6a3dbcded25b61edc29185a4855b002c21882ac942328442e68a9895372bcc49cca170b9a2a7a171c2e3158d231637e878884cb09940da4789a8f251923b9c6ff23d5110691e8a131536172c5434063a01e181c653404d809a110440b806288830e0c19982b9108e2f445cc81171b390ab694486ef088251a2031c83300c508467738bde80c70ccc026838300c6076c9309267281e504c05b917500eb08441f84063a10e4c8c03a86ff06660134046838318760b5c02a806304ca0694108800d0f124f6c95e84f91032102c222928905ee381c15693630ffd0ab649c8aab16462a6a03ac0750706451a03ac3830666206c156404d8706421c1998741106601d461d82d700ce01343b98bd124f6206c46282ad957235fc1f482ad0406426637894610f6d35fe09d935928dd2ae61f883eb04064264378407587060ccc16c88330706421c03a8113102e2ae45cc86ff1afd2ae61c18333102e0b648f580751afe2be45cc48c590324c8c0d8819507060ccc0f6870b04220fa41c788c5247a4df44ed899715ae32b436286a71506107454b4313942e0c4c52448c595a6284c5228ae515722a6c52e8a870b961a9c16188c4a6fb48f43ff5363a58a4d8a991c709261f210c5d052b19d1e499a843cf271fc713e427d8584917b22f40b14f27866637f45a58f269def40d43ff4e0190522bd2110caf30f4a4c7c1108acb1fc638043a087670ed236ec57a881f14c2421c77b89db174a43ac4148a77021a0ccc6fe508794920c4c1868a1714ee05b45a58b989def2b2c579880322a63bdc75a4e019fc60884565931f14921c143d28af321661fac53b8297061a205c57a881f14ee292453083651c0224845d2881d16f62af27f1c81715ea088442b90870e822b2c5798fe31516454c4ed8ba51b4e48a2943d2c525ed3f8e38287a50dde11147b881b704424c7c5248fe315e5421e38282b909d2088498f8a490f4a2bcc3f6930f036e1bbc22285150aaa3f8e0468e99142e2644557831301024ac47f889d90ff23f8a274c7a500561da43f684e92645088638287a515e6421c94382210ed215443f6422195e608848434ef79d322a2a110d31f1492214453b884515ea0c343828f71036e08843a0932f01d63bdc8754221908a214440e8f71036e1e943778af514ee29248e3881f0e7e29849f9822105860d94075937d06a54e162d985c1153e502450b528790a24a1a991c81f26461cfa943c7a50e0a1bc414b931f149229dc1869286a707403c54f53618c0e2a7a998ceb7265f207c53050878f4a1c14378931f14922bcc84382b914ee0c3414b9287836e247e53b8a49102e207c57a8a611c02247c0755087a63e292438287a515e61fac3f887410eca1d9c6dd85290a96154c56b8af51516421c01c881f0dde2984222928713e2252c5e391bb1efe200454f8a77060e37f2943c82b21d60d7c9438a76874f0dd41d383eca6473a4c7b8531f83b64c3e3828f709c6f1c0471b5301953e181c55e52ff9e8a16b26f4c4651bd1490612a82bc9a0b170468241f59036205c77c8aaf15e60cf460b883f108220d441b8aef159642e416c8a9f248207d297ec3231c8d3fce2c28587086601cc0164dab85861f143e3852f1b564b247f98b0e8123308c2d285a701220254a3d9288a36700648d94f3d9e7a3e22973c0731f110b46168883c99a31ddc60541e5831a0792488c0711e7523162b08de117de107446288eb0e9a1d3c1af8f53165624441a9860916a206049354c2ba3ee42e259ec45f185505ee85c8b0109ee479209ec0191cb2025c668813d02f52c0ea658d9103b62c0c59e814506011cce39985e297770cd41c183ea867f0cfc5dd52e18b721a0a96cc71717d94b4e29c860123a94ae6438894d1982370424452b38e26377421b8e39213612ac3498ea4a563170440152ad866e2e32950c4f90b0949be19282d8a4d30c945245241a5fe4ae456b8a8b0a7238fa91fc4670e0e2c4c7018d96a4271d546d34e79a2b639e4735449782ba1744344420fa7da3bbc8ac8097041e125c2d55201a95215ea79bc0110875228e3c88cb885d3276458a81c3062227844d386e10fee0bbc175812f0d5e1b9478a8c1310e20ba404080831f36217479b88a29cf72e1c73d51df84c20afa8e6c64b198d471612a8218a3871e3c39f51b38aa61c7425451ab85721c746c64d499a921b928cec86529b946362a689d2a30318cc75245698ad21acc4955179a2f2203a21fc43f22ff0cec794517990221c6c42c51738b1245c627b8586a2df119c2d5513389e2) (q (ReplayFast.packedGroup 6 0x178c07b83f71639081e10385ee8d8f1c1c36348ff867a42e447f869719ed46be005846d1d1527161988e59160a46bc4e29288a35f2c142378e59029246ba17dd28107561bd43c482fb24bd52f61c083e6a5134a242d18d80a9170524a374c618bfa107463052d5903a3ed25a2c47b25a924ee499893b11c6222c42e8025168a19442b78ed0a3ab17bc408881913a2377438694990b0a17ec5748af515c22a2c5658aef0e8a14e44bf91d49f6701c47d9547d904249d25dbca7702ba28c418a881915ea2ba456b85ef064a15e44549399151600442e880b500aa27a45db4fb5a13e53e440c8785170a1c7c05e88190c922b2c9ab8e650b0a17ec41489f313862ba45778ae11f6a2a2a995c85910154b56405881124fb0d0442c4eaf9d5e1b121e6cae915ae2bd41e68c86a40f2ce437946c78d8e2f824c9c993159541961f883e902764192718ca77159638c4518501795d229847468a4905862bbc56b92c525a92f4e5778a9f15d22b2c50b8a8b15ae2f4c5184d4388da1bba4c3c687130e32ea686caef15ea2a2c56b85c31a85341e37d8ae0968f0a6ca618e6a964b3a6c3048b2511512bb63528b4695932bb453a8a1515923b345444bada4fa1a7241fc83f13621c54995944d0676405a5b4c1d516d120fe5d6871526561c0441f8e330d8e00746cb483f88f61c54233846d03622cfa38dc4b3240d1c0641f8bd929e2341c3808ae11492341c38c8a8b1036341c380947d102e1c6c6868ad914622abc530948b142d3436683870128fa343440d87190e3634eca744d0d953e52f468654b587224b6a686cd070e322a2c41f8bd929e215c4a5a841d1036341c38c87010e3620fc9f98a49101e0c1c5c58a3115c229846868a16a393304c8e44a7994fa158453c53bd8056009c32093bca9e320fc60b54e99a6a111433f90df120934d62d285a91a6a53560a391d10b1152f641f8bd6a9772abc2b38abca96b51f456b4c1d94c2285c60e8a769a1b00446865487806a00cc3dd409981320032a42d4ff153d51f63868d068d8f1c1c2338b130a4a1b1aa1cc17310a20fc291ac70f28712ef617f8bbd02722be28d2cba5122620b42f2835f019e0d721edc7ed07b61fa2047c3e7234a009c12a835d1042358491a808f01dd469691b82fc870b35c41c291a4a56f0ac495b545d850e00e29f7c173108e0cd41c183f123ba0adc5e88d711f6d41b6358892b030e1b8a1dacd6b20da0ed2155c633055537de6fb86ee90e721cc7664d038c9a340a7f4c6831fd21a027dbc3831daf212441e4d97867606c4a70821f04c2365a348cc17067a33c404b8ed71dde1a442d34e4180da39026cbc1b11f6d33963898ce508ce3afc28c8d969d83002c9f747df87062f443ef8ec105b1511612e82baa87b01b4a1e5443908a35c4a28883d0aa23e62a1ec32305b1019e033800ca7231e0c9c8543b98aa5142a16c33d22852eb64218baca84f30a416b42bd87d60fc414282bc8ab718fc27e855b006e1464a12d06b0e7d5006a6a88eca7cf076c3829484a7bb1c149edc321128533ce57a8acb157a310c6d38cf31f954ec6425884f15de303c53b53a5992a29da9ccc811101e1c6442c4a3d957a16ec51e405f816602d401e805ea077002c003903b0dd21b425f8c1b703862924198939883eb2fc43fe81f497e30cc4723915917e2083a5d0cba11f822b2a5d0c819157a19342c785711086205c5748ba115162eb45188b6f15c21ab4823844f12e64e944d38ead192229225d0c8430e262e829bec13b02720c127abcf57105148563cb92150f894c8e35286ab03994c563de9475146214146a2530990c2105444052db85861fec7024dcf8f5e373a95ec745054a32e44f38d470f1e1e4c3e586070c161bc449a8485036e3302929c32717c9471615281faa22f11bca3c85a4a0a70d0c4084d598bf635646f85035a01629da4c9ca311036298450b82bf1032264a62dc035006e0ed24c9ca77054a05742e38677157a381c34189891326244c43a8f6712aa0d3490c42bf8f7a19dc15f8a8b17861c1ca4084670036414c37742bf8ae211dc29c85c3057e0cf49f687090df6007c56b92c529fa2cac62d42bf8b8614e423b8a77003a285c766898b131a259446d894b13860afc56b8cb71df10afe53b87bd0df639e451894e1067606c43c1821f28ee0afa73cc2a51a8a1d0473c4fb18bde281e5038fb094871d6452147e795de2b5c57487430fcd408e0db807716b5405e7d7801ca00b1d5c8024f6d959629dc5778ecd8a72125a736d23d0b0e3a84034467f95c229dc5248a310cfe298272ac325215e00cc0a2931495f32be40bb4d9d8ac2172c807857b21fa016c02b90169b3318047ab8da694ff214453f4d7f903a471c39f4c0d8d5e39520d1c1a3238a3032675c4610852128214ac03903be48443d88294994f199c8114aab83be37b43784a8788da284e2d286650d8d08c60158231214e0d72363c5a91f7a1692156d0351556284c2df8a8680d72a6c0358f6b0df250d401692930f6e2752035c6c714262a6c94989d5150e1edc7b6923d005606cc65382ad0b121b4c36a930900d63662156c6c714262a6c9498a871eda329c4ea87b719d60ab45634ceb953610c43638a1325262a1c7b68ca713aa1edc91e81b3005652646ce4ca795364a4c4ea87b7247a06cc015881d103e1dc473694e119d6) (ReplayFast.packedGroup 6 0x4e4a0f5c6490c62471c3db85a7027e472c42088091f8200748e9803500660ecc1608725142e11cca4681ad001629840f58215052e0ec43dc91df123a1cfa1d8ca4926ae2bd453b830b1d6d0b068e5884108da1bac9c682312a4d0a564208fc1013610347a68405005618c427884f90b0e33549c682110cca199c2d1847328961c2437582c1052a207c11a9357032a2b5c362899f11c24ec214ac3b1052a208a108c7b71f82169c8cf869a8137305c19e93ed013642e458080710d2e1a2c31892cf1e9a169204dcc1710823d6c04d8197285a007c5768deb067a025c5d9915918b60842576d42d032e305c420833d2aea025c60f409b982e21045768821103e2bd454f92c501362af2abccaf515ae2b849628abd0d4a181c6324aeda7da305c4208aef14c255e439285ef153e2cd452482c315ea2b5c5458ae1157a1d54576557994c2305c42093ed1eb62bbc38489c5204b2bd453b8ad7149228c4ab79025229d55de3a18e16983f307c2d35575903e50ca758ceb11bbd502e3cc940aaae700b48e586992ae313c42c253d585264f52ab7c75521d555b6183880eaad731542ab55698c0e23726cec6071b392f8e3848be2aacf265c5d286bf254620a2ab2c5670cb201fc2cd55638c0e0002ab0c3391f6530b630b8762967b117c2318019167a0324065942902d230b26e4c0191e0e154c6e484ab080a557ea1490830191557633291b49d2b199c74a45238a461eeaaadc6e304f61b7aa58c3231f41433e867882c9a9b172c7a9857b058a0b1c4b3885d129a40e266ac0bd0c910d4600c94b119aa059c72c8e030071036e326860113b627644f18ba51826263c4168251122616e42b3859b1a9a4b8449585e5024a011443f835101b5556642882b92353154c8d455579ec6472aaaac5670b7a2c225dfcf27125a0c9c5ce9137013e4e1c01c8469085a2efaaa9c7eb1b961eeaaa8c3251e51553e15b91ca90f3214459c8879167200e415887ea90270b144095231865a48c23c4c5a90b4a02543c4554d89e61552804c46d08de4022aa5cb390fd948c604b9230aa932e1c17355479d1e4bf2aa2c85116960fac1f48171056e00b2aa1c2c30622469aaa0c7030a921fa2a9fc37317560c7c1d18be505fa04fc1ae82890322095c601413faa7e04fc659553f80a204fc004553d88de169263ec2b523512f56340868309c231f23d4c7970f7e2f543d4553b89ee10f28bad17505f954e637f801687770eec248433f82e6214419f4e1990823862a9bc27d224954d61a08ffeaa673b34a98ce3d131954be16981b32a5b1b348e5858c9cdb1b4456381b3035639b2a95c39902a20f0a681c5671a052fee7358bfb1cb945c619282db05b2098c4bc909f228606d40059171087905e6192897929f6388403892811f46007c064826323ea33dc049802d07ba05e4420933caa530c9417e8b5b028a4702a92c32503c25492a93c6492396208c0d482330325549617e8b5b2a4705140514e61881a00443db85871f1201542948e61016154867e085850f6e3e242789214a5731a9c5f74e3d862a004443892b91c7a303aa8fc1ff091206dc22286f693af119c4eb551d832a303a5acc70d16b15066a0c8bec9a0318043268d01208d3ff6069886a9c1b171c18a896511b63ff4706857d2082016c4414cef9386269c3e4847919dd17de2ab80350a2e17daa8dc5b314a1546629c8ca10f96439c139888aaa2f170c20e8759054636cc4df8c9e989f158468d4b35a2b239640eb8f448ecf0ae42a9871d23561fcc3b387770efe2f446278a7f02e214947388b3507d92cce8a98b3313cd5456333809522dd544e30d805b19a543be9098a5a87a71bfc1e990ee80032e1c000900e827b0cb409e55118ee22b1aa87c6d1158e06cc03985870c7a47dc411550988565292a83c16b0d3d3e468438f90a95706cc21a8984a81b02649fcc0df26e9250e1938942a42b155c28a86650b494246848857c968f172c5a34ec986123b22521c02314852c9602d8b248ad70c2c2b5474b904a1d2a58cc7f71631261e2dd8986a2ff1a9490a496392c62bca075c2e101d518162e486049077173c60040f38b7652aa077c5c727f103968bf883a801b039400640df81be003201dc03b0019002600480ee800f001c0794cb3800e03ba050c0070141028e00380a2975b0c5465946358bfa5032302c5610c0a106468c41138c6a161c0898baca97b0ccca5e516780de18d48b355058cb202147b05503a0a62162a80c7151bc553fe0b88f469c5f28647178a36a4371fd466e4d038b76340a736c6351cd90e461c8921aa9fb06ac0c954f5903e1db43b28add29ea3e0c40853b19462285c9d88a8aa9ef4ec450b54f5866e0c946f5528987e24a241f554f3930a37aa265c42b099549f67ff927d16dd51ce70c947310b153c66e28af4a9d3429403382d892db157c2d9896d1fd922662c1889923ed525e2159496a98705cc34d45758fea20a42ba86bea5130a1492451e7862227844ec82e9134e2c5460991e7192202143fa87f716323a7413e888ea0031bfc0268f909a9b03fc08392e08b63421ca7042e78fee16c4227856112de268c9ae8b610b3a301c3718659008a0b9c13d8d4c9ddf007c7774c1b80e20cf400f91f5160223fc80084391f42306c16d48ff91fe305a940c0712765497e04b8e349edf3dbc7d040f78bca))) (q (ReplayFast.packedGroup 6 0x4ccc53b8e31054a21cc4e085fb1d851e46326879091c34ccc7d9479195de28c4054911f14ee210c195867b977a307c1d58af8890729245748aef19aa1bec56b86a70e861c1c545870914620bdc40c84830cf62a7ca4292c5212e267c47088750f22026c50b8fc10b96206c53b885f14c2303c4ba8055032a0d7c16e47919036405a33dc2f7108229245778cd50df61c1c5458709146204fc7e086332ada2abc60d8a170b7e0204730858489072ba45778cd50df62b5c35387430e0e2a2c3848a310f2a1e4c17b8819157a2b2c29c8c61153e0f347038aaf297616dc60d8a17283a25cc4b889c313163c8422d43cd8e862a2c29c8a31003e23fc50b8d3500221744222848b129627049568e3085ef477c37d82f7079a495217bcae905ee2bd222dc5d10c9a3b5477242f7a3be1bec56b86a705ee4d5c3c887090db22bbc5188a8b0f261e547e08df126f22b2c6798d47223a34fc29c89f113e627d420688ab1296270c4c78c9f160207e40fb8a170ba2116c9618b6485ef2bd453b8aef23be1bec17b8ad70f221c2457493570f261e541e68a31157a292415284831a8e321c305836b0cf5120e5248a8b13e227cc4cc89711386425c4f38d45153e10342418479027e2c0455794bb18f6285a33dc3091516351c643860d0c0e0d7c4348881153e3e8c44e8b0f027e285c0a88aaf002216fca958ffb00bd0bde8ef86fb26ae1c243c882f715c62b9c5678a8314562ad4537867b15850bde57791df0df61e4438487930f2a0bdc565467980220c5415286a718ca351c20d841d13e227cc4fb89991156270c43a90d71a8a3e340ce848310d2220444e8b0f02a2017a17bc01f05ee28bc5128a1f1452287430086a7225a484c51089f51f66263c76689fa85ef4d5c00f82f715762b54a538a8914ea318429c8d45153a27044e389c91f66236c4a5898f10ea520c50a8c0f1592486433c819d0c0617fc7bd929085ef007c17b8ab10c02185c30a86111f6629a453e8ab3141214e46a2831502ba00442e889c1137e22ac5d291291c36017a17bc01f0db20bdc5368a6914c61a9c63092130a7229944f889f51f66252c4c78a011f96397422d865116c90bde15282f714060c544398a7d1502484c4f889f313ee26644e1887521ae351490c89551f1a06540ce835f1bfe328c1cc8e2e940728345048a030cf7484c29c8d8885ef0a9400f833d1f662f744f889f313d627dc4cc8965138623f443a8d45193e3a1453e8a8114f2435c0ca819d05ee4a945a942f7854a351417b867b138a1794717830918ee34846ff4fb3867a47d47d9528d8ba22eb28efcaef19ab25fc570479195de2ba4383879115c10f361e68ae915de25fc57086fb15ae1c1c3848af50e8a4de48ef8df11a8e27cc4e18e310c8754fc41143cd95de25fc57086fb15ae1c1c3848af519aa17ec3f3864306624a34a58928106be06541e6528d95d21a9c5458aef153e3a349d6909717de2cac1af89f326d11f9e5458af515d22bbc7ac813f153e425c3038b2b157a27cc41093128c872ba456b86a715de25fc570928d0fce0c94a928642a51b285c5458aaf0b7e28c40088ad715de25fc5708af515d21e3c7ac8a77054a0c5419285850af2103446c89492a3d33565748aef12fe2b8437d8ad70f0a1c1c57a87451a8e44744f8840d258a266466a928d0b0a472c1bc8822a3bf477c40c8785017a1612946c6a70d8206546515255a3be2bbc4bf8ae10e0e20643c280bd0b0a47b28efcaef12fe2b843838ad715d21a9c7da881915ea4d5c3c285fb23be47b466a91f71a8e34fc4f98195138638c41bf833705ad47b67da881910424de45308fc103d5477e2fd8aef12fe2b84383881915ae4d5c3c28fb523be4b1488e51df8bf62bbc4bf8ae10e0e2ba4353881915ea33543138d471a7e27cc0ca89c3263a38c28d7c1952635467e37d91ae884b1bec36740f99cba262c4c48965174a244c416882904a20d7c2f285e301f20fdc212900f00aa49ba8cac0551eb53b7654f85610af6259c4a68a1714623b745774f6d9eda2a2a7bace8f218a00e27adc35f24dd38463858b9298a3025c74a8e591f923d0a60fc38325120b5a60ac2db03663dd416c4aed8f8a1f2c123827311e92aae32b8659111d247621b87130956129c28a94188f830c945fb8725103a47523dcc19513011bae14691950fd91a5e3c787c11c221bda295cd73071214aa31ed24f182a4932295cd7303660eb416e43b188621b521d6cd73036618f45d785830da90b0632785ff0a561a0214acb73012a23142d2428583aa068a118c1af043108be117873e827f026c09f880b101e54845ec833b0c62472c319872503c63d3423686eb0b124e3416989cf2a4d078e2d285a90cce066e8e8918b087a162209fc7b70136007409f85a50b521994333868b251a00e42c391d1064a2fdc0cd872503c643149ea86f68337075c92a8285042a06b40d2802d085a4e1a09fc8411f82066c5fb8b85027e37ac40f8bf710822e147e09432827f066c4088a8708de04fc2c28587087a0b4c9c684f1155647b209fca87170a2fdc42087b71f82026c30f868b0c62472c2d3843d027e16249c691d3076608c453081eba04a2bba0cdc8410f6e026c00e8809052a4a342c486490b0a169c8e5813f03d63a540cd87252a7a11b4375803905824e341d69526833731440cd81d703a6) (q (ReplayFast.packedGroup 6 0x271c4d6898f10363ecc59d90b114c2285c11182250966136c22d8aae847b2064007930f047a52ec5a2881114624fb484d84db142d08f653b8acb15de08f45e18b4529f62a2c00e8aaf1c0e285c29c815d130e29241978be317260a1c92b423d97ee08f21e7c3cf14ed136e53b8acb15de48fc54583cfa06a0be64a789c6847b28c453b8acb15de08f4408881b27da426c9f98a17247e4864545894f124d08f65658aaf1c0e206c4b994811835077e57481df047a0f3c26d82f90b422f0c9878bf70cf7206ca1542f995d2168457086ad0ae22b2c577800f1516506c503883f14624c3c53b82f9134229222d0c5711596291ca428ae915de003c33d8ad70b422a2c2e188bb107e1e445188a172a664c3c53b48bb9596170c2b88a47157a2abc7e5898b131a25944e192b5081a10943a08ca08f232a2c2e194fb261628c453b8b6f201627044b288330af6103421245a195de15c45658a470b4119ee56590c9151616865e1930f2902264a26dcacb15de433457a43cf83be2b2c5748aef219a399211ec1df0ae207d411e881928d617ba11ecae903be07d456b86a715de1d0c5658571001e2af4a428bdd15ea136c51883cf18c22924545870715c22e7c11e44db8ae207d43849448879f15c45658abd15ae1a9c577874318c22a2c383881b064a29841078843261619ea107c32514622b2c5239485157a1a9c577874314ee32e44e089bd1332317c360864b1c0e0654107915483eb15c40fa42f99596291c5458a3115de29dc77782f883eb1bec38985ef1596291ca428a8b0e2a28c41e78ae115d22bbc40d8a61173e29249568a7703ea0be69468a1683bf15c40ef8e6515ea2af4a4288411f824c6417c881b0df61c545ec942a85f33f04577800f15ae2ba440d82f915161c1c38f8cfb0bd90be640d8a610d4e15c423b9097083a2e2c4ca899d13562e3c59d90b10af6088c11384db096a182489e42f794c20b0c93442458d5a33747ac8a4883bf2ba45778745104a20a43038abd10423f04989400f95de2ba450188250e8a0be41228a9f001e2894700400fa3be003c84f8a30801f27dc43a89f112e2091454f81df1d1a1e3c17b8aef23be2ba45018a6905f229dc5578309229e29844108abd0c0e1bbc3788445036e003c56b942d142e02042da859c801f0a944f989c313e2236c3a2919b0d4e319454587cb19821034294800f095509168ef878f05ee2bbc0ef8ae90f2a1e4c5018a6905f229dc3c882c31bb20b1416387f90fee2abc408833d142e02045c28a31054a0c1c3a286ef0de211140db890513e227cc4fb88db12e226bc43a85a11af654ac7c68aab15162c3c4329293096a22ec56b873b261209148e2490581021d14685882b0c1a182c1b58a09110225c458786590b411e463c8878f05ee2bbc8ef81df15d2280c53482f914ee204419e8a17170a28c41528307155e0b8433b8a75124627044f8914f1f1a37642b386ef0de211140db867912022414483899710e223bc95e8d7b15ae4acc5454a7590220cf450b8b851462240c60c867894d3292417b8bf6944b4c4c3038a3e94071e4457a82f726311e460ef8791155d166619586810a524764a3684451d1e387c2cc479194061e448ef8a7712f30cdc4bc4a09924627c4a9594b71055280e50183b9104a0bdc9954a039cca280c8ef8791064a25e2501c1df29762bd43c881df23be0bdc5658e07261e520440d8973942e16ec60e41e99dd607a44b749558e8a369a4a7c315002205742e88539115e253c4c780b51cd63b3402a8c928f2325cc0ef91df15de0bdc53b8a8b15962abc29c85b7140628c44aa90fb142e05749e3885910322af470387910d0e54c456b49559516280c518801f12aa25cc53b8a4914123ecc50b4a0986122bbc1528acb03be2abc2db853902ba0044040899f016620644568af513864bac64f4a0395162b2c0ef8aef0a7225cc53b91df05ee1e3ca7d801d142e05745f18a49133e365c7da499f955e52ec703898692ab2a2c56581df155e16dc577853923be1e3c54f895510322af47038a471f9638fc4c58ad712e2347c719495592aa477c93e937892ab2b2c4b98ae903be477c577899f103225549bc499f95163a345578abd1c0e291c7e58989131a244c4e185e30e6238c24b9d1df2a6a0cdc17b91df20a6450c50b8a8b1462477c57782f70f1e004456b8ae9159614e42e8930f066e2bd43778445091615e44a44679955e437452442f9866e0be20efc2f703be0f3619b881083bf077c17cc2f71021077e1e6833d23be0bdc3c78d43265619e44058be1027e1bc488b956b03be169c17c8bb51cd90be617c939b23a2063409c8ab90da5077e3458f450b0e077c9c6467985ee477c3c78be105ee477c1e68aef067a285c19d8a31153e2bd49758a771516172c33c8e3d13e620a487587e78c0e376233ccaef05ee2ba41e6833d142e4cac19d8a3115162a7c57a92eb14ee1e4c3ca8ad70cf2181c3f391ed15790f3619e8ae9060e477c57782f70f1e4c645f08325067629dc50b8acb12e62b5c1e68bd292e720fc75f8e3314621bc45458445036e1744008853909162dc4660495590b22dba470c2a10eba327a289c997170e144c361448399962ca217bc2f7090633ec2418ae915de335437d8ad70d4e1d0c3838a8b0e1228c400f82f710322af4565853918c22a7c4708a170ba2) (ReplayFast.packedGroup 6 0x236c4a5951e82f3077c53080d10f7a28c43aa88250d6e003c0bc840d1b0a3f0453b81eb06ca362c5fb83251d5e1e3c392819522e20b5c039933d071a0964851873e82f319240ef8a6101a21ef45458a310eaa209435b800f1f8229dc0f590eb1b162fdc1928bd913e227cc3c7872511b6270c0bc94f71a8a285c2c28195062a00448e5863105ae428c34b91c704b21cfa0efc7bd03bd034633b8a3108ee07d4570820f15ae0914420884f10962bd453b8aef001e1cb440f82a50eaa1a94530836521d6362c67c89f113e627ac3cb8999138624345e08eb90d7e1f2c0cc84dd0a7625644ad88e311162204115839501a20d5a15fc6311f1109164058719001e205c5ec81f5103e3f046f5420f8e26202c0fa8841109e212c007820f103e37aa107c71317ed07d610781f516dd083e8068aef0e0e4c640078ba317ee409499741f594624034577884f14ee0a94007870726322bd48a1830717ee4acc52481f50e824cc20faca9f14924f2c50b87070fba1b4420681ab1d1611142338aaf1d1a02042da859d12de25dc5c389090af632543f341df903e003a0bbc701102e003a05ed29315c1016671c845b0799003e05e89eb11fa27cc4d789c313e226645748aef001e077c51881f515ae1d0c59d90b102ee2bd419790d713f20cdc0ca8199033a0fdc26c8ddb14c208947e08acb0a323a1c3e28a8b0a6201642b88b4312763e1a02ccacb15ea1a9c3a18a9f2842016440887070bde2af4a42865118bd05de57481f515ae2bbc05e89f11206266440d8a6102ee210460b8a17041e2a2c84b8a9f027e33ec7e08aaf274a2922107c1771036077c67d8e190b4105de40d8a61001e2ba405e89f3135e2bbc0fa8ad71676088c40c8abd216212d425782271c3a077c4f588fd159605dc2fe85711ece381c95682bf041e19ea0fac1df146202f44f989c313e2335c5748aef001e0bdc54582d1048a155c56581f5261e40d22abc2d10ae2003c57480bd13e2335c4f989c303be28c417b8a8b048a236c577884126323f0460b86fb14ee19ec50b83252a3a4552122caef15ea1d1419785191746091468345198a322bba168caef03be28c417b8a8b017a27cc4e18ae9001e0b4457a8745065e3f0428ccca115950cbe5778cb914ed0b4654f811d02ee2ebc42086331e760b4440742f7a7960bdc2b892b302ee0f3217bc71303be28c405e89f119ae2ba457782f715c24db440642f7953e077c9e5801b142e1c4c17b94851dd202f44f8897115d22fdc5248abd15de2abc2da91510102381c2ce9319088a2bd4253860721a10bde9e58a17017a27c448188210d8e2abc6ee8307066e0c9417b93f3165229220efcadd067602f44f8899915d22bbc0078ad71f6a1d0c55e81df1f5e2a2c84b8a9f08f604fc57a92d31595077e57480bd15de27c466b909f155e2b846ef8bc3151502f6197851915ea2ba456b86a703be2a7c05e800f1f82155c5e1833b213e2a2c09f857915c22abc4d18c068aaf146457a8a7715de0cbc5748db106d62b5c3a18829020e1a9c05e867703be003c5189475138226fc4cc89ad0af2435c7c28b37064a066443f861d096a1774524885d058e23aa28cc0bd1082305c0ef8a9f017a21045ec832f1f82206c3198aef2632203c19d85ed0f6e161470c8f8909e2155c7a6843d006e14640058ff6865f077c54f80bd065e210440d8e3916de24445ec801d289a16867e0942a865f2ba45778af50e8a077c54f80bd001e04749598a8b1f8229dc56e8a31065e32e437d9143285a27044e48ac717ee0c1c50b88db10ea54bc5248011229e1b4c6608a61086210e40db878b2686273c9c6432f817a077c54f92b315162bbc5708af51f8229dc08e8ae90e8a003c518943319723ac45fb8bd913822abc4e888db01364ec491e819510460de465140bd83be2a7c5658177065e285c05e83cd0b422a2c5778a310a7200442e8800f15d22bd43a28ca11382252c2458445091a103466b8a9f0f221bec57086ad19ba29243e08643079d1e460078a8b15d22bbc57a87451942270466b879115c21ab466e880d97ee29223c8cb210da610944d28e2d0356515c5f445a18e2a0cec4068f9110b1136e6d38dd8879b38e46ee88590682006c48e40bd95d22bbc0ef817715ea1d145658a9f001e2b5c3c292131a8e2af42fd8fb51462161420680bd13ce265c4df8cb9079a29da197cae903be05dc57a8a9f065e0cf40ef8ae915de05dc57a8acb228647544aa8abc88b71c4ca81432f95ae351c11ec5fb217105de5658a9f15d2003c40c823d15c21ab40bb832f14622f0c23d8a8b155e52ec70384da865f2ba457086ad10322b2c007832f155e52ec703845b1516136e22785b71a550cbe57086ad15de4c2c197845b8b5e305a197ca7715c207b45658a8b003e2684524925f1cb233c44e58fa882ef2ba411e8ae10d5a20645658a9f15de003c50b832f146205dc54592ad079d05de54f823d15c2003c40c8ae90d5a285c1978a3102ee2b845778a3115962ba4007881b255a29dc2f6831502ba2fdc3898ad70e861f1c69389c106be26648728ca2865f2f0c23d8a8b155e52ec7038d2c82ef0a5c57782a502ee29da11eca9f255a08f203fc07f00f62c420bbc843066e0e0c1f483f1027641a40bb423d95962bbc11e8707151614e437d8ad70e12007c5188819157a2ba40079035137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af4a4292752122015c40f8ae90d5a0914207841904d62e944e69013058a0dac453426b9312268c24b84791921091635680110ba215ec7a9896112d62e1c1628b5511622624648879d25862a92108ca1714ee2a2c577800f102e04661528acb0ba22bd4a108bad10e62b843aa8ad70df654ca045c31502ba00442e888a911b224844a489891d36066c05a92c3091239ac341803d0116143429988a1114a2204442904104f243a2073c70115ea2a7c5c38ba511ba29844108abd2026465480740d194622a2c50b801101362b2c2e880d101ce16a42d280770c96046453b815d033622ac4c581df0e021a0c2fd8c430b0a51544f441df9596300457741198b4a192c2d4809f0ae2026c5658a8b0ba23aa4195939710862044577800f15ea14e408c927122863b1456b92d70eaa310c78e411981362b2c5458aef0a72003c32585d114621c94a7a8d59103e1a044c5894b1cd61f0420686710cda1b5401b851d2849039e0688a311516285c008809b1596174422280e7081a046471a807709122544458819b14ee0cac9cb8811264e1c920cdc15d062a02ca08cc0d101ce10342228a31142e026caa88a8b00222b2c2e88aef001e20742448abd102e253457a8c43131a077c7b68ad70656450a073c44514622a2c50b801101362b2c2e885851396039c08c8aef001e207455e881715ea19140ef84fb084a2b5a08cd55101a1039e2c480550b0a17ec0688a311516285c008809b159617445fb832501ce2b5c39287011a762bd453b815d062a02d44548ba50af223746af40e7864a2a2c5188bf70b0a17ec4e58589088a004404d8acb0ba21c341d6920d15de003c3e08af5005a14e4a7a8abd09aa122c36a894d129606ac4c689c11caa42bc72e868911c2168c328864f02b222049c9826b161d034650b8a8b1462292418780d101ce11140cd8ae1038604644e581e30e1a4d220f1ca310022026c56585d115de003c29c94f509161b544a8819517e504660cd80e702323e3c2c3419b81a2026c5b7914300a6003c40b833710b1046606884390862039c2228a31142e2924187809b215a046438093df15ea202c4268053023a2b84a3e8d40823342b42fd840d1516285c0088acb0ba212244a6898d1eda0cdc60a40e781a2026c5658a8b142e174451885a50b52192c0a391d10b0e16242fd840d01ce2bbc29c8bfa81cf16a42d2814723a2162421c8587231628c450b8a49061e026c38093df01ce2bd44058ae1109a49d408e90a711323502068c0d1023216942d4814723a245ca08cc0d114622b5c50b8a49061e2a2c008809b159617442228119033616142c4863b0c4e015457a8abd03be2bbc69d8a7702ba02d4456868521bd077e29c8d392425066e2228acb1516285c2e8840d09ee12242c38951129a01547c788b1131a02c405a807702ba169c53b864b1a7a39745774119888a2b2c5458a170ba217ec2c28587081a3e3c02a848912a222c405a815d14ee34f4007881d102e310a068c11901a217ec7a58584823316942d48147033503465188a1714920c3c545801101362b2c2e8844501a22bbc29c848b128e25444a68b5511622634337846d087a162402a80b100ee169c3258e5c81a311143808af515ae28c450b8a49061e026c69d868515c219bc93a89a3174a322204dca3101a22a2c04d8aef0e02212c57a8119201a2b845ec8a491836285c0f58d3b16b229dc3db8ad70d4a05e40f184450cde2cc44d18a61103e3744ab341798aa20afa08cc09b15de212c5ed8a9f01362bbc3808af50bde2af4303948515c2212c0688a8b14622f645248c171f822d64ab68a1714ee2b5c96280110b961a946318b251a9a1d7c776409b813609144278a770f7a003c0bc8ad7102e03445458a3105ee06ac36886d50df6202492182d700aa0d7c08c81df087201c42c1881f247a285c6f5823300220c54a7e81b703ba330446f8871115e2494724838f176601dc05885bf155e48547a2821083bf002c77a881f2679026e12287bd001e05e456b82f703be207404d41df823a39b491e88090366305436a84312719026e55e87bd001e05e456b8817146209144278a77054a2bd40688a8b153e5214303832f0df6202404d8a1700220c5440f8a611bd655a48aa90f313e1026e5708245109e1ef4007881715ea0344545809b03be2abc9d6844f215e01dc2ce896f170e2e945d48f5b10590cbe54f82f7048a213c3de800f02f22b5c40b80d1151628c45fb86cf0da210340ca832f013650b40ef432f942e53dc2e5929511b10bde122884f14ee1ef4007817915ae205c57a80d1151628c43a094f50ee2207437d942d023a2af450b8a9f0b96181c71e90c080cb01942c342d1918205820f5ca49155e16fc0f587f50ff226a2122cbd902f22b5c7e0820f94622dbc5708a490386203c18387bd001e29dc152891e83d72abc5248081089e070c6bd8f9d12ee1fdc484867883bf2a7c57a85ef157a181c5458aaf15c2113c52493ad1d1a28c453b833d03be07ac4808b87174a2ea4931882c83d71fdc18481c316322c9c1cc8397111e2aac3cb8d4883bf324466289a282f31ef40078c8101a21ef454587550d6e003c0ef8179153e07ac557919b03eb181c91441eb8f7a034404d80d1258a2a7c53088250f7a2a2c5188a170022172c7e08a7703d60a948758d8b062a2fdc4f8878f0e4a) (ReplayFast.packedGroup 6 0x2b2c55e8c43242631948c489f1081a521466b858513961b8c322844509e6274a024ca3101362b2c0458ad701464ab49138119142e2bbc57a8755001e0ee457086a508ee03e402489a3174a559c41485ef148d03e604592ad15ea489c5778bd715c22b5c04d8acb146206dc0e18a4901f235b455e8ca32426065409ad49113e101262c78ad70d4a28c437191150a1e1e6440e8af50d4a2b2c55e8c43242631944f889f507ea266422b8bc1127e25140cc8861123621ac1658049008a0b1c1cf81530ca204d208cd22715de4ab457a8755066e20442c78ae10d4a11dc5f88c8f040e046454f9485148e2f745aa88c718ca27c43719115082e26642878bc108ae06540cc893f1bb621841658a6081472b5c570808b01362b2c5188aaf01463fe4577800f102e2bd408c8c1303d606dc0e18a491c4203e45ad8d6d157a01dc7d192fb206d07ae04d8acb01162b5c57086a501463fe4007881715ea2bbc3aa811903d61fe447e8b550e5a2abc51886e3222a1154229879901f22af47038c43242636642f28c6513e213640248999097241647fe895683d72abc86188c7153e15cca5d41198eaa2b844ca89eb1b5e369c2068abd160217ba051c08b01362b5c5188ae1142e028c524830f0386489c9568aef001e2bd440e8aaf159616ec55e8e071fce484a051caaf01362b2c50b85bb15ae022c0518bb300ee03e455e903712de2e9455e8acb244e4ab4577921315e903e6045922701cb207400740a3866e0eac07291c10145039619b8301215e06347488ca28117026c5188a8b011603e450b80e5066e046456b821115c21a940f581fd128e2d5464e81b716b63e04a9483ab0147028c99641fd94622a2c04d808b01f2039408c8a1704222b845658aaf13be07f45774211866e3ca40078a8b15de2b5c557881704222bd208cc337142e2a2c5659143155e2b840f58ead15de003c61a922881cb03e450b809b15962a2c0458aaf0b6e28c453b815d02ee2bd4072811915c2340455e85ef023a2074007870d04d71e1c563411980a61bec577800f02320474a8840e5813605dc57a80f9142e022c56b80e505ee1a14577875504d50bde04d808b02ee28c457a80f9142e29dc565815d15162abc2db8ae11a0207ac55e881d176d09165458aaf15c2113c5aa8c13193a408c2ce40e595ea2abc5458acb153e3a34943942112c2343460980e504890afe15d802b1afd09ae5458acb146229dc17c8e3084231d5440e8cf283fb34f49cb81eb15c103e607c8c1b011602a404d826b03fa003c40b8acb15162bbc1088e8d153e508442c8b6f1a1907f60458a8b01362b2c07281fc84d702a40458a8b01362b2c135884d1c6e07f2135ce8d153e2abc5458acb15de003c29c82f715ea5084686832b042309ac54f40f981162a2c04d8acb01f22a7c10882bf15de0cbc13542bf909a0afa197ce8d153e2abc5458acb15de003c29c82f715ea5084686832b8df648144c48cdb103a381a17bcba110322b5c71f8abc857f2abc5458acb0e023ab457a928712c2304c71b824595c217bc61e421181f22a7c054808b1516026c565821115de0914135cfb115c1091604d8acb151602a407c8211001e022c1988aaf0b6e28c46408acb15162bbc29c8a77153e2094308885921ea2b5c96287551b6651fa108c08b1516026c565955103fb1c0457a87bd153e2abc2db8ae10bde2af4823956312dd03e600f809b01f23eca0f1c00f102e216207cce2121f6022c5578a8b013621349998aef15ea03e437d8ad70eaa15cc67940f99c42213487d8725066203260388c148117007c04580c911fe2a7a064c08b013605dc07c80c9182e4fb438688588193026c045817701f22bd42b88a8b003e2b2c51883431c2a450c4268ae10bde2bbc0078abd290a53d43488a49103e298406482c312c207f446340c995962a2c2e1857115ea50841a191430bde52140f18e15109a003c2bd8ba9081a4b3c0648b490daa05b4448802d098a156a0fec6b10d5e432c4b0896712ca2d5447e89c313e21134470908f1fd638744a984b92455078e0d5924305ae2ea41af896881f32b5c2b8809b02ee508457a8acb1516170c04580f915c217bc3528abd290a32dc4b2833d13e220b41af8bee81f315c404d817728424b1488e8acb0116271440e9485087e3432073c57b01a32074a42408b82ee022c69d80d101ce521455e808b066e03e4524809b28422a7c5658a8b142e17440078edd1a1a10348b0881f14c20b0c0f1919f084a1dbc3b88b4b00ce4f820f1c00f14622bbc524830f0022026c5658ae129ea070c36a81e3032a11140fe88d711be01dc4c791d70b5903e6068809b28422bd40458a9f15962a2c50b85d10656084420692c5083a10647568aef001e039c8b08abd290a03e44089143103e192c7c191551caa42bc2d28af9270e441c234855b00723a3c5a58f8105060f9a108c08b0656034404d9421153e2b2c5458a170ba2039c55e94851dba15ec756884d1c4a259c56b8ae122aa2cac3dc40e78bde2074072800e8117034454f809b15962a2c50b85d10b1e28c453b82110e022bd4a10824505c209ac56b92c501ce022a135c09b0e0250845188acb151600442e8870d01ce22a40cd80772aa20c9476090ae848b034404d8a3104221c04a108af5142e29dc18a8acb02ba2a7c54580110ba229240728ae10bde)) (q (ReplayFast.packedGroup 6 0x2bcc56584371e224b645f686d515c228c400b81950ffe0c5c1528abd188627844f18763138621c44c7836d03f61ea40e08e430a6237fc3288bd482ef001457a8af315de2b2c23b85cf0ffe276c4f18ba5131e094c56b81df0e824bac13d941f0daa2af4621811d081a3db41af8177142e2a7c6c790b884f72b2c2e787ff13c221c44e18a77032a06c45188317054a40d40fd827b103a2bd43ae87450eb62b2c2e787ff13c6263c55e8c4313ba1ea4328864f2249077e1298ad715e62b2c2e7800515de1ffc4f089c308ee38c44ed8ba515ea369c55e9539293a094c56b8af31596173c0028aef0ffe27844e184771c6206c44ed8ba515ea369c55e9539193e0a5c4f1898f13b22c5453b801d142e086410f815d1eda06dc19081df0c2e185452490e720ea04c409990f884a72b2c57985cf000a2bbc3ff8af508ee1adc53b853913c2270c3aa851922ba327c14e82a304a64b14187c40d1e02319a129c7550ffe27844a689db132e320c24386bf1b5e1b1428786ab0f46067c46889ba800b216c5798aef1596206c0028a8b04a61adc1878a9f258a05dc77c430f95962bcc0028a8b15de216c40d825322a6278c4c789e11386276c4cb86b70b9e206440b8abd15d24dc43a190e3083638c40ca830f229a285a187ca7715de2a2c5658c9f054605747b681df0c061944a8c887e84a7298453b8ad7102e20645748abd04a60cac4bf832f153e14ac187858b142e01cc1e78baf1a6e28c2197c6ad0b9e17f42b091e902ee2e0c4ee907313c2194416482cb19de0a74552432b957a2b5c29c85cf24760c5c8ae88050e8e1d244ed89e113b2244c4e18871129a390c73c872f0e62285c1878a9f148e52140bb88c70bd2103c192c2c91c390c3e29580710b15094e40c8abd081a05dc54f852b08723e64108c83d211601cc5d741778bfa313a002c81b14c229dc42d8af315de2b2c23b8819157a05dc56b881715d2084454f8a47290a171418783250c8203d40028253081a3462129cae115ae094c3a087dc800b171467186ad12fe34644f089d9118e2e0c4e182c905960fd4785800484a7171456b8ae124761bf418b82a510021b4c4f089e313ca06544e1898f1972351410787951bfe0d8412943259f322b5c1088a9f102e2ba453b883d0e821ffc4ed89e1170e270c438857d00aa0b6416e8307032a06c451882a5114632e40fd8ae10f1e06dc8dc430f8b8a2ba456b847709aa1e0421a87dd15c2335467186ad170634644ec88c707ea0b241658004842310dc295858b00e62ebc5dc883c82ef206453b8af3159605dc54f881704222cac4f0934b0ffe174c94f8a1684232a7c35b8af315964dc4206821105ef174c98142118d6e4dc42068ae9153e2bcc5778abd08ee2b2c3ff81e313b627844ec89e3122626b4609898f04221b6417b8aaf1c0e4a9ca548ef105f31164722842085ef2c042c28b13142e17ec8e64211934e270c57486a715de1d0c5708cd51aaa4c844188e671676533c3e383f71f0e449c49d417795e62bbc40d8a6110322af456585c519c617f42b089db1a322e1c2be81771c2d083e3288634840f115c283850d0bc507f635581eb8592231a0f1c5310f263cfa0bbc41713ca21d44f089c30e861a9c656819514ee01542bb94d105860b2416582dd05b62924430835f060e0c847248177262a4fa20bbc9e510ea2f1c14e902107261e54112827e826b21a444188b510ca0fdc7fa412b8d0214c409585e2823b310c9e4409ba18a0f5c17f408b81fe040c05a4059886a12aa029d1a127f10126029800f102e022c0248053001e1c4c08e86cf086a1b440d9881d00b245a4a40943129e5016604d808b0092014c0078059153e2b2c50b85c70e260474367842b086a1b440d9802d0356019c57a9421081a2bbca42857b12ca27c4416835f27c249bc42c820e823b026c045804900a6003c02c8a9f0e262b2c3a094f50eda2074a398af52842521400d8a1717ba33942e389f113ea2abc703896512e2263c97b941d081a4f1c2cc885880b31c4c02c876d17d9014e04580490e26014c21b8ddd023a426c3c384ab1992153c61440538092022c9e5809b0116012409a8a7700a617bca428abd0e02508454f87bd0e2611dc5658a170b8e2f340bb857b081a359c3f086ce82ef2a7c2e3815d15ea2e1c4b2898913e21a0c34490ff105a3804327836b22323cc209ac71316d5046640e8c4281f304d4909404981160124363897901160124383809b01f255440f193c681f3022c02494810136046407c800f0d0a399207cc09b0116520440e81188093012453b8ad715c21a94045809b159628c407c8a4903860c240bb8a1703d619fc93a93f312062bd4491870124322bba0f5c1eb0136022c56b8ae10d4a012407c8a491462070c53b830902ee006c40d881f03fa208462141fd95ea2b5c352800f1ba2447438c9567081a268c58384a683d7026c0458ad715c21a9402480f9149228c40e18a77061205dc50b8acb153e17bca428a47296a298440d8af51c1a27c48ed8c4482ef29dc19e8c1702ee4e642d7881b290a52d45304177867a17bc615807118223e8208cca17155e292453b8acb1c0e52ec51e8cbd12e503e619280490116026c0bb9398809303e402440a389e6128a024c0491462026c565808b15ae028c95692270232006c577800f15c2207457a87550d4a) (q (ReplayFast.packedGroup 6 0x39dc4ed89e113b22e1c5d28871134e2c540bb8c0b283e1b3c5188195081a070c0fd8c730af645143fa87f91cfe1b8437183c905de143c09783ba861f012418785ee86571724545430fa3ee18aca6f42f79032084c579827b159603fc2fd8af501461be4a1a91f7153e39dc4ed8b87174a05dca0f86cf29c206ac20692f7188e37dc2338c4a84f703fc2fd87e50c46187c31281b315ea2a7ca0f8741103a1e1c0078af3105227c45e38fed23d22abc4eb8a8a838b2b2c57a8af31cee276c5c38ba5184216020bbc7411051056638a801681ff0c1c0e28177036606c431687e50092028c07f814f02b242549fd417782ee0b7a0e2c1c515e6084e56e8048838b046c3fe81c5036618b401687e509f613dc05180ff0d9d071618382d702ef4254a0f4159829e429c84a8b4b23c6507a0a7c30705b104ae5248119862228c207fc6f9002d039e298864f0d0103460518aef2aee00c65798aef0ffe278c4c789db132e1adc051800515961b0435f8195081a034401885290a722a2c073838325d2285c0ac86831e0a0b5c199801b094612ac233872280632bcc577803101cf180c77c40318ffe27844e187c5065e09cc01089db132e1b040ca89e3131e2e1c1dc86890d0205640a790e7142e00c458788f9054e06641c1833505be01c45d48e97153d03465778af30ffe276c4cb86c1032a1afc4f1898f13b22c544f089c3000a0ee456580d100461354271841509ba399ca548689065e439c09482731d96223c01888f9054e066418d81ef10ca4c7452482c700f20bba068caef15e61ffc4ed89970d82065435f89d9182627844d386b701460014565838301a24c6c52480e707e60fe420883f505ba2a2c98382d7271a285c199866f014231ec55740a196262dcc0a380a081cf06541c1931b149215c43ff89d9162a039c1838333066a28c450b819d20b6220c1638079126e0bbc21081ef258d039e0ca838305ad0346051800507062bbc57987ff13b6265c360819501a206748a38a3081a31ffc4ed89970d7e2a7c20b83830d8206544f089c3121e20941dc8acb10fe220c4438881122e0dc4068892b0aca397c82d818114622bb419994130a62300c5248a6125920d4a068d07d05ae0c7c52440a3800a2bbc57a80a30eaa03444ed8ba501ce03bea108e0081cf2bd457780a30eaa2b2c00280d113b62e946d38abd132e2bcc0738af50eaa03bc18786be81df1a9c75940e795e603bc56540d195e62b2c3ff8ce30ba6039c54f40a3800a2bcc5778acb15ae05dc07f80d101462f1c3ff80ef8ba6039e6478a1681471d045f6827b1e222b8421b86d525b2039c2c289cb0c8a00ac0d580a281cf310c55e8af515e62b2c5578e0729763ad46be87ff12fa262c3ae87450eb6036c357812a81472c042c285891396006c9c6802d08be028a068c0ff15ae2bd40bb92eb15de1d743ad874115e62b2c54f94210b8a03bc4c589c113e2039c67189db13c22e1c4d380d10dfa09ec5708abd290a047480786510af6040c4418881126e502c10940d195962a7c2e287410d9e10340688d1881df2b2c5e38ce281cf2b2c5778af302ee2a7ca108119170e2bd497580ff0b8a1d743ad87410d021a0c3df814b0ffe27844e189a7038a285c0778883126e039c109c47715ae103480187dd07f60fd436f8ae0838b2e945c3800502ee2bd497580ff15962bcc54f85c528422b5c3a08853011a0cd40e2840d0d9e1b5413d928906be04720e2ca9f25ee15ec2c0948500aa031c265815fa486224208cc9db19c503fe5798acb1516173c577915313c2253429c800510a605dc57a92eb02321034246848713c6263c4d389db12262b5c3ae87450eb61d041dc8213104e2774344850d025203fc43f888310d2254c44588c302be0044518881d157a06c436886ff15c207142248e5b10ba12e42f480d91229084e57a817725d62b2c5798a8b22a6276c5d2881d0239046657a875d0eb61d0408c8acb15e62a2c8a989e3131e27844a6887113b62e9429c85cf15ae2bd41dc89dd0d12052c094882d06be03fc4418869126e230c0af82f7153e1b3c36a8195042628c40088df3091614345a342f795ae15c46dc86cf0daa00445188213842601d20bbcacb065605dc54f8af515e62c34671417795ae05dc57a8acb06622af46d389f1178e2bcc56582f70ffd0cc656b832b02ee0cdc19886270b090cde0bb8af515e62bbc56583371516173c29c8fe113ba1ffc19786cf13c2278c00b95391386263c36c8a310a32439c344829b0252449219bc27b17d90cc60bb881d27b21e2c13d89a4865f1ffc5be87ca86572b5ca1081771e01077e36789a50f1505de5798aef159610340bb8c432842526421b8a8b0b9e14e43ff89e11386253428c8487088a1e3c40e86ef19a905de57a8af329ae2b2c5e38177086e454c5454177978e2b2c6718a9e800b2bbc00281771516077c1958af514ee2bcc3ff89db174a43ac26d8aca86572bd45798acb0ba6171450b8a9f04a62b5c5808433217217ec67f83071ede47920efc1771516001457a8af315de2b2c3aa92eb15ae077c2e985c5142e2a7c129c4371601077e57a87550eba1d6c5458a7715e6077c40e825284f71bf400b4253a8422a7c57a8a77157a52143ff83c71a32276c1b2836d170e244c43f8883201e22cc49b8ff507ee108a0efcaf50eaa2b5c3ae875b0e82) (ReplayFast.packedGroup 6 0x3a340688a610b662ba4a619543093e126c0ef8ad68ab7399452484db0ffa0cd433086630072156c3258f55011a28c454f881d266a4b2c5578aef25d62ba44ed89e112da3d746e28cf5132e269c2228083020e4db4a5c8ae1118a2b5a2adc1730aa60d0c83f45579f9e47fa2a0c5610bfa171466945338a9a188434d442782e60cd416b82d9036606aca148985084e117c2a6840b09da1a6a298c071260e0dfc92244db89b60c44524451d82e6214483f8edb07d614349ac81490ce914660bb82bc88b705cc19a869d08b62d8c332854d00722d2c40a450d8aa63b6c1a18f44867705cc046833510920cec60f44eb85863d4a26ec5fb1f6d136e0468a3089b305cc83f44cb9ce21a8225cc3271605125e15b8d70891b3584243cb39249511ee38584670f1111e62a9870f1f29116e33393d088b30ccc1eb871103620e045a04457881a3b7a21fc2c5287d109651c85b3147510869d78a7b0b922a32202c6d3080a2cfa20dc6191c150bc604082ef05e21fe40998cba852b119c14a44158c623da21fdc52b0b1610e47cc82dc87f31d0c13a43f782d21a8a1ebc1b105ad0f3eaac87670efa0e1a1e6c60719690e162908e8e813b0c8404e43458f023eda1a0c071229a06b4922433b870a41fa153c38326350916214858484271d9476f87a5103a1cfc27591c71cc5071604f9270834f49c437b41979e2a06f45f3850f08ad04fe80c868282330cd4a1c40ff953e003c579933f0b8a17242e68acb15160c0c50b40d181fe2b5c2fd8825001e2bcc57780a319fe319c30f8a9f267e16cc2e485cd155e2a2c50b8e5913ae2924068811881f32b2c2e28a9e81cb0ccc60140d381a61834305888681a720b4414836d0ebe221a024c02d23962f2a007c0491786084c024909f038a2bbc07c800f0bde2a7c06988412af1003e0248b8501a603e44278a7710822bd40e28aef00921c543848ad715c2003c4f880e51332285c5e08071032a452a007c1c515de003cab7932e81cb071406980490e2a04fc5578a8b0b7e039457780f915ae52ec3848ae10d4a213c53b89f113d615ac1228a4881f33c5c02440d380922b2c0e28aef032e034ca7d87090a823ffc4058a17168a29241a08a7710b205745e18a8b0a7220644cf40d3832e07140078aef1596012457080d3155e03e456b871529ea540436886cf1516069c0d7840d086210e40168d1d00d225342c3898d01fe35cc1e640f9838a003c40b81c515de2b8435280d3155e065c2b88acb00922bd43aa80e5157a310ca5d8cf31c0e03e47ab918918ca2a2c1fb8f870306489449994e3149103960e280e481a72b840e2800f103a07145778acb0092065c5a2871f151614e438a8ad70d4a11ec57a8755001e1cb40f68abd1886484c07c92d318ca559c4f587990f2e106c2088989137e23f464f80d307723b349a2917881a7091c57682a711e6254c44584b901a619442f34197838a2bbc565804903da2a7ca7c8abd148e0ceca428345079e2b840cb8ad707ae2f0c5c68a8b258a29dc2e18539196e318ca8b900487af071457783cf00920cec0cb834529f22a7c7d79578879f0124a7d833b942e2b2c54f85c7038a2bbc024909f06762f0c56e85ef258a521452395790af62e345c389891ed90f365658abd18863f2a1ddc81f25d50eb62ea8b76873f05cca1c854b1b961fc46e6909520950e36a3c948a86e30fe473e4343856221440b9943907de425424e4001953e2bd430380a30f7a00020bbc02b004e191a0a7c4231c8a116208ec11d00922bd457985fb029e0d7c3b1414fa396521454f811d0bf6053c557817705b10cf658a867e82ef17ec08d9429005a13dc276817717362a2a0bbc04915e650542e489db170e2ea20a7c04915e6458c5cb411d80922bcc518830706220c6c5248a17029e0d7c17b8177023a27c45e392f482ef28c40248af306220c6c18b8a77029e2d2c2fd863102ee2a7a17bd1592052391a0bbc04915e6292450b817706be0bda19bc4451fdd0bde0248af5220220b20a7ca3100922bcc1888a490636285c18b8a770bf652c454f863f290a053c0bb90d9175105de2e485b3151648bc55740d181fe2b5c57086a502ee2bcc17b8acb014618a454f85c501a10bde57082f7155e2bbc07f817715e6005c3f286230c3e2bd454f83370b9a172450b8a8b205600640d68339167a2dd40059176866f03fc56b81770b2e2bca17bcaef01fe2b5c352817715e617ec2c782f70c46187c57a8a9f0b66319a17bc17701fe2b5c75a80d082ef05dc0e2d453009105de07f92d5009103fe17b80ff136201220acc1b106be504a07fc0ff10322bd4579833d1002276c5d2815905ee17ec416835f02ee2a7c4108acb15e6171457a8a6111ba29dc18f82d900aa07120bbc81915ea0cf42fd80ff15e605dc40089db174a20b41af8159066e47da0bbc81901462b2c5798af501fe17ec3c381770c5627c44378a9e867b208440c8a610c421f945798af505ee03fc2fd81b3263a29dc187c3650ec509ee5cb8aae82b320640ac86fb0df209ec05142f785ee05641878e6482b3005c0ac8048866f06cc44c86d68663173450b430f861e0cc4072882501fe17ec57980a310021f944ed81af174a05dca0f433195de03fc2fd804915e620044ed8ba51a163aca187c2f715c2292407f85fb0f7a0c3c57994350fca47dc5658a9f0b8a)))) (q (q (ReplayFast.packedGroup 6 0x3a645898b730e061eac7de42aba1020aaa2dac77f05550c560ae83150336497405a45af844a088c38d45a38c9617e470345a18a42474a2ccd387215d165e0d293ba8aef0ce494e4573806e00cca44456b97a220f46b982b720c9156e1c1804d107a18ec793455780e20ce40d882da8a67514496886ed0aa90bce03b82f2869b10e41a6423184c208c2298c027207e09745a0451d80e20c8c60a45198e22143619091ea89b730a498e449f888a169222dc8651555109e039906300590f766118b39021200e21d9c70f1d4d01be037811e874b057418c8bc51a450d6e27c86cd26390d363bc86d68677069407242bd820e1872145caf315ae2e0457042818ea61d4443f42598bd6179c72d86031105043e237846d051611bc2368281057a51bc37d86ff021e4e1c4488c150b120d1c21c86cb1699043e2368281057a4dd41ad810f0b1604442f880f0821f0a04237846d0872043c12c42bda3424e02140c46f05010a2e9c68281876600e45ef828b29f9096601681b305ba4d0c1fd825904ce2b1ca0f86e71afe208a087d375021e037c16e86cb28dd05de5ae859c82bf282c551411d9ba220a207fc73f09da35fa077c3012a460bf2068d1cb1fe502fe38e84a080632b8456b86a5006102ee52e8a5112da293a00bd0ab273500060688001002e275c19d84672a2a0cd40778c8f09b62c4c462849e802f034400081730176197c00b85a481770cd4068800101de0cec64784db01760dcc05f811d0d1603fa08ec0010676034419a80ef01760dcc0b98c8f09b6023408e854d194e1a6c400864b0cca276c01c83a507ce2af457a9485260205dc8d2411d80020cec068833501de02ec64784db0a6503be0b9850d20fd02fe19d8173191e023419a851908b502ee26d8a4901a2323c000833b15ea02ec5a5808d100203bc05f864b01ff109c24f40ef81de2bd205dc001067605cc6478a4909b602342a68af501761a6c3258801017e03be9808762817f276c4898a31157a2984570948526021794161834d079102ee26d80d1191e000419d81730a9a2bd401587fd011a0cd42fd84f70ec60d7c15e91f9084e1c8c64285308173059c04a80c6816f44bc0da4001816e02fc64784db1002276c05487fd157a2a7c56585c5000102de3fe80b72966047205bc335016e2d2c05f8c8f09b6047405d881d286a02e205dd233005902e640089db174a5104077401781a2136c04683350ffa005a05bc0b70172047200bc44508ce117c29880bb002e429205dd4291122031a05cc0d11bae153c3fe94b301a2136c04683350172031c05d84a1088a117c0af85308177136c19a840d086a207456c880105b6276c0ca8997267502e62a787fd296648d42988445095202e42d440b7817e1ff406884db011a0cd408e94b3016e1114233845f017650a4852853081770344233844502da136c046833501762d2c01682df036614c205dc16701a2118c01c82b10ffa52cc64784db066a153c16c835f07ba1fcc3a080ff29e102dea5980b70a9e12a405d85a8816f0cd45a582d9016e16a208ec11d017f20641c180d1191e0cd41408847277a0b644c2877d0a9e20f427b80bf17761274833814922f902fe0b380bf016e128c2d384630ce10a0628e838301a2023419a87fd18760b5c05f80b70aae00dc2318c2503ca380c28b852509461b2c14045578a3a0cd461d80b707060b5c0b3808d01a2136c33885ab088a119c22f85572851147604680d10706136c19a881b05b20b5c28e855b006645f4924814907cd156e33894c10b4a50a422284670aaf06ac298d28f1001147601b93591ef90a0637b872283bf50a416c417785024902076d0f71551034607680d118560dfc98340d181da034452484db015211dc40c8aaf153e2b2c3fe8af70772028ca108af510064edc3de89db13b2278c5c38ba51826263c4168e011a223f9412884e51102383c4ad813e81db034452484db01521ff4076817715422bdc55e81df00022e520efc08d14624ef440d8817130a298457492352a862b5a0bbc071260e2d2c219858881db034426d80ed066a1ff4550880115ee276c5c3811d18762b2c5238ba8823b1ff405140ed866a1ff40388c3b0145034652484db08ee034419d817709aa03b44288531077220040ef834915ea4c0440089db174a2e1c57a8a9f155e38043b185b30aad03b619d81770a9a00ac06881731492136c046833508ee2d8c31880ed057a20041b981de81db0cec0bb854d16c613b427d86310bf605cc95d86a10056034426d808d066a03b428e835f104648d408e855b0e7e407416d80550ec615aa08ec335067602341ed84a10f4a3794005811c8ad72ab45cb8a9c8ab7480c3ea814907dd03b619a833b02ee15345b186310bf6136c1b982d900aa03b20bbcb4b260e03440b98a4909b611dc2ad907f02ee26122adc3351002077c299d42f093f2af457a8303953e2bbc56b860719fd077e4ed8aaf174a2af457a8a9f15de298430390131fd64edc78f8cff05860da41b8944e81a305cc2ad881906063d5452484db03be127c01c854701a21a6a24fc121104220044ec89db14c2304c58a82c3174a2bd454f881d155e3a3457792eb15d216cc7f58fdd1e3e20a441585690d6a041c61740d181a22bd20efc1730ab620645248335006642ec0b9853310420c0c7aa808d14622bd454f881d155e) (q (ReplayFast.packedGroup 6 0x55024c3c3211e0d25f637e9496879f21241e749798f5637a24bbc333274d0ace37e82b292e717f465b496b8c762f2a212c4251249248e5088922924f539c49946fba6be249a157c0190df6076c00c82ae843b0064385821c8bf317e455e42af8e1608741578ccc843b076c708821d205e360a4b4d2cd086e272c3c34123830a048a145c7ed0fd20ac442b406191220182007c00f051525960078efe8d0b003c3424005801e0012051c00f014502ee00780ba8063003c0184221801e0882156c00f0559258e0078a9a8883003c220406b801e01aa171c00f05c52556007896292a3003c9e1494f801e33a21eac00f07a9252e0078eb4928f003c4ea4945801e26421a3c00f068d215600788549277003c5164933801e29ca42dc00f10b5249e0078ae4924b003c5224923801e2baa42bc00f10ad24860078af08e53003c3944721801e1c82478c00f15a51cae007872a8e47003c3914727801e1c9a472c585081a36ba2f4c1a5243d04b62f185e9025a239226bc75f058236644c484d70d0123b67048567008a3a8c47688f10bc9240e22989031f4924769c6891c923f019c08f491da71e54ec2c4491b838e36946b2850f0f3d245e00782e3027a110a483c92b181a2c9c2b7885d1f7d241620e8d1891b3236485c4903aab61e7a480c6a90d5630ba172c6a50ace55542de844f12560b9247fc00f24422914a728a7291ef153425248f3881a4482030c06126e92386850879e91bf0c6450b48db8b9a15ec2be805b1f59236658084f71156453494f90a723c5228640081209113003c42a85f68ff70b0c3fd913490cf0d7c8d747a19e261cfa2ffc383042314ac10841ef83de23da2f3d0651079096670e82588b5f524c536425984b217fc2f342578e7216bc39b41538586054c03e839d01ae0bbc4818888831f063c12b407580ea4a222e8c88300f2219227dc1e7252e0d72257c4fb09da1cfa160cba51b4d066e2e8819a8243003c57940c58d4e278c4c789db135a26d444182c10e9a12bc3d0873681130ee433b89e3115e276458a89db1462175c16191351cae24ac03b85610ace15bca5d948510c2219c5b988a1113a2a2c00f85cf011200440ae83a506c6017a044c077142e022403880c50242523a46bc2b504d123463ca92dc918b0c0489890ae917b4354441470d80821c3245dc3231f3250f4a1348b18ba641bc8c147e191063eb444d87e0915b118c01c43bd9d0204fc00a83bd040122ae038937a9153076c6e792b0914f1d4c1268dc4914b18543a88cf491471d4c1b38dc491330c7c97e8b9d07ce027c57c426d861a174c03e826d100d221603b8d808877054403e80ae8267223c1658864825f04bc0998f608027222c009843a90e7175461f4245848a4e3a346c7eb0d1a1fb23e7c5530e1e1fc21f6c7cf0fa221443be8bd1070e18e40b883ed236e1a7a437c5530e1e1fa242cc8510e2a20f453f8bd090a70eacaa2484f85720ccc1f4484d8ebe22020b1d4ed02c50f5e19983d6868b00b46b8834490972c4c5b985870cce4742045c5d31006278c457808b185904e618f8e8f07ce2be409c922290633c9c318871910a23da434c88310796210e89b884197624e3a41fc2d50b0d20c679382b907d23a3c950935a904305cc20a8b4b260d207600f8f389033023431fc63f217120567a28e5890230ae4a1c480f80fa222a406c399161d202e89382c505d51c5e19c8717221d202691780008ffb1c5c6f147e780ae15fa13ac9d9182627844e18e9d21ce35bc13a47e5810a0bb40998f5c8fc315fc978805c8f8337042ce47bf86ba1ed6146823a822700a408947a98f4a1fb23d1c2b909d23c9a3ccc2b907d22e64859813b16711e5e49582cb0dad1e4674e8795161d1a5e96186968e67276c4898ba50c02369c39980da8f1711a492d477f8eee3b6437c81b328851de689594da8edb279443a89d9162a0e64a7683c0824f0efc09383c48ecf41341ae47578a961544428934f16962e6409d817117be297a109c2130f4a1baa397c16107891c9618d8e6e811f05cc191837307460fac428808e8e3f119c3818929150e4e7a139c64d25c1008e01182c11cce1d5c29b85ff065e1a0434482730ca205746c341af8e1e10dc2a9871b095606bc00d471ba3963a9238cc31f0aa2152c74795448e2b4be46b847139496488a386c03d05d91c2601587b48e0f00e43328d788e03046c35146fb82d2024c06546ed8072152c3328eda8dd3389c02e46e79136223a1ebc3d7280a345a370cefd12b117de79e84f10bed1b5e4d588c70e6e1ce416484b5095e088c58e42898a420c040a48bde83cf0a24a69418d831a079a0cdc01103351b4e3bc93fa8d9b00b45a5811b05b11b1e20e8b891ce91a5e44582808bc343ac47d89f10bc223aa18ac0110532384c18a42e5a802268c1728be68d231e747cd42e985d22012345d1bb0f7e31ba342caf315162b8450b8a311492070c926467b88d2364a336c585081a192656b8ae920f22bba321c32d21060c022dccaaf0b722b2a31fc01906723904ab044a988ca1524254421d8436097410e463586d6446c6e2462d8e3a3722315cc9710fd184608d838b05b105de3fc8b55182605da2f8c169233203122f7cbf50da117b637c82128b973d0c8e945c79e1e10e479345c39d261cfc37490268b7f02cc44580fd117916ee1c38ed68b6f) (ReplayFast.packedGroup 6 0xc1c54d81210ef2012400e8aa5153a40cc91e801d0e42074c10d81d720e12a963198aa102422a6c18394b105ae1de40d288409543048454d83071f3252c416c82d700e600b40d68778953b18cc1838845153a3e6416c883d00e62f4254ec633217205e6422817883a70074390821e81df074c0774a9b926604822bbc3890aed24ce53b830d14910c261848aff12652a265bf89e694fb0784077480d8ca22c3a1cbc3971019168601a85a094f71b5485682dc870b39647238385160929e621494a4937b0dcc1ae89bd147d08c603994e10dfe345c21c8431005a4e340ea823094eb316405a4a738dfa119c6fb47019f7616921f8c02d0e020b6210bc62114862d2c15b876b25e60fc210ac215042e1c7400e4a69a42e4e321cfc70505720cfc8d8839f16724f5484947cb908e0f2c9ac83b7107a553424e455982ce1562362cda5154a1b92355c6bf0d8a1aac126926a8cfb158467185c50bfa31aa2acc0951b510bce237946128f206dc17985ac8a2f502491e42f98b0a2c042338b130036128c27985170ab102c639689e3131e276460989db132e07b42b8847715ae028c0028acb26e21d0c871838303c610340ca93072636285c6fc8a49016252a417c8dfb155e2dcca6a8b1281632b2c4f188af13c2270c3258b13155e193404086290b16015482b80b10cfa07e43e54a5f8c3e3a92311d38d0f6e53f4116923c8b2317ec7ed86228a4b431462482fe8a3f06c41909324846b39640d785871d2a3a842d291bf08e6152c34d41dd8cbe19947a28667035e161c2c28ea117f24e740ee8823035608d2032c0650559082e2a58037108a20f440d8f990712316c105870905761c9c9ad851f0fdd082e2a5832105fa082c9ad86988417152c10585250d310a460198845107a154c24e8a5f0fde0a442c84a5f908a154c24e8033107a0a0c2c8c6991df2175c18286a3012e4992074c59101d2208a52ecb392092042401c854b288a1fb2529c03916723b12528c323285d291e37c93f51cd107ae0f58efc948b00ac013864687bb1be41ee4a438c421894016451fa7e2147c27e4a3d82d62ce224bc8510aa61c3c91a87f3092e16ea516cb63055914962a585250fd128964318f3494230ac414887ee94171be443c405180120142504c54b0cc21a7a503c42f09f9280e2a98d1493ef2d2c2a88eda81c7038c2fc440988123b824fac6ad26cd0f462068d0e844f35442fc418ba46a50d49574111844e06f40c54061960210c458090b909ee19141e88111035601824f9c2d905ba06c41a345ef8646429417b45738df2294c36745319bee519404f898a8a2b076c84c4375886a10ac5a594e909b50a2e59c828b1d05063e9498f6b0df222cc0c786f90d9e39a4949837526fe2ff46fb4375806e1eac0f286f0831f0dd473486f9074615cc2f7818f06ba03a40068b39291200b450285150a6127a60e190dc916710c43674749916604b23a3c7490e8e21fa4efd3b921d901662a7805893bb0a9c0d981b10356503c18f8383106a14ac30886cd0bce42ac27b939b0d9e231418086f9246d275e3358669007119064238383054e503c77c8799107a046c320802b036a442c8ac93b88c27184c7c940d59226243c76880d51eed27564898325096a178a4e9c453082e07a2192c91312560c947b3490780ae3eb241dc607061d1dd6344813f0a0619443ba47f98372068212cc6a70ace454c4ed89d920e6244c60981fd05963b447818c5d04b117ae3048fac8bb3374487543578b9e14e441d85d90d11053617581c7200e241a094c39501ae0d5c1aa83bf0782090c11387f9059605340948c5d0bd51dee3569021257d1c6e356879b16f106be0d7916707671e1c96641af835e1c6c3bd83b28f2f276c3cb89d893a30dac44049cb8b661ffc3038b0c92771ab47394733a5920f22160c56713b61ccc3a882c0924b15847d5901286132bf4492830912750a2604b8b05051239624e4c70322e9271e0f09174938b1f1c27087c893833d148da8038851f456414792fc937f05bc312869a89af1fd426b40218042290a096c7f90259084e37c82128f331c143cc41778fee05da4d7c44f135d26a601389a888eb251423a48198682206233ac6652a79175e2eb86748c8b175c32248238bae208a338c5d70ce1191e2eb86468c83175c32040078bae001a4dec5d7196500262eb800889a3175c26844cd8bae1332269c5d709a503c62eb80f08b23164455e49b5a7ca2af2313c6271579038e0718abc8c5318a455e44c389862af2335c66b1579198e3318abc8cc3198455e465f8cbe2af2312c6251579188e3118abc8c43188455e461f8c3e2af2334c669157912fe25f8abc898f131c55e4901801611b46fb44d78fee2402240c61509ad11fe23f8480832f000c0cb47df86722cf23edc7db0fbd084e3b282128f330ccc3cc45f7a15a17da2f7c00b0bdd0ba618882e89363158459249af8b7a479a4d4d38502410e463038d6286170c2c1c84831866620c21cfc851073d1236381848c82f300a40bc49a5805253fa2aed2150ab926862e69512933f099c8f04921a5de2482478cf0d11e1245e48b92fa920b172448249938e2236fa439c31b10e510ee185843a85f30fd417c42f786460bda316c3230c590d4638e835093234d2c09044a98e0612a24a1c70b128526362ea8cbe93170c7c91149898f56))) (q (ReplayFast.packedGroup 6 0x3be440b811500a6251c0908f990c76200c4f188af13ca21d44c789db1226243c2c782e106fa0d7c050838f142e29845458ae91596057409480b5062a28c41908842816b14b4327868680ff014c4a380071f3218ec1be835f024204544208ef9100629dc4ec8c1302fa251c0508a1714c22a2c5578acb0726193495391411e06112c03f40a193ca21d450b9285078102260448a7680f7001c7cc896b00a6001c1be93f306be04845658a8b14ee0e9450b4053800e3e6403d817900a502265248a1714c23254557407b87160e240244053800e3e6431d8f3b0b0a20dc2fb4007902e014c0908115104a001c03894b11e7622ac89c807b032a02846b981a90b121034214808911222dcc65e867f162e2282044c5b90111028685c800780a6001c79d807b014218a46b980b50b1210a416e817503524e1c2d485a726ea118c0a18670816b02846b986290bf6001c79d81210336251431485fb0242045440d880313b2278c58a898f02be03cc53b8a171a062922050c0070b0d022657492e515ad001e029847702420454039800712d600b4044807b014217ec3148583018a3d2400d80b50f7a16dc40089e313ca263c43a881b159629dc56b8a1714c22b84518815d0ba6331c88982990ee902d605a87231dc50316050862900a60224039800712d600b40908115000a315c2db881b106a0314400833d13b103162db81ad0e3a0ad446b95530fd637b49c6823f08be00dc01991d10ce216aa05ac46705f21c2c38040a180a6022403d8073000e25ac0168055024204542c2840d01423d2400285b7100227844f189a7115e2b2c4aa8a7715d22b5c50b8a3115c24b940ae80af016a01dc0f885a9088a37d2050c0730112014c003858512d600b412281a90142253c0028bd10e3a0ad446b8191045a086424d84930fda3d942d2400780a6048404480c500f6001c2fd86291ae6066e7a48acb14ee285c518813313dd03ce551813308e901ee1088ab710b5001e044881b018a25140298121022a001477c88030f7a251423b89d913c6304c4c78007159629dc56b8a17155e2984570813302ba159c8a092a703fa2d843438ec700f6114c58d853c800f304c4a280730e0625e49ed801b01e629e49c680071252168c2228db5155d03ce2698cd909a1031604489450242526c04489e3115e276458a80551036057c53b8a17155e03cc524408980a6460431980531fe616d431981150cda0482029c81700a614ac6b986290c66048408a80c500e252c42bb8b01081a206c565880127e6276458a8a8b14ee2ba456b8a4914c219fc2e786a701d602240bf92e4818b014c6b9852b0c5218cc2fd8121022a251c06282e11e92201c4f1898f033610342c182dd032a0964137827304d909be12c8c8d25ca16ba0cdc19b0b1109b640d89e510ea278c4578947159628c45458a77142e298466386510c9e0c520cdc055018a04540298633128e0484295819b15962a2c53b8ae904de285a0cdc0530c660012062c0530a5635cc062817585ba06a40ba40c5822a048402986330c5214ac00280c51ae6206c0cd826d14ed066e00e8d3508da4e340d4894f0e0a0a120bac2dd035a2592062c1150242014c31980c50c5104ce3268aae818b251c40189d91826285c5658a4919ce2aba029c8170242045406294b110363be40998175128e00145658a17151629dc574815d05524ff43bb8a31100a27844f1894d115e066c439807700aa0fec876858b032a1b2c2068431249a2b1c7358ecf00a606dc23f830518b619c2154ca8b2962285c565894715ae1a9c13780550b160b74206935284df201c4f188af15ae057443980af016a28c403b941327ba2e440ca8ae1036e4b9423e8d6484b32b0c9728abe82eb04cc40d80c52962048408a82ab1e7601cc74a858502ea10342fb8833041a1a6c7a2864927fa3a84a878623271a0784394420d89e21572099cef910360314a588121022a0ab409985850b0e103402a8acb142e2a2c53b8ae9155e29840ae820d15ae4ff45188805179e21ca106c64d16661d3c3a6825882670314a5882ad1df2206c09081150556201c4f089d913c621c460988af142e2a2c53b8aaf15de2984ab2813327fa084451888330022303c6608195036e0fec1d886d514ea188c02a84390296493c1da89188267159c5778ae9100e27844e189d915ae19243a194d103fa09d420888d1026503160908a77018a206c85c82ad1492285c5578a61192a24244f2949a818b048408a90b9018a0aac2c2840d0c92161479d807305563a8491e8baf158e10e40d9894f05ae15741068ee70c46172a062c121217229dc08a89470b2a206c77c93f304da1b645248acb15ae285c5458a6115d21a9c0ae915305860e944ec89e313ca41cc1b18361162a263c43a80eb07860d5c13789d9162a276c4cb80c51cb6202c0dd874d055109b64a3880313b627844ec89a7162a29245658a17151629845748ae11aae0b0c136879d0e36071c4e686439cb6223a2cbcad729422b822cac21110b61ddc66889f3129e01cc0ca8ac70df21a1210dc0710b290816420802c81e300a42cb858b085a4e1c9d09375271203c208ac121022a074e46f8a76822b2a8431d81d315360c1c94080712962086c0d2858b085a420c9ba811501860814321421b8242075e53b83171461074e4888aa50c6620fc55080290056) (q (ReplayFast.packedGroup 6 0x2b8451891df142e1ab440082a50b9a27845c189c3088a533c72181ef0a5214042b084a3298a02ba0e6c8bb05ee1e0421a94ac839704bc010809d005d059632f8e58825f205c40d800b004200bc041942b005e008400580831036001c05388ff1df22a7c5248ae915c229842b082c3241d020e37e90b4801700bc01080830016048404e81d68017048440b881b14c2001c54f8aaf1fda276460989e1134e270c2d98e8d15de29dc04182e1005e11dc33b8ae90016477c57086ad163e483c5b68fa5299e0b24165812f10c20a7415281ca80172ba440d8007153e2abc7f689e11386276c5c385b315de29dc0418021005e11dc33b86fd013a4e445188d7103a203d41c5800b0f1e390ca6481f90371002e37e81090dde002c61c846102ca037c48f41b99fa63cca097cfed13ca21d44ec8c1313c2270c4ed8b870b6627143e480af0a763f444ac812f04f2222a041c021005e020c47f80a70611020e090881714ee00bc23b8677000e206c9f98ae9153e2bbc7468aaf149229842d98fed0586276c4f089d913ca483c4638569170e204c4e18b15182621d47e891351aae32543f2808304222194430885d1182234c3a381b919720732108c7951d3a1e4444788611282020c200859c83df197c2d241c583de07143d88f44838b07bc0e2916e83df119c76281ee83f31404281896c8043205c01041b9853a500c7eb865c815f2714057419f898e13f2010c02f000e206c0cf8121153e29840fc8a7703722b5c5778ae90b1e11dc324802110020fe420689e10a52270c6e394470e1628c20fccaef15d229dc23b86770f1e33543c981f11462075c56b8aef15d21a9c3a18649100232ac20b841f13c227644e1819903f235120f8c46703e107e6370853a83e352540f7cf451625067e40d802f08ee19dc003812114ee2ba454f8aef15ae3a345578a610e861a9c2d991f321c653444ed89e113b20b244cb89ad13864dc464584171dfa23244ac819f0a761e4c27f419f865e3514151819e8373075c18c830d142e2cd4524402195c22bbc66a8ae915ae1a9c3a18121100232ac324800f13b627840bf89971386269c01094470dbe45fc0cf88cf151d066e43282d082af1a9471d844f0d1500be40b802e8203198c01c40af9e661f2202dc561083e3cb2017cae91036001c0cd8aef024229dc5308a9f151647a42e489e113b2278c4f289c3134e22bc43a81f90422533c76981ef005e2b84356871b17064c842228449036e04041c7839507262c3c44092fd060a0bf450b8077060e016c0ab80ae8203048454f8a770202075c51882a51e2a3f5c89e4101960a147a017c0071036066c57781f9042207bc1708a8b02422a7c8f489e113863b4c53b94cf13ca21d443889db170e172453086d903e2075c00f8a31054a390c297802f072a0e4c4478b0f11aa337c44081cf078a03f40808fd4805f04848f489e11386390c29782a51da6533c4f2887510e22f1c35b867725320f0c7eb823f19be220c017822504fe06e445f88cd02c2068460741ef9516048454f91e913c2270c7698a77299e279443a89d9162a269c53093f314920c341618d57049628c40f78ae10e3636949078e5f23fa21fc1b1876c84970c346ab82c3054a390c4ba81bf078614bc66f94ed161d07be16181b103dd08460fc8a8b024219dc40d819b15de001c54f91e913ca21d44ec8b1513c225344388a6114ee1e3c66a897f0f261e5410882e103e2075c00f8a31054a08fc1c78395111e23540e7801125fa285a11fc2a5024247a44f2887525320f0c0a58ef90c0a337c5878151142e025c85e42118242298453b93f314920c341618d57226a06dc37b929b088a28c4152897503760f0c7eb836129da3b244658b0e83f32a2c090881b03362bbc0038a9f23d2279443a89d918262c544f088711386276c2e48a6114ee1adc74683d5155e1b640fc94cf1da608fc170824303ae28c41528e430a5e08440978393111e2c3c46a8881039e12149784211a3d227844e18e430a5e0a9476994cf13ca21d443889db170e2f1c2e486771fa2220444183c3117e233477c8211161e0584112827f0ff2303a121c6ff0a1908fe5c3812114c229dc9f98a49061a0b0c40987e51fa208762b48c2e83f31b6455780071d1a048454f91e913ca21d44ec8c13162a278443889db0b92298453b86770f1e3a743ca81f905c2532c00581d714620a9410e838f025e223c46a81cf0022285c19188bb01360bfc31b87810a86420c25e8a06843b0a9409091e913ca21d44ec8c130b924a641e18ef90c0a337c3c882118cb204947ae41f9955e2e1c0908a6114ee4fcc0448a4901520c3416188131fa2355c3f291350ad23b2463f41f18dfe532c6c882930a2907be37f82f3080a51a2005c00b03c232a4905844518b622147f7419b800e04849b18a9f23d22a2a0c8c40f096a111c45c417da58a19220bcc1ef03f23814245839d16cd05d68238aae82bf114425888b882530e4c7a84115805e1e5412b40f38c063f0a06acb731626119c744809f195231d43389387003649da062c1951b4502d6196821c80ff3b2c707827d049501ee4ed89d913ca243c58a8c1310ea0efc56b8a4914c22abc56582c30eda0d4c2b3813301aa41cc12184d680a72b5c5248a61155e2ba4161856729a1001e0038f990c7642e40038f9912d629dc003807b00fe) (ReplayFast.packedGroup 6 0x44c003884907060134143940f054e0c7c4a1928902e205cc9dc90ab003609945258fb713161a54620846509450a1e0268007102e044c000881b14c22ba45248e8d15ae0c4c16191a6809b001c40b838302260134a0782a7063e01540ca8287153e2ba47468ad715161d0c363428795322b44571931125722a1213fc9c704c9013640b8113009a17ec40d8a9f15d229845248e8d15ae4b1435384ea809b001c40b811310363edc0268ae914c229247468ad72a8628c2089c11304db3cec31980071f6e0a9c0398fe31861044e3198007109209b42c2827f230210e40898285975e16ea13fc63304da1614206800721723edc3a0859704f318cc0038fb71fc61614425843d08da34d2139cad115122b8a136c81704da09cc8c083d484e7205c77c881b00a509b6003884904de09b2138c483197509be2ff800684db001c40b88490c660e0c2ad93071bf219b211fc65129da1a0a0a7cc0d206224aa005c5fd01ce15ec32692a71f963bc4005814e841f193c40641778d5a05da0c8c613120d056e3d291bc827f14444704007902e001c090400b8c1e4802003c00b000e03e411f8ef90322056c3bb800b000e206c53b8a9f15d22b2c3ff85fd0ac229843de89db13c2278c4f28b871226269c457898f10ea15f42bd820f00aa10346878ae1139a0b2c16494ad11ce28c4960813f198e178c768805d09661b9a09fca31041e17f417081330c9a193c17b888f10d6285c432895f02ba0c54209813e84b3493402e423f8016001c07c8ef90322056c3bb800b000e206c53b8a9f15d22b2c5248a610ac217f480882c313b627345c38ae107a215ea0adc15b02410746a1482da82b7002c0038a9f159617143ff8007153e002c56585c515ae2ba4353819113b627844f189e5132e2e1c4898871134e263c43a8ef90ac217f44b9805b125615ec2be841700822b2c53b85c5041e17f42b087bd02b641dc67085e303a21a020adc04115162b5c5658a770f7a04cc327825915c2056c0eb8319061a285c09e8a4882b70154545815b20ba08fc518814b02ba285c19c8dc284b32b5c53b87bd04da075c0ad825884db2a2c3de93dd08f6292450b843f02ba257409f415b82b6040c09f83c507822564138888a84b32a2c3de823f02ba375c50b423f8d4e1a24798874f18f21b02108c5650ac627844d389db132e21fc82d893d1cbe2d440cb41f98ef6222a0bbc9db125627844d389d902ee407c409869083971a9c3a781ca83a312cc29e805d113e257a0e5c19d0d810646002800b80160482082c5610d5a378420e8c630d7e0b2c30486d71329002e40b81cb001621140038a9f020a1ddc0c885b30b9217341258aaf151608fc50b4191800e2a7c00581050eee3be42b0881b14c22ba453b81cb042233440e88ae103ae28c438786ad100a0f8c54589db13c227644f182cb170e21c44a689a7182606445578225142e00440fc89b1053e456c3928195049e1b543cb840d0dba12220fcc561002226c410583ad0af640e426f81f88417106420781f983d621fa0c8c71b0d5a1584227819126ba37d432c8e52820b001c54f81cb020a16cc2e68aaf044a285a082cad704b22b8457486a7000e2a7c53b81cb00161ef433b8ef90ac2041440281d706320c5c50b8b350c5a2abc54581f9089e25244b789a305ce50046a7955b16c2004e0988012820b001c54f800b15d22b5c12c8ae110363be42b08a610d4e29dc0e5884513b627844ec89e3132e2e1c489892b134e07f416581f90aa609b41058a3112624b040828aaf044a3a546bc8a170e0e199446d85fb052104164988c8b0ac21a9c13786c30afe15ec08286a720b6317422988b884df105c7d688651c3a18245558f668417002c2a981cb108a1c748d48c7d0fd20a1c6b8820b0f7509b635387411072095c3608893032a504c51841f9970e265c0038a9f00163be42b08ad70396211454592c518de144c2bd8741064217ec41e81f91f3109665748ad70d4e001c54f8a770396002c3de867727ba075c518824b100a276c4f089d9132e2e1c4a68c8b103629844498ef90ac2469c0fe82cb04ae096454592c50a2615ec1918609142e22048284259908a154c38187f30e12510c7cc9337107a01542c842578e822f4435f80f51f59092e2d985c9155e1c7c545423f8aa61c3c43780970fe6521c613945c83a333443bb81d0844b4bf4191828883f31c9c38441cd8cc21eea0e5c121102e072c003881b039a3be453b8a9f14922ba45308ae1061a158416189f5139a28c44ed8007153e002ca0a88051516173438e8a170fbe46ca0e8d3912885073640d93f30396002c0038ef914ee2a7c5248ae914c215840e6821115ad0736161830d0d4e24ac3fd92db13b601dc0db941515161c0c233916f0cce481a0e5c8170016072c0e881cd1036001c54f8aaf14922ba457086ad025d07466688308839b002c0e5881b0eee001c37c8d0f081a3be40e681d103f10846668877e83f34fcc4018a9f1d1a2abc5248ae914c2276c4ec8813276e0b0c5c38e57162a18241ec8b290e1a1ba20e8c777108a2544210855310de291c59c8d7107ed073618391eb0611072e0038a77153e2b5c5578a4915d21a9c186881b025f4ed4530402f952e1a9c54940218ac2550a005c121102e072c005812f005e008423b8677000e020c57781cd0ef2006c53b8a9f15d2))))) (q (q (q (ReplayFast.packedGroup 6 0x134003831f01ce0a9c1c18847016202dc3bb883d13ba06346b083dc81cf001c1c18847260e37f42b540b7800e013440b8847063e0a9ca0783831df202c40738ad9031a2b2c00d88c5013e292c57c93b90352326c0148611016e20f43a087db0fc62b5c54f8c6115163d0425240e7800e0c7c15380b10c821f6c13f40bd8ba60a6450b40b1809a334402680bd0162001c1e793ef003a0412058c04d000e02f41e780b1064e039c40b8ad902422abc56b8a8b0b7a3be42b380cd01e62a7a05ec04d01fa02c455780b1009a001c15c832715ae039c77c894b108e159c40b8ad90706326c05e884f20d22a7c7478bd101e6372c38e8a8a820b001c42383831732213c834875702d62f4424e906681fb001c423838306662e644279069103604ec5e887cb000e0ae4423871d17d602341c385e681e7001c1c18bee81cf49e400340cd800e0e0c15540bd800e0ae44238383260e3c9c3be85e681630134003884707060ccc4278b99103641a409d8bd1107a0b5c0d68d7115f2023411287ca815b05ac1d583ee815718bc73885a680ff0c9c918801d172501360058120806328e446d89fc8017001c0268acb00622a7c005940f00aa02c2005c00b1df1008e19a816d00da0332005c0bd146229241888031009a03e457787ff13c6263c4ec8b1513c2269c43889db12262e1c54f80230d6e2b2c00385610bfa19f468c840d00162b840e1936d15d2508c75d86cf032a1ca45af81fb00020a8450b86130156015c05682ef22ca1a2416285370269002e003838315962a7c518867d00aa43b407c87ff13c6263c2fe80e70ac2292418889d918262c544f0894d1386276c5c386b707721b640058aaf14e6206c5458a610a72181467682c30d12192c32880fd01e602a403f40f39516285c0088ebd0b4902f614980228063008c003804d04de14ac14e88171df220cc50b8ae9052628c40188a49281e0a9c18f805500e6065431e84db12d62a2a018c95515de0c6c40389e3131e27844d3894d13862b2c9b680bd151614e400880f31cd63c84245840d07ea1b542c5819500aa109c926924f09aa06ec2e84023800e01345658aef15ae008ca07805500622a7c058c67d1df100c600382a7032a0e0c56594b1142e174c8718e1680473be402680b101f22a7c56b8a49004628c4188880113c6263c4f089a710e2270c4ed8b87132e27645778acb000e25cc2b085fd0cfa016c5458d1901ce000420b8a170c26015c82d90e3020a2b8401894cd20ba1d643288fe8820b292450b8b87153e158430985fd01ce2c545188ad70db2206c53082c30d7207f411f89072a6e531a058cef91492008c5188311100227844d38aef01622b849b68e168163001c1c180b1260e285a058c6d91492008c5188311009a20045658aef0ba604140588e16820b29240268acb15ae008c5188311100227646098ce70ba61b6458a89e1129a270c577800707722a2c29c801109160eb41fa881b14c2205c574874321c6078c7148179065d008e77c8007066601345658023153e19f402a8c3a804701345658aef053a001c0f68ad70772285c18985d32246276c4f089e3135a270c4c78023020a2a2c29c80f31036298440b8ae90d4e1d0c871832f022a53aa151c43113690a76003833507063e82147ce8f0a490a1618f8f2714d22efc2168e8f1bce1e2a0c6c28f031a456204dce8f013509e604b8b050ab23f24456426d80aa25da089ca57149e31bc5264105800e25ac793404d800e01340828285022504160268007020a044e54f85cd0b66172450b8aaf10122a2a082c26d0226001c424810502e609e2082ca49022628c470b8633102e2bbc0268a170b822abc2c2840d26e226545aa936d020a2b8214cc329070909e613c800685232a642e48a84850b001c4248633230216144d28439050909e619a8c1e822718cc00390871f6d041631990b904f10136089804d102e206c77c8291153e2bbc5748a6115c215840828a49173e0a4c5184105820a0a4e003838322910a4614c8007009a044c54f8849052228c40828a4901060c4440289db053a0a4a025c2c30ac2036403c805700950a66003804d05320f4c0824299800e013440d8a6114920b0c5578ef902262a7c2b0829114620c4440289db13b22c54609829d05321bf40008a1701021f0433c429d800e3be42b0878303663edc2fd8e7a8533001c42482939ae226941a24291a002001a082c00710920e0c153831f03664a240b88344809b205c089810515de2b5c574804d23be1d0c3538a9f000e0e0c77c881b054e0c7c2b08a61032a344c4ca899d118e2e3c1658b2d0c121b5a026cad715de2ba43a186a702262a7c082804d15ae001c42483831df2503c18f856100aa2fbc42f8a8b081a119c57d8b130d1e307a082c04d02262bbc56b8ae90e860a4457091df14922a7c0038ef91036158453082c3020a273454589db10120c4c402429195ae2bbc57487431492044c0268a9f1df2206c2b08a610586550c6f08a3115161c2c85a4289970e265c003838312562cb416b85fb032a388c7db404d902e01340898ad9155e3a3456b8ae123be2ba40898a9f15de1d0c8c78a8b000e0e0c77c8289281e0a9c18f8055032a206c42f8b4f14c226544ce81fd1356231c5c78b3b165a0b2c11185ea851329240008313100a27640bb8c132a090a1e2b08dbc809b) (q (ReplayFast.packedGroup 6 0x183441643b588be118c74793a886531804548411b8e1e3bcc21b8ea5023612ac2a78328874f113c1c7436180220d82160c64d0581045e37c8b3924960424502803908d6148492386990d421fa408b8786874b0ebc82a4393895a178a0fdc5c9016d01a638885d50ec637142fd87411d42161c2c28d5300d207ea1c7cf370022070478d86e48717199c0b58851082a1a74aa783a6871305ac42885530cce1a8211ac2ad10a228b42a585d71e9d001e2c284391d42161c11a8665000e2fe4266876524061cfc908939c870f298454f883b14ed013601084411426402402643859506493c507438390a21c3c2a9876506c6280c0b58663056e290c34f437d90a2197c844837d0c4a1e1a1bec8510cbe422450182b714850dbe4288a091d1e0fba1b1c76504dd0876409821c81b7276c5d280db1b4d0d8630086971b4d0d5e45188a511010d462fd874119e907ee21c899283bb07ec1d181dd08d24ea21a2c55320fe4ffc26c908902e2006c2eb85211b7626dc42890890aa641fc9ff84d91bca05c4901801b231a0dba0eed253125a3122003c00703b90a2e003828a867b001c52240e9800e03a2030c00700c10cb600388228653001c3224327800e191a18cc00711110c5e00391e28613001ca10417b800e05ea182c0071c010bfe00387ac85fb001c51a410d800e043217cc00728810bde003892085e7001c59042eb800e50da171c00723210b460039312858f001c7cf42c5800e2152157c00710ad0aae0038a148553001c3c642a7800e1e1214ec007145d09f63b0884c824f049c39741c9800e2b546d38abe801f09f40e4800e85271d7c30a8cf48513164c6b2427f8ec220ac12686c083f724b40fd426f90a2480c3f487eb0a964dba130c2c7058a3e6a0cec5532aae033209dc7030aa604ec0ce91cb04ce09843f88b3902d6132a12bc75b0c1633d20fdcf450b4907c630f869b021617e491494631aa216120f1d2291ba106fe3828a870f4a398c8428d251d063d148d085a682f31c142a98ceb16d205e40f8419d90a21c0c09d85531d56472a0bccb7323422ce20a9c5530e061baa0a7c1070d823e14126861c82771c0c26c93ff00362ce4254936f1b1904d62a987030fd104162b0814e8147001c05140f385c60d4497d40e790a205cc95b8814819b154c84486a323263d1205bc7ff0163558c4ed405b800e2bd2026c65f0b4d012e1968943055d008632f8b1280171b4c3664007809a001c1c1802100161ddc24b8fb71ae20adc0d9811914f500c62b98c4b1a1d002e09080210016033456b80070042205c005881b27de3be405880e7009637e40188a2b1442286c4fd8a190d4e15842e691a28097001c09d810507da3eda018c0210016001c40b881b27de3be40188a59149e27fc35385610b9a201c4ed8997170e0a240e5831f1466204c80f88db04ae1372018c0210016001c40b93ef1df2016c2fd8d710276090449c80f3100e276c4ec8b8703fa00c454b8a0f1482012c46d4031900e276c5c391a72a860b2c018405b8042002c00393ef1df23edc5e88171016e016c079c561153d02de83f844080b7008400580e7000e0fb40828bd101ea1d0440b93ef1df2201c4ed89d9132e2e1c0fe80b701e6469c495908d152e283c52086a91506016c025905b1ce904160038383020a1c641d48f4510b1039e010800b000e4fbc09a80e70636285a09ac0b11461039e010800700164fbc40d8ef9102e04d409d8a6112a20a1c9e780e6827718e400393ef01620414a07831f0e323a3c9dc90ab265a1c543d590ae826b0084003800b27de254440389d91826276c77c82871092205c40d8fb717a205c434e864b026a296452790150d4e0c7c14441358016008400393ef1f6e2f4407a874112a2201c4ed899713b23be4143881703fa02dc073d1a715d102de00387f705860b2c36086bf032a06747d682a7147100860108007016e09bc423804c816f3be40908021000e0e0c05b80b10772002c3de881b01ce4c1c1838ad7159629245188e1714c2285c2e99543100a159c2b7856d13b627844ec89e3155e265c43889a7162a263c0e5813b026a2b8454a85b715160044727905b144904ee01080070ace2abc1c19307142e206c53080b1146202dc5248acb15ae039c18387bd0772192c327813b00222a2c2db849f0cdd04ee2b6856f058604ec17582ed037e06ec03e864282770e741cd92c9092244fc43041358586070c88a8b272582054c3cd92c90922218408ac19903f5008609080b11462001c0058847070600843bb883d0bf602dc07e881b102e3be40588acb14922a7c5748a610622158416183e315c23b6437c85731a1e06ac2068c4b1bee29cc222813303d22aba010c007016e03f440d88171df202c45188ad714922a7c574802114c103f61718001088503ce56c8b08816f04840268007063e039ca078055054e0e0c4238ef9016e16e40798777035606cc41e85fb13ba1b340ef84ed09ee102c2228acb02662abc5918a9e81e701340038ef9063e039c05b82870b72206ca078055102e0e0c05880f301fa2b5c5748a9f25722a2a082c007063e0a9c1c18847016248741f482b7221503f6003831f01621c0c2468979138e1c4a079c2870b722b64565813315ae2abc5748a3114c22a7c57085fd13363f644e9896112ce23f40fe8efd16563b440e5887e816f) (ReplayFast.packedGroup 6 0x19fc2c680c52765048e091805a82bf0d9c417412395ae048c0078ae1155e298452486a5058620044ed89d9132e2e944958b1504fe159c14481c7192e23248d681e3169d048e56b8ae114c2003c352880113b627844ec8997170e2e944d38c1304fe2abc0918e8d153e07f44638c71017a16cc165887f1f5a2db43f0895303d61ecc10a84bb08a6100a091c00f155e20044ed899713b2304c4f089a7129a21c45d286a5063e15e457480cd0246057c57787551782219c415415f863e37f455788510e3220846dd8a170b8255945b0815f015a07ba0afc821142e21443de8677155e0ae415b8a3123960d141d38a8a824720044ed831f0af248a457440cd9002276c18f857915d22b2c14980db245102f630d8f22801f2b5c0af805b001e4fcc05e8ae1153e298453b8a490d4a0d9416189251002276c4ec89e5220a265c5d2890f203e2c5443a827f190e0d4c1aa81231c09003e56b800f0cee057c05e8ae1153e298452486a503220b0c4008dd10eaa1d7c4ed89e115de407c495894d0ac2197c06681f508822a2c9628a17003a30cc1028211146108164288dd106660ae43ab82172a0e0812119d0131a12403a108c19920722c6c82741f58cbe21440b98335042e1a72066c65f1ba221442a98389019a1a8410283df042d003e0af80bd01fa2b5c40189d9162a27844d389db174a265c0af80bd15c22a7c0518acb14c2292435291db0f7a3c9414982c304fe009443f800f125626ec48d8e5e82bf016c56b821102be19dc05e8ae1153e298453b8191061e07d46e8421195ae084457042158b9a1584303900f03fa015c46d4211863e057c33b80bd0d4a20044ed89d9132e2e1c5d2827f153e29840c8875515de078c07385610c0e285c0fe892b0596236a107c71910a20c7c056820483231a9440089db132e31c467a8607032108163a08dd103df480c3f7419d9d2a3d040f741919002276c4cb86a5174a09fc4ec8cf5105636bc1b482bd082e21fc2ba81ea82bf016c56b815f1002276c4cb8ba5170e276405e858f15c22a7c5658a6101f228c41848eb90d4a31c47928869042222740fe892b19a63464165819100b9057e05e9305125a02f440089db13c227644cb8b87174a25344d38ae1153e028c5658a6115ae03e418487bd1e4a476c3528cf504fe09f44d9815f07ee15842a080b703fa064468c415f8d4a11141da86df2ab62a2c9bb879e817b02f402d40f190a203c208ac40d13f103c63db8e9501e23a3c1d48665186e4e4cab9863103524c72078c719063e1edc90e954500563f8cab98a111e8902f6078880113b627844ec899710e2269c58a80bd15c219fc5248a6115ae28c433782c907720b0c35281c31d722c9c00782ef19ba24ac1ce850f07fe011c248888f022a219205ec0f11002276c4cb8ba513c602f43db86771d2a11240d68ae114c22b5c5188a1705921a9475c8aef033a29dc18790eb0bb217ec306860b0e82480c2c3858511060094206895f1302066472d892b0596416c1f9938d02be14fc1d68a8b009210ccaae8233099a1cfa0cecad71d2a1edc18f88510af22ba46dd920304de067439341ad8c3e161c107858481e303c402d414d835a06948e5820481e303c405e8a61081220044ed89d913ca265c5d2890f162a21d45708a4915ae0b0c3528c0d04fe0b24577821527e603ac53b814d038e0d9446e90d704ed0b2667f87550bf6239210ac80113b62e9441082b9042903c605e8a61081203c40f6880113b627644cb8ba5121e2b8456b86a504fe29dc1b288dd0bf618343058585081a1b0c93582c903fa06042ef835881e30c8474a892d1e4e3d1401c863101e216942a18469144629a210ac2150b0a17ec8e58cf5023a0dfc3a093c4842b20044ed899705720ccc352840d1b5e1b0c3a08dd1032a556410a8d85036e07cc8e18b80881302f430f8585081a20044ed8997245227e2107c65f1d2a07bc99485f92452354425f8408817b02f402d820f1002276c4cb89d9162a27844d38ba514c22b845248acb15ae28c433786a505860a4c7928eb919ba2c9c4408d9e841f083c5308365017a0ee49f98801061e17ec85c80a0841f02f45308a77041e2b5c40089db13b22c544f089a7174a104c1b3836915c229240518acb0d4a0b0c3de8293221a003c4958883110e396c4dc891a87f7189c5e5420f8666200420f89da832f01c485c8f970c4e25da05ec05b017a29841b28413017a20044ed83fb14c102f621e84491002276c53b831f087e2984209835f06d20d9c16b82d9032a015456b8a17146202f4060c63d151502f62b8847713c2269c43889db1226265c2c78ae1159628c405e86a5018239fc3008293130209f4441893f041e24dc0cb8f871cb6178a224c18d250110fe18f841e887b20044ed8ba5087a298487583651ba2104c914443d9002276c5d283210852104c1af82d914ee29a421e8dd1082a072221ecf27085a19ec7478bbe88530c8420fd22908332b5c20ac57915d1104e3b184018c022b2a1fdcba503c643aa1fcc92d076a0fde4eb85a484ef182c306887f1c3a238c13b43f58cc20fbe2a394c2843b1f9410e42a18eba0a84415824d1be50fb63ad853519ea138c1d643cf89723a2440e429ba13a179406c885c84931d743e38249105502be587829b015d01f60e38da505de01f4a0543c594ae43bc52a43bf86d2))) (q (ReplayFast.packedGroup 6 0x244c78f807d0e5a031454f86070ac2423c80980bd12a60d7c441811114920b0c6068fdf020a1ac406c829b0a1248aa088c607216e01548078fd90b9a2abc1448a16818b01f405185c7010f1edca888363018a1ca203ecae115de20044ed89ad174a4bac57491df105220ac9a08cfd0d5a0d3c2ee8fde807b01e45308ae1001e1adc3de8459146201f454f86070ac200f452482c3027e21440438aaf0b66201417483e3135e1e3c57484791515021e5188a4903860b0c54f8561010e2a2c00f94150b92276c4ec83e3170e2c54574857b22ca1d9420686d500ee0654065924d142d021e52482c3153e1584404826f15d224e41f1403d80f201f454f85610c0e2b84007845914621ef453086b705c2044433b821704d62abc54593ad276e2e5ca0a844f081e276c4f089d910e225344d38c1320da2d846da88770cb200f41c7808680fb003c22c8a3100f22984570807d14920b0c0ce8aaf035a06bc4108a8b142e26bc4c641ad955e159c56585b910020ba483989d90db641120cecae108b228c452481c305861ef41dc80c903e6285c00d8acb0ba6046c40083c913c227641cd839d10e225344d38b15042a459203ecae1001e01e413481f515962abc11688010266159c54591c913b101e65308ae1001e01e4577880113b627844ec8ba5134e2c546098f1f033a292416181ad153e02f47f5908f110201f455785b30fca0dc6a05905e80fb01e45308ae115de20044ed8ba5001e06740d68a9f017a3c7c7f588831102423c52482c313b22c544f089a713862e1c05186b700fa2a2c1238a31089a1cca123caef15c20ee40f6922925d62ba48ef87c70f3a23d2102cb4b229101f649b84771012285c2e6807d1cbe3f7c35784230fce21920d6c0a314be187c85c81ef0399067603c8aef14c220044ed8ba51e3e028c00781ad153e02f47f58883033a081423b81cc840b003c03c81ad153e028c5778a611002276c5d280bd1e3e3fac441819d155e16cc74689e113862e1c33b922925d6477c3e282750371067654f831f15c206740b28a8b142e11048b08205146245542cc8011032a0fcc5af863d037a015c4324205863e059432f819d0362239c496931d21c2013c97f8621220e17e20d6c0a314be06b40e6d22907a901e65308ae1001e1adc3de84591462081452482c3039a2a7c09f8079155e3a342d9880513b626bc4e68a8b07062ba203cca3103860b0c3de83b906fa2a2c00f94150b9227844ec8871129a269c58a8b2722ca0e6c1ce80770196285c03c924c819705cc19a80ca842b2a2c5708a311492070c50b868500f31c9403c8011048e1244362850f0a0a122a09fca9f03860b0c56580f9061220041e4876319ea27844f1839b073a0da41b389a7131e085483d84e109ca1a0468c813f2435085640089e1134e0d5c6fa8d9f2641073622c87bd039a2b845188a4905860f241cd839d15c228c440089e1129a21c45658a4903860ee40648123142e2a2c4a386850e4a004412391cf09210816007845914621ef45308ae10d6e0b2454f8111042a081438c82ef155e3a3454593ad09b6505431089d9218e49ca088ca9f063e03e418488010ec633d44ed89e113b20d7c1b48367170e42dc16b8b2d00aa06542c08cd309ca0dc43fa887f20f6044477e4363887200ac3b7804906b32b1c36a81b10e510d46014802702e20e041f8426b8e320c7c22c870f0316006c1358029070253a4aa2842b1d1e1174252426b88b2062c00d870f0e3221443c384db10de280c21a82b1094a3b7c291426990a20c7c38c8dfd0f0e136c21c8631295a162c27e938d097a1b5474782d507d60fa40b5936e845b0c7c6fe83b2840b0bbc10241cd90a2187c91482a30f0e09aca5681ab087237bc5a582b704d208b40e6854b00720d163319196839b21447b181cd0d3109ae151826b0f0e0d1421c84310d964b7a1a2c61f0daa162c213938d0aa2130c7b942a38c3e05c41c08073023e162c87682a285df214418f802902e21894aa28a091d1d081622c818b003648a4387871910a21e1c26d8a0310de188421a82b111ee13f428d87ba80470c7c85280230f0e136c367842f2abd0166387818b003601640c5801b0e1e0c7c5a584db29d210ac255916d040a1b3a0c5c31f0e1e062a164c31f1bfa136c21c86270b090a269178c51103909be387838906c5085e22c831f0e32039c8b088c522aa166404f832d0eca0d8c90186cb268e19ec9b7421588b2197c18f81650e3223148aa91610b3206cc5218a7f09b6461426185f884230e1451542058fc604e2062c4371d4a031477941f38f6e48f401584db06fe06cc4288787056e0ec413481f3169a188c2138f451682160c61b92e306ed07d622c831f1bfa136c3c3802b087252b42cc88b3065a131433d85c31d1e48720f7c65f035a187c75085870b4a168423940c9866a0322091c4371d4a3bcc1fd80c586a2109a007c05b0246003c5708aaf14c22b5c53b86a506ca200418789db13c227644cb8ba5134e304c7c2956f21d6321c13f80c51d1a2a7c0fe85b30c362db413e887f1366240c77e40c595ae048c570880113b6265c3528ba504fe298453b8365190e1764ab7830f1f0a27646098b1513c2269c2fd800f155e031491480d30ace2d8430689b9125607f4481887f03230b2c42e40c595c21a9455785bd0b822a2c50b881900e2) (q (ReplayFast.packedGroup 6 0x4243d480d104be09744a741098f6e36ea049c00f00f64a4c055804b068205e40498109142e37449f98a4915ae29845578a7715d20b0c35385c10ace1784138410d967248e401c41098aa61c0c1a0861f03e21edc1228663029a01240ea8b3903260ad412d868c8127154c3818ceb0f4a3494122938d23964cdc8f887a8809702ac03d8553001e1c0c38f81350096024c4b1801b1006276c5c38ba50212084ca1a92350566121c4bc802d099e038c143936110521d04687840d0275038e521866301c50426055800f00f6012c04989631006276c5d28201009604d42a987030f4a398c084922926c220a43a087a902a60afa049c00f015601ec2a987030646121c4e3803302d22cbc0498d6b018e1a6ca1485fb08c225f47318dd119e9012e09a804b021a006c254832d0aa61c0c30f81f1048a198ca3d413583b60c844e4410d8aa61c0c6758f71090e0784122938d281a472c6dd93370f51012e949870300960432055c00f00f602ac000908d10a203ac4b185531006276c5c38ba5026a0f5c00d82b3036a1d0441485fb26c21c0ca1a9235005a05c4428819d14122ce401c82b10f9d06d63819435246a00b45a594e902e2214407588791a1e39a420681ab05a6037c08f85fb14860a1c09dc57b153d04d6007807b0156000442880eb12c6200c4ed8ba5026a374408e8dc50bf60d7c09d801b036a4d840ce41b58e062ce443c8d8d058e0ac415b802d007213e4a86419d90a20d1209dd1ab147a4c3209ac85101d61e9491481350e82045e9b0882881d704ec8439558815701ec00780ab10a20c7c38f8117246a214a055c851128604ec246871f12a206d46e88dc506be1c0c18f89c7091a292c16b898b04ca262203dc00f015606740f180eb0b72200c4ed8b87174a31343a0822700f503ae0f180ab033a003c38184670dea06dc6eb89631492200c4ec8b1501d629820f1c0ab033a0854007929300f716e44018a6113b62e949f98acb15ae29dc14990eb06ca01ec0f1419d81560abc007819d042a16e440189db170e2e946268741042e1d2c113d3eb1a1d085e38187a5263e398c08487eb0fd20aec2a782551afd08562db800e833b02ac157800f252616dc2dc880313b62e940ce82019ba207be99c8a60833b1c0c3d2931f1ee2398c08481e108c249b49c6848f0b1104360388323138e25ea055c00f0e0606740f780fd1006276c0558a61021a2abc5659205153d043640189db15962b5c5248a9f021a3a34a5f40ab833a003c0f780fd0e06119c7e281f91d7e0f5c61192350dea51946fb8b4b20761f343e880aa83f3200c0fac9db174a0c2408e41ef83de0f4c02c41ef891a1c0c18f89c727b6006c2548712836b1c0c18f89c71cc625e42438461013302644c541ad984614c20cec00f0e064a4c0ce80010b6e16e440189db13b22e944d68b1514c2285c55781ad01020b0c5948f7915962b5c1ce8f25036a04746e88ae90c2a20ac35388a30696220439c873b0a162c3a0dac80313b62e9479289d9162a45940db89970f4a08843798a31052611140dd8ff1192e1fd413f887e835b003c524819da5261c0c2db85b9033a0d7c5a58dc50a9e1d046e887a507b506762468703063e271c94993db263625e40da825d0271062e59a87290bdd0616148813e82f72a64076956282bf0c84077415590022e9c9b4413f816e2a62098cdb7078a18045628a6b2ade2afa06cc44f16c20362085c18b000104165d28b870c0e15844098d9d0ea6057a06cd565071d021e38d92c106c101f687582fe80f30cd40bd406994ae00f613f8914801f016c01e800f00f201a45308a7701462bbc03e880101f60c3c4ed8a490bf6181c5d28a9f21d61d04043851d0362027447383190da901a603c803d001e2b845308a7706ca036452493f305860f245188c0515d21ab44928a9f0aae285c1858acb035e01a454540d994ee036441d8a9e81b30d943de86b70a3228c4884830f13b627844f286010c1618345d28871134e21d456590eb0a3a06bc50b8a8b00220364082907b11021dec38d8b0e820b0a7c127820080f300f403c80c59002276c5d280a1a4520b4203cc03d001e01e40508ae114c229dc54f80c514924fcc16183c9146230145748105282a333c5458717142d041635682c306ca276c4ec9105174a243c4e68b1521d60d4c2b18e050502061477e40c594ee0d9454f8ae10cee48a457486ad018a3a345578fed0b66276c4f089d91b8a2e944d38c13017a0a044c181eb08a625b47f8813116da196a062cae914ee0d940b28a170b9a333c6e289db13c227943a08ba5134e21d405e88dd0502031454580d90e3607e206cc39521b503162fd81650cbe1c3c2a985a50d36118c08582270d9d028603c803d260901e63de803d001e01e433b8a5f0c3e42e40f782ad100627844ec8871129a269c58a8ae11516285c5578089089e146451880110b3e122c1c785050a063caa03cc03d001e2b845308a77159601e452493f3058622c41e48a170aae28c203cca6114ee0d9456585191462442418789e113b217ec30b89a712aa01e4557815524522ba49608357161e1154329879b1e5501e6530830f0bf6255488489e510ea278c45789e1134e2b2c17083650b1e14749148123142e02845748a8b072a1c6c18a403d80b6003c5708a6100f200f40518aef1002276c12b8b87174a) (ReplayFast.packedGroup 6 0x295c7f5841d0d5500ee19a817326ca032a019c03b0066200403d800f00964a4c019922901060a1c40089db174a4d8454f88290e821f7420681f1124e55a40a94083801e012c01d8083014501ee4ed8ba505a1019e6db93612451012e019804b007623c440089db174a2bbc3aa882b05fa298407d8a768097012c033809280eb276c5d281ee80cf00ec019880113b62e94168800f007600cc40089db174a36dc2fd804b026209140f089e113860b14044806710560d7ca588aef00ea1bc437b846527161254973858c80eb1e3c93887c526fa3cba033c03b28b5012e01d80c50067003c019874100ce012c9498075000201ea03ac00f00964a4c03380330e820d6c03a807b80d6035a03ad4af063e1bf404d898508ca3154250404b80ce00cc3a0804b000201d44b180d680eb012c000806700661d0401d800f017633d42fd884b01bd012e007803b00660a9c033874119ea181c54f804b00e9019e0198741007611dc007806724520a9c17583d700f600044b188031b8a276c4f089d906be2e944e18b15182620a408389df14e6028c33b8a61155e28c45748aef1d1a2a7c524836704ea186416188810fca1e44057407b854e0f5c37e82eb0e820c7c1ad89c709b60bcca84880113b62e94415835f216e077c9cd801b2a1a262a033c0330076003c9499229054d00ce007807b0156033c4b1880313b62e1c5d28033153e1584303811d0af610343ee4033819e02ac03d803b001e027c06a86fd07ae1f743688435085606cc0d5802d00ce26d49ba8a73014a00cc0f2909881ab2b5c06a8aaf15d22a7c52486a7025d03560078963004207e204fc00f063e027c007803b0156033c03d89631006276c5d289d901aa265c6e8811d26d2041c07a8a6106ce042456b8a3115d23a3454f94b90596469a084cad115324c445718273234e07f41658fac81eb1c2c9ed40d58042028a067c0ab065a02ac00792930076028c30f866c815701ec00780ab2452033c4b180d501ea0a1c08487dd081a40f454f41098076037a07ac03b001e0c0c37e86d1035629ca06ac03b1006276c5d2800f07ae2bbca2c8116819f48a4055807b0076003c94980cf003602ec06a80df900227646098b1513b62e945308aaf15ae2bbc50b8a490ace33fc12b85c101020b0c682859d0c1a3de41768f1f1ef503562338b1316e655748c68f450cce1edc024918b099a1ec411740cf801e02ec38583331e4e37f431884330a9a21040a684fd03aa1cf469240bb8076028a055c00f00f60c7c03a92290126027e37e83750fb9024e01d830280eb003c4a1801b063e00ec94992290112028c0498a7d048a4e548e58631271a160c1bf931d08c2128c349869500e9024e949831f138e09149ca938d0b061184253408996e6071404f927101a901ee01d800f00020cd46b0809b009601ec0498dd103520222049c6fd0fba52ac36840898002003c19a809b0076374467a85fb07ea028a03ec6691cb101ee01b800f015200ec7449271100248244ed922902f651640d4404b866a026c2328d61011a4a4c983928106be0dfc88581a702a900ee055807b0aa6003c0258093021200ec3a080bb12c6006c1a388031b8a276c1af8089019e01f40a140cf8e061e1c15994e8811302ac00780930176258c40189d9162a012c7e28088817700ec3a0800f012602ac6eb80bb019e035e40189db174a045a067c92702a62f2487540bb80f6154c055804b01260424007803b1bae033c3a080bb0f0e25f40b7806d0c4a035c6e2835f023e43b44da40d793522aba05dc0bb01ad033e3a081a91b7601b40b787410c4a02ec6e2835f05fa047c06784f48177249c0a9817921d500ee0078109015601ec086832d007501f65d28dd114c201f49f1403b8156003c049813b001e01ec0558109021a024c02585530e06375c01d94351ba206a46e880d7124e02ec0a985fb061d035e6e88168807701ec0078dd7015202ac084810d0126012c9f985530cee1c0c0c992351a1e39a44be802d081a06ac07a803b036a0a1c06f85fb03e2249c21294d902a6078c1b282c311f6433c8c480d70d661ad40cd41f19006276c5c38ba50af64a0a0f1c927084a53640a98365058623744f889eb11d6243439a835281bf05bca14869b03c60aec3f68b392332037c06382cf023d078e01b80330bad06d64df86630cc22ce4a858038832737440c981a9a6c233d20c9cdd1148602ec0b4cb0b1b8902ee0078927084a02ec34d816916721fb414b8eb702a7546c52740bb8c96198c3308b3900721fb414182970de63adc22280ba821b154c38187a50f52398c0a99477057d042604980ab00f6003c381810d0e8204240d489631006276c5d28193105106a62a980a706720064a5184ab09f20aa2086c093015601ec00794e10212374408689631006276c5d293e30327050c17f86071ad1050e055800f012604ee4b1880313b22c54025807b00420222086c5530e060ce400c91b3096e12a4230810d285217c2084c221001d03468e5821b0059024e007807b0156012c04980d1065a0422037c5530e0604ec3f68b3900de050c2fd8cf4828709140d48193227101be0b491cb04361a6c016814300de064e1af882b02f327c45e38990827701c499b92448213154c381861f0f6e091485c8585009206a41a381f10866253c851866304be552a068c5530e06)))) (q (q (ReplayFast.packedGroup 6 0x10344f08871019202645a68aef032a28c45458a17075a1f0c6f9409988722d2c2188073271a00b40d5925105ae0f841ef8f468107455c8e5858480f7002c0198043001e16c403d874119ea20044ed8ba5105600c430f90b90cee15c4041407b8062187c85c8043001e00cc00585b11002276c5d282a30cee15c42c3809901fe52b467a882b087200b4120807a81ff002c91492ea8133187c750938c8063028c005c00f008601a4196880113b2304c4ed8ba5008600cc00786f902863b040a2801f00d2002c67a882b0bf60d7c1848851022e00c421080c3033a282c3c381710d3a192c5578e8d283900c60a286f90cbe240407f81530bf226d43c3400b9002276c5c38143001e00cc02180690df21d04367840d2756054c97b800b0df21b3c9d58ec1028a308c29889010062392c14580e90cd617e2005c6f9286a0c7c00586f90d9e4eac760802302b6026485b804f0bf251e43398147828e262a04cc6f90d9e2d2c62a842f07b61eac04c8b3882b70c7c61182fb0a49008e0a2801f0df2008a0a9c6f90d9e50d44288a0b0cc605ac07191330059051637c94ee8287003c021813b00d20cb209dcf6b0df250d401680731f2e161a034c6f9286a17b4749815a808f161c2c28055081a279c5408a2910e62832021c043008e20044ed8ba505a2011c0218069006605f2098c31f01363584a3186610bf24ca416c40b9863e0c045ce85ad07565042034c0b90ae2011c02181551002276c4cb8ba5077201a41b38dd119ea04c433b82bd09c61922098c0470145044e6e88997174a20ac6ae811306ca298c5368a650d4e31ba089ca570d4e044a097c5b9055a187c85c407580ea2002023ca61008e010c6e8880113b62e9499c4047808e010c019880113b6265c08440c390a20cd408c817305620adc50483eb0072051433180c324e601b48f74117863e1c6493986630cc23dd2084d2c513f103fe428890107ca1544277869f02d621e205cc04306590246382908706660e7c0388091017251e433840fba962022206fc5b910420ab203cc1150b15011e5e483b900863744019811d105617ec1af8107217201e440089db132e01a40448ad7151628c45748a17149227e486b86a70586103427184111256162c82d8055008e493a044c31f263642dc0ca80550112435c5408a290c7a2832044ca83141e18f451540699ba20474415810714b2295c3538f8500d101e6019801d0086003c19987050572421c10f8799032a21444a3880313b6265c56b90d715d1010e03c880113b62e94021808914c1033685c85870632161203cc079008648a439680331002276c4f089d9174a243c6098a6114ee2b5c5458aaf061e0d9487585670b7a1d840fe80cd0d5210442238f030bb6100a066c60d0c1621fc0c8827680f3010c9148387001e010c914872d006601e49f980cd1002276c4ec89e5174a243c58a887514ee298456b8a31149243ac1b2876101a60b0c70288e906a640840dd822a819b1e9438281bf18463dc46928d43055e356c9c6820904060b6a03cc043245200cc007880113b62e9403c8a6114ee457c56540798f4a19d43db8e951b76294c236891d242203fc3d0404380f200cc02184211002276c5c380a581ae48a2021c079008620044ed8ba524520294577945910560d7c98380de814b010c01980cd0e56003c40089db174a0c7c4e3939500aa01c4577945910560d7c05282d6819b01e40198801245203344ed8b870842035a066c00f00f2024c021922915de2b5c06f823d19fd024e84392b1125a3c9c3d7802b09821cfc83582392502057a03cc043019a003c049804300661cac40089e1129a01e45778701088a2b5c5458a31142e33fc2ea92a31d9d024e0218093019b0c0c91440938066010c00780a315de024c2fd945919e9024e3db814d0cea0ccc85c8585003a0834653803903b24a2a021d2290066024c07d80430ed22d2c6dd8073216e0332021c093245200cc02180fb884220144ed8b8701af2a7c96283cd155d03563d28705057246c427487ed1c56398a021c043019b00cc00780c501260ee4914880113b2278c58a8c13115e033433b8821055a29845458a31155e292450b85670586375404095650022195c9278f790b7d033640089e3131e27646098b1513b62e945e392290b722b2c56b8da70c0204cc6be829314c22abc52487611a0a1a0c161823f1c1d010e00780c50126033c04985b9006648a440089db13b22f1c5d2891318262b2c6d3860102662b5c5458aaf0ec2382472680cd17fe010c7dc40cf863e37f43d2885110421c6453e93f71ec64e5411c802d271a131439f40c58e0a1e8a049d229012600cc05dca9f0ac2181c56b8905151502be3038328812748a404987411b761dac03992450157100467a4093979248a40078033012602ac05780790f7a0ee4400882d1052276c4f0825110e22b5c5308a8b1462292450b875f05860da40088883110e23e479a86bb0332396c49540af8066003c91485fb0c022b2c04987a50cea161c2c28d850e7e079c7b886f724fe3d349c684f1194e4842055c07900660c7c0788401105a0d7c16c82d700aa02960ca809f951628c431e8a1681271c1415c81bf18461ea42748554811329dc577956f15ad012e8c3804a810729841b3807b857a2bbc5458a3107da285a025c8291056041c52d8a4d149e) (q (ReplayFast.packedGroup 6 0x2a2c16182e480d301340058313009a013c01d885100160c1c0008821067e20442108381169618842a892730c96198c1db849d1b762b845308a49155e2a2c746893b15d1013622c82b9009e00ec107804d155e20c44e58a9e809b116401d82b9041e013c005830700d22abc50b85c1106201349628596809b002c183803b2ab201344cf8a42809b00ec02782b900160c1c22c820f155e01a450b85c105de1c6403e800b060e2b5c2cb87ff081a276c026841480fb0bbc9a64069857205cc408836f0c422d2a027c00b009e04ac027803b00160a2403d404f8076002c183804f0626017e0b9833f1022017c0a483b7169615441a18f6880bf27dc408404f88b20ae401d885100160c1c0788289041e02b449689c108822b8456b8a9f258a285c54586a50d7e26745c7804f0ac2181c631404f925a027c7a2828901e20bbc02785fb0c4209b4698404f85de0ae41b7934d097e17e40279185216e0f2c5ce403b8016017c095805f007616e422c806900021ffc4ed89e1132e2e944d38a8b15c229845658a49155e2b5c2278f2505861a94371907304fe32640e3862a80d30c4c005405f807616e402f807d00d201643ff89d918262a2c5708175159501a62dc806880fb017c01d85b908b201a65708acb155e2b5c35281330ace1ffc24080da80bf00ec2dc800b060e2b843ff89db00be0b247468309153e48a49e68cc480bf16e4034404d9b76067a01dc00b009a04ac026803b14c2002c22c83130152000402f87ff13b62e941df8adf00f9017e565803b08b2013400087ff13b62e94054805f14c23c9403ec997174a2e1c5708ad7061229249628a9f0d4a09fc80f858118e222f202fc04d0016065c189404d80761ef4005804d00be1ffc4ed807b01521124ab18a9e80f7285c18d8a3080bf013401d800b060e017c03482c922c216643ff89db174a01ec04f82b102720d7c184882c80f719a46ca40698ffe10fc4ed405f80fa551a026c03b08b201343ff89db170e2e9402f8ad7159601a45458973153d01a6496809f08b218045bd811d06be1e9c14290b680bf00ec22c87ff0852276a026c92d013e116415c871d076a09e41fc805f015e285c5658069009a0472034c06900f5027e624898a80f715243d387ec80d31d040268da680bf3c9c2a78433017d01364f88bc7203500ee005803b009a37e40008406809b03f4005804315be251a021c001062500ee021803b0016017c0268a1680bf0c6c2e98a26809b112407c40438532251a01dc71d076a03cc793854f08661282019d4e1210e017a005c00b00b5003e42880ea8017002c01d880113b62e940078a9f1616404a007c00f1002276c5d2800b0141003e021800f00d20cb402180330076003c37c800b00f6027c0268168813f002c0198c4d088631a203dc043006600ec00786f91d8201a4a1a800b0e82538468793ab00ea013440189db13b2243c58a807b27e629845748a9f14ee292445183650ea20b0c6528355013e2e9405e409f90d2037203dc6f9286a290c7348d0f14ba198c07185f9005a10bc074404d809a108203ac2af287614ca02fc24329c2345c2ab82eb09f20074016823104ce27ca01dc00b00ea050c005940700162c2c01981430086003c3a094e11002147417089e510ea278443889db174a00ec00586d9105a139c3068aef14c2285c3ae888314622a2c53b88d500220a9409481ce80772f24914803b00160b4201dc00f0276010a005c05f1002276c5d2807b0e8220a49b0800a80631e240d88404801720044f188af13b2304c58a89e110e2270c4ed80330016017c018807b013e1d0441485fb008648a4415835f2292007c08b810514c20d9c083867707722ba45188a8b153e29248478feb058621a444088c302c602cc50b803b02a5045e2208421007705cc32f803b0d364dac2fc410580162bba07fc6ff29dd027e3a0803100be002c0078043063e0d6c90688011486276c5d2882b06be42dc08b82d7009e4584364922905d60bcc85585f927360e345ce407b80be002c019880113b6027c07f8a9f0c0e33d453081050e5a1d149e980c900f604fa082c0330086003ca70880113b62e9405e860719ea404c1288b870ac227644898aef0eb642744a9888314622a2c44d85c91a36403c73d840f04160e440ca810510c903fe005805f0066010c00794e11002276458a809f13b62e9407f88291056041c91483b913c2270c530836715de0d7c4f188af182621c4018867714622a2c5748a9f149218642e4908f058621a444088c302c602cc50b813102a73a3410e8aae816700446d580b31e361e4c40741318cbe0cd416b82d9282e0bd2082c18904b1027e0198043001e538440089db174a00c402f831f013248a4082882b10520d7c2fd90b705ae01540ca809f022f0c7c16b81ab0366026c098898503be1b2c25f9470820b002c97540c985221d1437d409993b62e945c38a9f0107404c1af811080f72a1457181051531017e02f807b065a010c3a08cf50bf611c43b8405f80f60cb408b804300620324007806b0066002c2d8880513c622bc4ec8b1513b62e9403d86770ae20ee40418cf5105617ec306860b06be026485b8a6106ce220c4348a311516285c524889b11860044161816300bd045e02180310192003c0358033001616c440292eb0192020c21c8117239642b4a4f41178872) (ReplayFast.packedGroup 6 0x3a3454f8a8b258a2bbc688875521fa01f2018c08d009600d402986ff0061014e046804b03da004c5308ad7153e2a2c9628aef0eaa17248f4804f18ce276c1b48619132e1aaa025c0530087016c02180350486012c4b180f50ffe276c5c3899700ca02940844065848622a4084404b808600d412182e1007607b41dc800b01520234144831d1216016c00984210ffe276c5c38ba5132e012c5578ad7153e2a2c5778d1126e63c7c4404043806a499c1d592b124f6090c01d801300160c1c33a83411bfa3c9c04980ef238200ac31894672736012403282d927760d7c0ca804f05ed00d6005803500b60c4c009800b006a01dc021807f08421ffc4ed89e113b22e1c5d289a7162a304c5708a6114922abc7468a9f15162bbc688887721fa423c78f8881010a0dc203fc013001600ec01a807700fe010c183808914c2292454f8a8b15de4bac57485c923d2013c43689e106d20d9c30386191386269c1234089836205cc102876f0daa13c427b842f0d3607447a282370bd101fe03b803503da004c0058a6106262a7c0468a8b00b647a44ed8997174a02f469991e913b62e944cb85c915b62b347f5841d0eaa01f6355804e80ef00d4029c03b00160d04189403580b601dc02980350076027400984210ffe02640e6407780a600d40d8803b00160c1c59a892d21c23d142d34053806a4ff45a5838100261ff4011404f93da1ffa01ac03b03da004c530804f142e014c54f85cd006a2abc031c05b0abe1ffc4ed8ba5170e265c4ec8d1115c22b5c5778bc10d4a106c13f81fd24d500d6496809f006a270402d8a17153e17343ff89db132e517a029c0131e4e00ec318800b060e37f401580490e42013c00e89871081013e046828906822abc2108a9f0ffe276c4f08997129a269c5708ad71516055c577403b8026028a011c4391fc60d62009c00b004624cc00980230256002a009c0230026002c183803b0626214415c8705067e20445a585511b5a496459c814924e500ee00580230626008c009814500c6016c00583070076014c6e88acb009e2b5a029c2b90e0a03546dd806d02da52f406390851df500ee011803b00260514031805b05721c1484380c500ee1fb459c85b91ba201f45658ad715d22a2c0298b330c4e394203ec16700e22d2c4bb8d2f0282047c0298f9680ef01c403b89770aaa05b49ac94bc80ef13ccab840638046010c005403b8046002c01d812a80bf1eac2a287ec8077002c011831300260514011800b060e023402f803b1596088456b82f9009f2ba454592c5166500ee04881968047004c0058023060e4f9c0eb40238026002c183802310a21c6401d86f9286a0d4401687870da61fa493987ab028e2ce201dc03b0026002c1838023009e49e402d8aaf00f63a3454f848d013601f412587ab01ae25844b38c131656042403181e11952352c180406380160c1c04d87ab0e32018c03b90831ec211ac264864b0a4d018e04d87ab02e649e438c88510602031c036942908d61bbc6dd84c91ec6170a01dc01300160c1c011804f24f2003c13488211bfa037c3ff89db132e2e9401d8dbb019d00ee01d82f901120d7c415404f81ce03c4031828f006a1eac237866507ba32a452580b88047004c005804f24f2016c5658aaf00f612345458f5f13b62e1c5d2807f00464a1a03fd4b106be2d2c4158b7b1ed648a417c404f8026013c00540638e0a2bec15c807e809f49e414c807a80770a7418d82aa8027002c01d8013126501368d9871d0fbd004e01d800b03ae00ec00581d300c6013c0f6804d0f7a002c18380a90c5a4aa457084210ffe276460989e1134e253433b8aaf15ae2a2c7468a9f089e21dc3528c6d16da556c0094063801600ec0268b3503a5013e005803b009a0d040e9404d801600ec0eb805b0076013448b803b0ffe276c5d28a6114ee0c2446e404d8076002c46c81d28077016c005804d02560134005807b00761c64050804d009e21440058307015220840b98287256e018c21080b306a21e1c26d802b09aa2b845308a31155e2a2c54f8607017e13dc36994ad0daa08e40ca80ad052e1f542578ae90d5a036c088835f05aa031c03b80c310ee1d4c11188ef112d036e4b08b8705ce231a061c6ad089e01dc84188771f3a50041f9896f038206f4165845b13a902b64108a9f02e61c6442880ad28724d1c16a878f2406031c5748077181234a443b40bf889e1a7c325935d03d225bc2068913072613f2059c4210e4e2b845578ad715162a7c06b95491d3d018e050804f007620841438173009a214400583072556042c26c864b0bf62b845308a31155e2b5c54f86a50b66274c05980bf09aa018c1b48367064a21fc4b781eb11da265482c40638b661a94417806313e227ac4cc897111fa07f475c8daf11da03da05fc17316960c9c03680c705be01dc0ca8e09217e1b02059c00b060e02fc2d9882109b20cf42fd817310a24aac325810b0e321d0417c87610ebe02cc19292bb09da25bc7b08eeb00ee111425087d50e7e3a4c18040bf89b205cc42892ab256e02b4a1c8039212a4d6a059c821067a1b32050c04d0016028409540af85620adc0348a4326a2030a050c04d0076002c183807b00fb1c644288173256e01a434f862114862d2c15b811880d31984080404d801601341898069009a1164027800115c229845248aaf15ae))) (q (ReplayFast.packedGroup 6 0x279443488751186049a009c0050032007c0178a3f006a02a449780a706be06143a2881f0192004c54b40378082062a017c031005e08940218001153e181c01b40438032516a01bc93319e900be00f8019000a01c41a08587248a17ec1bc94b1005e207ca33402f80022bfc67a40258152334c08180251106255c44d839100b9007e051801980b6001400c87bd0152007c545802f006207ec01a8a9e805f00040028019005e007c0eb880113b62e9456580370df250d403a87411b4e28fa01bc01f15162b2c2e78001003200bc0eb880113b628c43de80a915c200dc52489af155e00c4ab18061153d00de00f8a8b1596173c00c802f0a3a0c8c00081d7153e0c241e3835f05b20b5c02a818d04f500d60388b010a2e10e42f9402f86724aa200fc019000200141a480a704a6007c57f802f0aa600c401a8a3114ee2a7c5248ae10386158430391090ec633d44ed89e106da244c4d3881f15d2273499082810e621d2201ac01f0e1e029ca1a897d246a429c016806d21da003427d91fb006a46e49ea9374806b429c6ba91b8805f00640538001000a007c57f82530f7a02a451f8acb153e03e40588e76803f48d4528401980b61ef40548005006e00645458a9f0b9202dc51f4019800200640178aff1002276c5d2801f000900be01b802f006a02ec01ec071250252c41319244806b00dc017800502ca00d421087ff13b6265c40f8108806b04bc01a4037805e006400087bd015200141a48477006200f457f804315ae264453b8a9f016e276c4f085610c0e16cc5d28913134e3e9c67a90ff006e1d7c13e8ae10cde21a449f86a5116a081c49583fd0259010e00c8001007a2bfc018802f0f7a001403880431002276c4f08ad7146229dc5248ae1132e2e9443889a70d4a3ae466e866f01a6143c4dc804d0bf618c46a393430f3e065473f404d80e2086c2c69343081a1ee2021c0710032000401e8aff005e42e48e591f1021a3744037403d806200bc3de80a9000a00f40208aaf153e16cc05b4041864645647238097074a48b201ed2812962098c1bd80d080772b5c5d289971ba22ba44fc85750d4e072c409901f1f5900de3a0810d1ba100d600294b106be207c6e8804e805f006400087bd0152001456b8a31132229dc0eb89db13c2278c4cb8b87174a21c44c7801f15960a4c1848a9f01f20c147d3876321fe09f443f887b12b60ef435e81991cbe346200fc0710b0e17ec40f811c8033016c01887bd0152007c1a08019151607ec54f4019803e0d0401880190e3a154c255840d153e181c9d1804d155d007e01883390f7a02a400f8acb151618042e783c7016e0d7c7d08a9e803f00c400087bd015218fc00f8a9f01f224cc05888a080532a4c017814e803f000431f813d122e2a7c05487ff13b62e1c5d28aaf15ae0c2474683051a221d847e38cb10836220c02090d48003016c19a800506e60b6402a9103006200043ff89db170e4e0a000c00506e600a4497801f006e023c00080312206207c0648a9f0c0e172401a8cf4806f028c00fc029000a0dcc497910301521ef4085801f0086014a014c05b005200f40029103015200dc04780010062061454f86070076172401a8cff150100f601e805a80972e1c5d28232807b00a4046800522062a7c0548031030a0cac01dc60718ce2b5a01bc0a30053016c002803b007a1ef488183730152012c00f8043006e023c08c8029016e02ba025c00500761ef488180a9000240b404785b9009628fa01ec05b000a00ec88180a9007a007c02187bd00a700c4025c0b7153d010e002910306e6110c210817310a2032c3e980950dd900f6002803b22060ee4000902d091a023c2dc881f1002276c4cb8ba5000a0d246e8811d15b237149768f85020e00f201dc00522060cd41b980a9011a204402d8037953e110c3de80b7006328fc0024027947247a451b40138c0e0f1a005c04f222232b2002c00b004e075c013800b03a6009c0058933004e004c0029231016a076c933926118b64f5437b937f0062016c009800b060e1dcc21087ff13b62e940138067022500c694094b1062e1612002c027000a00c40d888e7014e0b8c02a86d5081a00ec59a84210ffe276c5c383d8806300140f6801314c22a7c01d8b35155e16cc0314005804e004c1a08004804f002c018807b0062002c013812a806b287c1888a3680534f5c510402780b600dc0138029006a002c18380430136358401d8173079e012c029806501324efa032c5430dfa119421a84a080a7188433084bf0bf1012e9949185018d010e01a8031002600ec1448a6114622abc54f8aef23e6276c4f089d9170e2e944d3908f0086020c914404395c233545748f151f4a1ab477e402789b6009c4c240378062002c03d8031001604ac0058307008600ec00980350512026c01b805b155e2b5c54f8aef0eaa16cc8f989cb18ce276c03492290bf6265c1f78108808700ec33b80350062004c0058a6100862abc144812a80872a7c8f9855f0b66276c4f089d9132e2e1c5d2894d134e304c02d8ae114622b5c57780bd02ae2f043528eb90eaa07dc5b681b9065d00d6018800b00f6002c1838031002600d400f803b02e633da01ad30723ba0dfc06880a28063002c0218313009600d40f6808d01fe00c4029805a806300c402d40538842004c3ff89db132e2e1c5d28aaf15ae) (q (ReplayFast.packedGroup 6 0x3e2424c90b4803b0dcc5d5831f26360e8c5f283a5203a0d744de8050802b00c40098dd1001600040f6801f0042007447f935519ea276c4ec8997174a26b456b8ae90d4e005200ec013003e00040028333007e37f400e80491dee10644ed402180020014190926124ce057c1d791c1271a4eec16c835f06f6013c0a685b8803f07b401880131ba2003c0058001000a007c01088ff26aa33d40aa89db0bf618343058997006a2b5a010c37306660cec79382d9271a10b4236840b09da210200fc00b001e0014190917b074a00e433a80a2803b028c007c001002600744b187ff13b62e9408e93610026000400e89630ffe276c4cb81090042004c6e88001001600744b187ff13b6265c5d2811d009e007c33b80290c32041c0028349001e009401e836b10fe1de400d8a3115ae2abc57489f91d1a00ec8d390d7081a060c1669061008a0cda010c0130002002c00e89630ffe276c4cb801f0042042200fc0010026007400f40258026000400e89630ffe276c4cb810900260004005801d12c61ffc4ed8ba5023a3744027899703da0c2433b80290c32041c010802506d62b5c57486a7004d00f650e8a6d007a29ba00ec0131ba2003c000801d0ef233d440089db132e17ec08a8584803b004c6e8800f001600040f687050062011c025801d009a3bdc15689db13b2013c4cb8ba5135a2c54609811d27b6183430588ff14ee0dac56b8a1714922abc00a956509ad01363828a870f6e24740a681d51a4a314c0d182191e8a472c3eb87d90d31012e0008005026a23fc9aa8cf513b617ec5d28245105606940ea835f05ba273c0398048808f00c40098dd1001e002c0008047128e1ffc4ed8ba51b4e2b2a023c001026a23fc0554025801e29da00cc60d06da1d8a007c00f0031007e4b181f50ffd00660008963000a0ee454f801f147d003e00283730772002c00080130032009400780471dee276c4cb8ba501f604742fd80310096015403c404b9ba20004156804f000a0d2477b89db132e2e9408e81070c162454126804b21ae2b5a023c00b001e214400c8dd1000a0dcc00080f1071619d46fc8039100233d43e989db13c617ec0a58997115e161c0238055141e28ac4398a82809700045078aa71482020410840258016004c00c8dd1077200141a480250ffe013c4ed8997174a04740838a3f1b4e182c5188ad7158600f60e58914803300141b980010e0a0cec793803f0572421c02f87990bea214400c87be804b00042dc85b7128d002e0098dd100160004018803d004a44ac0d4402580960094018404b807a00da012c01315b2374400283490ffe013c4ed8997174a0474305860d004900f60098ad91ba2002c0008ad700f600f2021c107122901060008a31142e2abc06c8a8a804f00044a88e8d15ae32b40139072806f2a7c0008330803f1ffc4ed8ba50c0e007c414400b802637440058a9f000200c4303882913e22f1c19887fe804b245413f8ad6803f1584303800506921ffc1e38d1913b60944272804a802b183430586c104fe49ac0c18181118e159c2ee873b154d002e01b801f002a00040098ad9004a0c8450b8aaf15ae17040054025800223fc56c8024806f004c0028333067603940ca8dfd007e3c9c00f80150086010402483d5003e0ccc0028373007e37f400a80e5032a0cec793801300860104024863115b24c340b58235006d010e3138840808316e43ff89db132e2e946d381c9169e2b0200fc0150002004c56c801f03a6009601e8ad6803f0054000800506763c9c00f83130049007e07283a3003e080c90e403d99ea20042fd89db11e6161201bc00b15ad00d672886aa804b33d42fd8840803f0dcc1d181dd113100666cd8894802b3744009c81f0009000602d80310026007c33b80010152009400a8037050e006401a89cb14ca28e41868f7f19ea095c4ed89e113b227943068ba51386304c43a882b06be0dac4348881118600f4549892f144232e41528d450a0a01047c5403d806200040128037006a272c532801514720c3467a860d0032095c7bf89db174a20ac1b588691186220c46a88cd110221fc4f2887513b2304c4f089c3132e004c143801f0cee02a401e8cb9054a3514282893500830e5c2de83c302c2049432c859a807b3dfc4ed8ba510560dac4ec8b1513c2270c4cb830d1ba63f7c7e68fb9264644ea01bc015004a007c000834115fe08f467a4035802a009401880130002299c51d8a8d061a00d200ac0250062004c00a8a9f13962aba01ac60719e900be882888c804f060c93540198026006405480ed027d009600280190775005601e801e8027001400f802f044a004c01a8001002a2bfc67a9361147d00560098005003e00bc01a8001125e029c1af804f10564c5c4f88bc71efe009a009c013003e00bc3a08295000a00d400c800129c2089457f880113b6244c0548a3f030a1d743ad874526c21d8c54f8561004a207c0644013815200140008019003e00bc01b8a3f006a010c0c2875b0e8a004c57f880113b6244c020876304a2005454f85610b920092021c477002b00140008019003e00bc01b8a3f015200d40098aff00821d8c40089e110e20944021875b149201341b6888310fa00545708cc3146101360008a7680870064577404180022bfc00f8677003202a4303860b0c1a0bfc4138a99147228847bf875d054a) (ReplayFast.packedGroup 6 0x242016c005800100060c1c00380050ee637e400b8778800b001c001800b0002074c183800122c200141b98da105b237e45d590ab27362312003c003060e002c0008005000e00c400687731bf21de40098008801b001c001830700160004002800d0ef223fc0d8809d11ce42a40398022801b000c0058001000a368403d40078006002c0008005003e01ea001c80113b62e940098031000e000c5748a9f21a62bba001c00700620004400800b000601ac4ed8b87153e181c67a8f090e820f42003c0070062004c00088010016000c03589e110e21adc949800d0066003c00c8a1714622bbc54582a5181e095c878801103fe05fc44188cd0341003e40089e110e2276c5d28001000a0d245378a01143a298c00a8a70801b4a4c00080050df2007c7b5800f286a429c016807321da0b740ca8a1714622a2c92681b7237a1bd459c8d7701c235d2003c031002620044ed8ba50772003400d800715d2434c54f4007800e2a6200bc00506e6000418f8bab216e458400b8be480370034001800b077200c4000806b0f7a007454f400d8006001400580ff077200c400980011002278443889db174a0d249498a1715d228c4545800d15de005612b8db11a160a84021400d95d20014006801505822aba004c0ff06e60c7c1d18bab216e4c6c0128be5218a06ac924939b04760f9c1ae81370011005600280ff06e61be47b59435005a01cc16e800d031e54b4565400d86e61be4a1a8f6b005a01cc8768bab01fe06b448087b5021e00348b5400f8002001437c801f1ed650d41a390a7005a01cc16c40078002248c00e40038026000c40089e1134e270c4ed89ad174a00141a48ae125d62ba457791df19ea4d0451f8b1f04ae09243068228800720044f2887513c622bc0058001001e001c2b880032782008400d8ae1142e2ba45578e8d14ee292400a817680370084003800100064f0440089db001e279443a89d9182627844d38ba500162b8450b8ae9155e29dc87f8b57004e006c8218030804f4b043bd8159146100860058c050e5a001c0008003278220044ed8b870ae2003c3de89d9182627844d3894d10e22e940028ae114ee43fc0108677147e0104303870f08ae3c22010c001142e20044f2887513b62e1c00586b715960c2497b815d19ea139431a907a8007001c2b8800f1002279443a89e3115e27844d389db135a2e94005800100262b8450b803715d229dc35690ff000629243ce901f002a006c3cd8b831b4a141c228919d0e6d006e4458b0f050233d46e2861913a100560008151073210ec00a83c08007001c40089db174a003c0098a770002285c87f8ae915c21ab42b880370b1e27844d38913170e00141a482e1147e181c2b0900f19ea33144e680570502537419088b7127a28c4001818320da061c9268206802b0d7c02a89f2800f2a7c0038013100227646098b1513c2269c0058001000a007c00a8aaf15c2285c5188ae91492170496081c313d237d41788260802b0b84002800b003e001c009800f0f7a20044f089a7129a21c40008ae1142e28c45748aaf14ee17045ab8015159606bc545844f0b3e0e3a00ac80113c2269c5ab85c12582279443a8005069205744528635002a0044227808b0b3e223200ac0150caa0e84017401593c6263c5e38d7d195d001e009800f1002278c4c788af13c2269c4ed8ba5001600040028007153e007c018801b068e0094013811b002a0082013c7b72479009601581b32151007e0d8871118160d343c380732685001e0098a9f001e002c00080050a3228fc00f8007000220044f188af0036003c4c789e1134e276c5d2800b023600865708a1714622ba45658a7715160064043401f8002146400d8005147e0054003c1af1d2a1edc0038787247a18c40d99343215a109a00ac0010236251a007c7bd000a0ee400a800f0b9a28fc00ec80113b62e945c380050692181c2b09013016e33d478489a109ca47fa00ac00b000a36843de880113b2304c4f089a7129a21c400a8a9f001e007451f801f00422b2c0d7804115c100864ec8c1302662abc6828a48803f00140058da100262a7c51f800f002a09a402c80211461007600580051b42004c0078a9f0002005400d87bd03e6007400f8a31023600865458acb002220044f188af131e27844d389db174a022c570808715d1007e00581231596002c0028da110020ee4545800f000227844d3887115c228c45748685149200440e192c1114a229c04588631e3100760f980051b42003c000801b06e60b2498d831f216e28c408d819500aa030200aca9f001e17544b48a8a801f000450b400b80b6000400589630ffe276c5d28013023a4d84018400b801e000400283490026374401880150016007c1dc801d1bf2200467a815515ae2ba44ed860d0c161a9c48a8997174a09fa00fc00b002a00c40098dd1001e000400283490ef2200467a815513b627844ec860d0c16265c4e18c13007a0dac4408a31142e2abc5748aef1972159c2e095650f210076000800506e60c7c98d83a317ca40743b3400b802a00c40098dd1001e002c00080050692007c1dc801d1bf233d40aa85fb0c1a182c48a8241014619d442585850f6e17d4395820d005a3b9c4208039051a26f200fc01500263744007800b00020b143bc8cf50bf6028c06685850f6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h52 h58 h59 h63 h64 h90 h108 h122 h125 h127
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z977 u52 52),Z4019,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1656 1),Z2332⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3574,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2678⟩,⟨⟨(R u1 Z798 1),Z3746,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1519 90),(R Z2143 u58 58),Z2796⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,(R Z1715 u2 2),Z2357⟩,⟨⟨(R Z521 u67 67),Z3424,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1176,Z4123,Z1176,Z1176⟩,(R Z1846 u108 108),(R Z2486 u108 108)⟩,⟨⟨Z686,Z3615,Z686,Z686⟩,(R u90 Z1403 90),(R u71 Z2002 71),Z2694⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3784,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,(R Z1560 u63 63),(R Z2196 u59 59),(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3302,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4072,Z1057,Z1057⟩,(R Z1744 u66 66),Z2377⟩,⟨⟨Z565,Z3471,Z565,Z565⟩,⟨(R Z1215 u72 72),Z4141,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1881,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2038,Z2753⟩,⟨⟨Z905,Z3828,Z905,Z905⟩,(R Z1610 u64 64),Z2233,Z2869⟩⟩,⟨⟨⟨Z448,Z3319,Z448,Z448⟩,⟨(R u70 Z1099 70),(R (R Z4089 u63 63) u127 127),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2410⟩,⟨⟨Z609,Z3515,Z609,Z609⟩,⟨Z1322,(R (R Z4157 u63 63) u127 127),Z1322,Z1322⟩,(R u6 Z1921 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z761 u8 8),Z3707,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1483,(R u57 Z2070 57),Z2771⟩,⟨⟨Z939,Z3862,Z939,Z939⟩,Z1631,Z2289,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4023,Z982,Z982⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨(R Z496 u3 3),Z3380,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u52 52),(R Z2461 u64 64)⟩,⟨⟨Z656,Z3579,Z656,Z656⟩,Z1380,(R u7 Z1973 7),Z2682⟩,⟨⟨(R u1 Z808 1),Z3759,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u90 Z1525 90),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2802⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1721,Z2361⟩,⟨⟨Z527,Z3433,Z527,Z527⟩,⟨(R Z1186 u8 8),Z4128,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1850 u108 108),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3619,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,Z2011,Z2698⟩,⟨⟨(R u90 Z876 90),Z3792,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1565,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2836⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3306,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),(R (R Z4076 u63 63) u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2381⟩,⟨⟨(R Z577 u108 108),Z3488,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2580⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2043,Z2757⟩,⟨⟨Z916,Z3832,Z916,Z916⟩,Z1615,Z2237,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z454,Z3327,Z454,Z454⟩,⟨Z1105,Z4093,Z1105,Z1105⟩,Z1783,Z2419⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨Z1339,(R (R Z4161 u63 63) u127 127),Z1339,Z1339⟩,(R u70 Z1935 70),Z2627⟩,⟨⟨Z772,Z3713,Z772,Z772⟩,Z1491,(R u57 Z2078 57),Z2782⟩,⟨⟨(R Z949 u67 67),Z3868,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1635,(R Z2301 u61 61),Z2906⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3102 u108 108) u122 122) u123 123),Z161,Z161⟩,⟨Z990,Z4028,Z990,Z990⟩,Z1696,Z2341⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4115,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2471⟩,⟨⟨(R u70 Z668 70),Z3593,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R u7 Z1978 7),Z2686⟩,⟨⟨(R u65 Z830 65),Z3763,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,Z2172,Z2807⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3184 u58 58) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1035,(R (R Z4047 u63 63) u127 127),Z1035,Z1035⟩,Z1727,Z2366⟩,⟨⟨Z551,Z3439,Z551,Z551⟩,⟨Z1198,Z4132,Z1198,Z1198⟩,Z1863,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3629,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2019,Z2703⟩,⟨⟨(R u90 Z886 90),Z3817,(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1582 u127 127),Z2225,Z2845⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3310,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4080,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,Z2386⟩,⟨⟨Z583,Z3496,Z583,Z583⟩,⟨(R u90 Z1307 90),Z4149,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R Z1902 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z745,Z3660,Z745,Z745⟩,Z1434,Z2051,Z2761⟩,⟨⟨Z925,Z3839,Z925,Z925⟩,Z1619,Z2241,Z2889⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3335,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u7 Z1118 7),Z4098,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u67 67),(R Z2432 u127 127)⟩,⟨⟨(R Z630 u69 69),Z3539,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1347 u59 59),Z4165,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z781,Z3719,Z781,Z781⟩,(R Z1507 u26 26),Z2117,Z2786⟩,⟨⟨Z954,Z3876,Z954,Z954⟩,Z1639,(R u125 Z2312 125),Z2910⟩⟩⟩,⟨⟨⟨⟨Z187,(R u125 (R u121 Z3137 121) 125),Z187,Z187⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1704,Z2346⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨Z1168,Z4119,Z1168,Z1168⟩,Z1837,(R Z2482 u108 108)⟩,⟨⟨(R u70 Z676 70),Z3610,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R u71 Z1994 71),Z2690⟩,⟨⟨Z849,Z3778,Z849,Z849⟩,Z1540,Z2192,Z2813⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u125 Z3193 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2371⟩,⟨⟨Z555,Z3463,Z555,Z555⟩,⟨Z1207,Z4137,Z1207,Z1207⟩,(R Z1875 u5 5),Z2547⟩,⟨⟨(R u71 Z717 71),Z3639,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1415 90),Z2028,(R Z2722 u61 61)⟩,⟨⟨Z899,Z3824,Z899,Z899⟩,Z1587,Z2229,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z428,(R Z3314 u127 127),Z428,Z428⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u3 3),Z2395⟩,⟨⟨Z599,Z3509,Z599,Z599⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4153,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,(R Z1453 u61 61),(R Z2061 u72 72),Z2766⟩,⟨⟨Z931,Z3858,Z931,Z931⟩,Z1626,Z2277,Z2895⟩⟩,⟨⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,Z2436⟩,⟨⟨(R u6 Z641 6),Z3550,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1356,(R u70 Z1950 70),Z2674⟩,⟨⟨(R Z789 u72 72),Z3733,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u90 Z1512 90),Z2135,Z2791⟩,⟨⟨Z963,Z3881,Z963,Z963⟩,(R u1 Z1649 1),(R Z2324 u105 105),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z4020,Z978,Z978⟩,Z1661,Z2333⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1810,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3575,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2679⟩,⟨⟨(R u1 Z800 1),Z3750,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u90 Z1520 90),Z2161,Z2797⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R u125 Z3155 125) u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4038,Z1013,Z1013⟩,(R Z1716 u2 2),Z2358⟩,⟨⟨(R Z522 u67 67),Z3425,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1178,Z4124,Z1178,Z1178⟩,(R Z1847 u108 108),(R Z2487 u108 108)⟩,⟨⟨(R u7 Z688 7),Z3616,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1404 90),(R u71 Z2003 71),Z2695⟩,⟨⟨Z872,Z3786,Z872,Z872⟩,Z1561,Z2214,(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3303,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4073,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1745 u66 66),Z2378⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3649,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2039,Z2754⟩,⟨⟨Z907,Z3829,Z907,Z907⟩,(R Z1612 u64 64),Z2234,Z2875⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3320,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1100 70),Z4090,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2412⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,⟨Z1324,Z4158,Z1324,Z1324⟩,(R u6 Z1923 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z763 u8 8),Z3708,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1484,(R u57 Z2072 57),Z2776⟩,⟨⟨Z942,Z3863,Z942,Z942⟩,Z1632,(R Z2297 u61 61),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z4024,Z984,Z984⟩,(R (R Z1687 u105 105) u113 113),Z2337⟩,⟨⟨(R Z500 u3 3),Z3382,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1150 71),(R (R Z4112 u63 63) u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u52 52),Z2464⟩,⟨⟨(R u70 Z661 70),Z3582,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u7 Z1974 7),Z2683⟩,⟨⟨Z814,Z3760,Z814,Z814⟩,(R u90 Z1526 90),(R (R Z2168 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4043,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1722,Z2362⟩,⟨⟨Z529,Z3434,Z529,Z529⟩,⟨(R Z1187 u8 8),Z4129,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1851 u108 108),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3620,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1408,Z2013,Z2699⟩,⟨⟨(R u90 Z880 90),Z3801,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1566,(R (R Z2221 u108 108) u123 123),Z2838⟩⟩,⟨⟨⟨Z391,Z3307,Z391,Z391⟩,⟨(R u6 Z1073 6),Z4077,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,Z2382⟩,⟨⟨(R Z578 u108 108),Z3489,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1235 57),(R (R Z4146 u63 63) u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2583⟩,⟨⟨Z739,Z3654,Z739,Z739⟩,Z1430,Z2045,Z2758⟩,⟨⟨(R Z919 u3 3),Z3833,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1616,Z2238,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3328,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1110,Z4094,Z1110,Z1110⟩,Z1784,Z2421⟩,⟨⟨Z619,Z3531,Z619,Z619⟩,⟨(R Z1344 u59 59),Z4162,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1938 70),Z2630⟩,⟨⟨Z775,Z3715,Z775,Z775⟩,Z1496,(R u57 Z2080 57),Z2783⟩,⟨⟨(R Z950 u67 67),Z3873,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1636,(R Z2302 u61 61),Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3103 u108 108) u123 123),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z992,Z4029,Z992,Z992⟩,Z1698,Z2342⟩,⟨⟨Z506,Z3388,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2475⟩,⟨⟨(R u70 Z670 70),Z3596,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u71 Z1988 71),Z2687⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3764,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,Z2185,Z2809⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u125 Z3186 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4063,Z1037,Z1037⟩,Z1730,Z2367⟩,⟨⟨Z552,Z3441,Z552,Z552⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,Z1866,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1412 90),Z2022,Z2706⟩,⟨⟨(R u90 Z889 90),Z3820,(R u90 Z889 90),(R u90 Z889 90)⟩,(R Z1583 u127 127),Z2226,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R Z3311 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1079,Z4081,Z1079,Z1079⟩,Z1760,Z2387⟩,⟨⟨Z584,Z3500,Z584,Z584⟩,⟨(R u90 Z1309 90),Z4150,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R Z1904 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,(R Z1450 u61 61),Z2054,Z2762⟩,⟨⟨Z926,Z3840,Z926,Z926⟩,Z1620,Z2242,Z2890⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3337,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u7 Z1120 7),Z4099,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u67 67),(R Z2433 u127 127)⟩,⟨⟨(R Z631 u69 69),Z3545,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1348 u59 59),(R (R Z4166 u63 63) u127 127),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1946 70),(R Z2643 u113 113)⟩,⟨⟨Z784,Z3721,Z784,Z784⟩,(R u90 Z1508 90),Z2119,Z2787⟩,⟨⟨Z956,Z3877,Z956,Z956⟩,Z1640,(R u125 Z2316 125),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u125 (R u121 Z3138 121) 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1705,Z2348⟩,⟨⟨Z513,Z3415,Z513,Z513⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,Z1838,(R Z2483 u108 108)⟩,⟨⟨(R u70 Z677 70),Z3612,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u71 Z1997 71),Z2691⟩,⟨⟨Z852,Z3780,Z852,Z852⟩,Z1545,(R Z2193 u59 59),Z2818⟩⟩,⟨⟨⟨Z368,Z3200,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1741 u66 66),Z2372⟩,⟨⟨Z558,Z3465,Z558,Z558⟩,⟨(R Z1210 u72 72),Z4138,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1876 u5 5),Z2548⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1416 90),(R Z2033 u8 8),(R Z2725 u61 61)⟩,⟨⟨Z900,Z3825,Z900,Z900⟩,Z1589,Z2230,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z434,(R Z3315 u127 127),Z434,Z434⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1772 u3 3),(R Z2406 u63 63)⟩,⟨⟨(R Z601 u5 5),Z3510,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4154,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u6 Z1914 6),Z2606⟩,⟨⟨Z755,Z3690,Z755,Z755⟩,(R u125 Z1470 125),(R Z2062 u72 72),Z2767⟩,⟨⟨Z933,Z3859,Z933,Z933⟩,Z1628,Z2278,Z2896⟩⟩,⟨⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1801,Z2440⟩,⟨⟨(R u6 Z642 6),Z3553,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,(R u70 Z1951 70),Z2675⟩,⟨⟨(R Z790 u72 72),Z3735,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u90 Z1513 90),(R Z2138 u58 58),Z2792⟩,⟨⟨(R Z973 u52 52),Z4015,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1650 1),Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3076 u52 52) u58 58) u59 59),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z4021,Z980,Z980⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3577,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1968 7),Z2680⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2800⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3158,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1019,Z4039,Z1019,Z1019⟩,(R Z1718 u2 2),Z2359⟩,⟨⟨(R Z525 u67 67),Z3427,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1181,Z4125,Z1181,Z1181⟩,Z1848,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3617,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1405 90),(R u71 Z2004 71),Z2696⟩,⟨⟨(R u90 Z873 90),Z3787,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1562,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2833⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3304,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z4074,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2379⟩,⟨⟨(R Z575 u108 108),Z3477,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1231 57),Z4143,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2040,Z2755⟩,⟨⟨Z911,Z3830,Z911,Z911⟩,(R Z1613 u64 64),Z2235,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z451,Z3321,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4091,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2413⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,⟨Z1330,Z4159,Z1330,Z1330⟩,(R u6 Z1924 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z769,Z3710,Z769,Z769⟩,Z1485,(R u57 Z2074 57),Z2780⟩,⟨⟨(R Z945 u67 67),Z3864,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1633,(R Z2299 u61 61),Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3100 u122 122) u123 123),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z4025,Z986,Z986⟩,Z1693,Z2339⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u52 52),Z2469⟩,⟨⟨(R u70 Z664 70),Z3589,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u65 Z821 65),Z3761,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,(R (R Z2169 u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1031,Z4045,Z1031,Z1031⟩,Z1724,Z2363⟩,⟨⟨Z538,Z3436,Z538,Z538⟩,⟨Z1194,Z4130,Z1194,Z1194⟩,Z1852,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z701 7),Z3625,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,Z2016,Z2700⟩,⟨⟨(R u90 Z882 90),Z3803,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1571,(R (R Z2222 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3308,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4078,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,Z2383⟩,⟨⟨(R Z579 u108 108),Z3491,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1237 u26 26),Z4147,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨Z742,Z3656,Z742,Z742⟩,Z1431,Z2048,Z2759⟩,⟨⟨(R Z921 u3 3),Z3835,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1617,Z2239,Z2887⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3331,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1113 7),Z4095,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,(R Z2429 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3533,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1345 u59 59),Z4163,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨Z777,Z3716,Z777,Z777⟩,Z1497,(R u57 Z2081 57),Z2784⟩,⟨⟨Z951,Z3874,Z951,Z951⟩,Z1637,(R u125 Z2305 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3104 u108 108) u122 122),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4030,Z998,Z998⟩,Z1699,Z2343⟩,⟨⟨Z507,Z3390,Z507,Z507⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,Z1831,Z2476⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,(R u71 Z1991 71),Z2688⟩,⟨⟨Z845,Z3775,Z845,Z845⟩,Z1537,Z2188,Z2810⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u125 Z3187 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4064,Z1041,Z1041⟩,Z1731,Z2368⟩,⟨⟨Z553,Z3446,Z553,Z553⟩,⟨Z1202,Z4135,Z1202,Z1202⟩,Z1869,(R u57 Z2506 57)⟩,⟨⟨Z709,Z3633,Z709,Z709⟩,(R u90 Z1413 90),Z2023,Z2707⟩,⟨⟨(R Z894 u66 66),Z3821,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1584 u127 127),Z2227,(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z421,(R Z3312 u127 127),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2389⟩,⟨⟨Z590,Z3501,Z590,Z590⟩,⟨(R u90 Z1312 90),Z4151,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1905,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,(R Z1451 u61 61),(R Z2059 u72 72),Z2764⟩,⟨⟨Z928,Z3841,Z928,Z928⟩,Z1623,Z2243,Z2892⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3339,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1122 7),Z4100,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1798 u67 67),(R Z2434 u127 127)⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨Z1353,(R (R Z4167 u63 63) u127 127),Z1353,Z1353⟩,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z786 u72 72),Z3722,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1509,Z2122,Z2788⟩,⟨⟨Z957,Z3878,Z957,Z957⟩,(R u1 Z1644 1),(R u125 Z2318 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u125 (R u121 Z3148 121) 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1707,Z2351⟩,⟨⟨Z516,Z3417,Z516,Z516⟩,⟨Z1172,Z4121,Z1172,Z1172⟩,Z1841,(R Z2484 u108 108)⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1396 u26 26),(R u71 Z1999 71),Z2692⟩,⟨⟨Z858,Z3782,Z858,Z858⟩,Z1546,(R Z2194 u59 59),Z2819⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z4069,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1742 u66 66),Z2374⟩,⟨⟨Z559,Z3469,Z559,Z559⟩,⟨(R Z1212 u72 72),(R (R Z4139 u63 63) u127 127),(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1879,Z2560⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u90 Z1417 90),(R Z2034 u8 8),Z2742⟩,⟨⟨Z902,Z3826,Z902,Z902⟩,Z1601,Z2231,Z2859⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3317,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R Z2408 u63 63)⟩,⟨⟨(R Z602 u5 5),Z3512,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4155,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨Z758,Z3691,Z758,Z758⟩,(R Z1475 u89 89),(R Z2063 u72 72),Z2768⟩,⟨⟨Z935,Z3860,Z935,Z935⟩,Z1629,Z2281,Z2897⟩⟩,⟨⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,Z2444⟩,⟨⟨(R u6 Z644 6),Z3557,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),Z1952,Z2676⟩,⟨⟨Z792,Z3737,Z792,Z792⟩,(R u90 Z1514 90),(R Z2140 u58 58),Z2793⟩,⟨⟨(R Z975 u52 52),Z4017,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),Z2330,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4022,Z981,Z981⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨(R Z495 u3 3),Z3378,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1146 71),Z4110,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u52 52),(R Z2460 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3578,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u7 Z1971 7),Z2681⟩,⟨⟨(R u1 Z806 1),Z3758,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1523,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4040,Z1022,Z1022⟩,Z1720,Z2360⟩,⟨⟨(R Z526 u67 67),Z3432,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1184 u8 8),Z4127,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1849 u108 108),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3618,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,Z2005,Z2697⟩,⟨⟨Z875,Z3789,Z875,Z875⟩,Z1563,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2835⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3305,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2380⟩,⟨⟨(R Z576 u108 108),Z3483,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1232 57),Z4144,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,Z2579⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,Z2042,Z2756⟩,⟨⟨Z913,Z3831,Z913,Z913⟩,Z1614,Z2236,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3323,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1103 70),Z4092,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2415⟩,⟨⟨Z613,Z3522,Z613,Z613⟩,⟨Z1336,Z4160,Z1336,Z1336⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨Z771,Z3712,Z771,Z771⟩,Z1490,(R u57 Z2076 57),Z2781⟩,⟨⟨(R Z947 u67 67),Z3866,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1634,(R Z2300 u61 61),Z2904⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3101 u108 108) u122 122) u123 123),Z141,Z141⟩,⟨Z987,Z4027,Z987,Z987⟩,Z1695,Z2340⟩,⟨⟨Z503,Z3385,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2470⟩,⟨⟨(R u70 Z667 70),Z3591,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u7 Z1977 7),Z2685⟩,⟨⟨(R u65 Z824 65),Z3762,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2170,Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3183 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4046,Z1034,Z1034⟩,Z1725,Z2365⟩,⟨⟨Z550,Z3437,Z550,Z550⟩,⟨Z1196,(R (R Z4131 u63 63) u127 127),Z1196,Z1196⟩,Z1860,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3627,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2017,Z2701⟩,⟨⟨Z884,Z3806,Z884,Z884⟩,Z1572,Z2224,Z2844⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3309,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2384⟩,⟨⟨Z580,Z3495,Z580,Z580⟩,⟨(R u90 Z1306 90),Z4148,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z743,Z3658,Z743,Z743⟩,Z1433,Z2049,Z2760⟩,⟨⟨(R Z924 u3 3),Z3837,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1618,Z2240,Z2888⟩⟩,⟨⟨⟨Z460,Z3333,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4097,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,(R Z2431 u127 127)⟩,⟨⟨(R Z628 u69 69),Z3534,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1346 u59 59),(R (R Z4164 u63 63) u127 127),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z778,Z3718,Z778,Z778⟩,(R Z1502 u26 26),(R u57 Z2083 57),Z2785⟩,⟨⟨Z952,Z3875,Z952,Z952⟩,Z1638,(R u125 Z2310 125),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u125 (R u121 Z3136 121) 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z999,(R (R Z4031 u63 63) u127 127),Z999,Z999⟩,Z1701,Z2345⟩,⟨⟨Z510,Z3403,Z510,Z510⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1835,Z2477⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R u71 Z1993 71),Z2689⟩,⟨⟨Z846,Z3776,Z846,Z846⟩,Z1539,(R Z2191 u59 59),Z2812⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u125 Z3188 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4065,Z1043,Z1043⟩,Z1733,Z2369⟩,⟨⟨Z554,Z3456,Z554,Z554⟩,⟨Z1204,Z4136,Z1204,Z1204⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨(R u71 Z714 71),Z3635,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1414 90),Z2025,(R Z2721 u61 61)⟩,⟨⟨Z898,Z3823,Z898,Z898⟩,(R Z1586 u127 127),Z2228,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z425,(R Z3313 u127 127),Z425,Z425⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u3 3),Z2393⟩,⟨⟨Z596,Z3508,Z596,Z596⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z4152 u63 63) u127 127),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,(R Z1452 u61 61),(R Z2060 u72 72),Z2765⟩,⟨⟨Z929,Z3854,Z929,Z929⟩,Z1625,Z2276,Z2894⟩⟩,⟨⟨⟨Z474,Z3341,Z474,Z474⟩,⟨(R u7 Z1124 7),(R (R Z4101 u63 63) u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,Z2435⟩,⟨⟨(R u6 Z638 6),Z3547,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1354,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z787 u72 72),Z3724,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1510,Z2126,Z2790⟩,⟨⟨Z962,Z3879,Z962,Z962⟩,(R u1 Z1647 1),(R u125 Z2322 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u125 (R u121 Z3149 121) 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4036,Z1003,Z1003⟩,Z1710,Z2356⟩,⟨⟨Z519,Z3420,Z519,Z519⟩,⟨Z1174,(R (R Z4122 u63 63) u127 127),Z1174,Z1174⟩,Z1844,Z2485⟩,⟨⟨Z682,Z3614,Z682,Z682⟩,(R u90 Z1402 90),(R u71 Z2000 71),Z2693⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3783,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,(R Z1556 u63 63),(R Z2195 u59 59),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3301,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u66 66),Z2376⟩,⟨⟨Z564,Z3470,Z564,Z564⟩,⟨(R Z1213 u72 72),Z4140,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1880,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3644,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R Z2035 u8 8),(R Z2749 u113 113)⟩,⟨⟨Z903,Z3827,Z903,Z903⟩,(R Z1609 u64 64),Z2232,Z2862⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3318,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2409⟩,⟨⟨Z607,Z3514,Z607,Z607⟩,⟨(R (R u90 Z1321 90) u122 122),Z4156,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1920 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z760 u8 8),Z3696,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,(R u57 Z2067 57),Z2770⟩,⟨⟨Z937,Z3861,Z937,Z937⟩,Z1630,Z2283,Z2898⟩⟩,⟨⟨⟨Z481,Z3372,Z481,Z481⟩,⟨Z1132,Z4105,Z1132,Z1132⟩,Z1804,Z2450⟩,⟨⟨(R u6 Z647 6),Z3572,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1962 7),Z2677⟩,⟨⟨(R u1 Z795 1),Z3739,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1518 90),(R Z2141 u58 58),Z2794⟩,⟨⟨(R Z976 u52 52),Z4018,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2331,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)

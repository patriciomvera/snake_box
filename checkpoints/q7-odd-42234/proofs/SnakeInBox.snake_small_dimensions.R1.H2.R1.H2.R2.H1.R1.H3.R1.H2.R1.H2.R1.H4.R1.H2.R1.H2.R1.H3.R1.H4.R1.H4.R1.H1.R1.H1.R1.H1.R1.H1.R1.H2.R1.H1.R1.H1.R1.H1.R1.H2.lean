import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1925339) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 810733705035423890) (lf 3244303) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3440955) (lf 2214830101) (lf 2214830101)) (lf 101167217803412) (lf 5839167571) (lf 61030076801099)) (node (node (lf 3422855203) (lf 3473761) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 12765570287955625001034) (lf 132507192090831))) (node (node (node (lf 147339658756124) (lf 141304224653533) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3473689) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 1531270608053633044) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3506535) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 68725718605909) (lf 13577312605488510992464))) (node (node (node (lf 3422724115) (lf 141303956250849) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 141302345441489)) (node (node (lf 119309428007061) (lf 3195173) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607917) (lf 136354475212896) (lf 132504104607917) (lf 132504104607917)) (lf 7449731147) (lf 7047274537)) (node (node (lf 10671579287) (lf 3440975) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 1540282755446358038) (lf 139104127639781)) (node (node (lf 1026915284316102818) (lf 3506545) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11806208975238779502624) (lf 121510733455565) (lf 132507057660081))) (node (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 1477237857080344584) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 6510223439) (lf 136904835915945)) (node (node (lf 123705863954589) (lf 3490135) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 123709622509721) (lf 9298226494919463764140)) (node (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 1826911) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 128653061865496) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 123710025162911)) (node (node (lf 17044108140563) (lf 3490067) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3277117) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 6107619411) (lf 13355938164705535279146)) (node (node (lf 6644129827) (lf 3228003) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 12765570287405265141786) (lf 131407411994831))) (node (node (node (lf 13691617436) (lf 901214) (lf 13691617436) (lf 13691617436)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125358017388738) (lf 141302345490653)) (node (node (lf 10330428896601853558792) (lf 3195163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62126769446957) (lf 138552827412566) (lf 62126769446957) (lf 62126769446957)) (lf 14832771277) (lf 127558852591782)) (node (node (lf 2214846487) (lf 3211591) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 121510599237781) (lf 68727060930661)) (node (node (lf 10773348927599370608674) (lf 3457387) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 4362592287) (lf 53332555767885) (lf 13577312604388730732592))) (node (node (node (lf 5570256915) (lf 1157563659344281824) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 1572928) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080969475564880044) (lf 131956697071716) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 100949364644900102929465414) (lf 8121032805)) (node (node (lf 14966579351) (lf 3162451) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 122610110881991) (lf 139104127639725)) (node (node (lf 56627600613411) (lf 3473779) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421857) (lf 139103322218709) (lf 9445818464107210014928))) (node (node (node (lf 10182981046451145187346) (lf 3383707) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 58829040083011) (lf 57731139264549)) (node (node (lf 102815008776339) (lf 3309873) (lf 102815008776339) (lf 102815008776339)) (lf 33538661720085) (lf 7583965261) (lf 136905372803241)) (node (node (lf 106113677893785) (lf 3440987) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 136903762026649) (lf 7584211047)) (node (node (lf 57727649128485) (lf 3441021) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595545760) (lf 6510338135) (lf 141303956185305)))) (node (node (node (node (lf 1122313) (lf 208915598639164) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 1008928926440472734)) (node (node (lf 1252047977422446610) (lf 3277077) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 6107586579) (lf 15906726059)) (node (node (lf 11476983971) (lf 3424613) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 14967070923) (lf 1080995317913600174))) (node (node (node (lf 148439304618014) (lf 7382745150) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 123710025113761)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124835161333678124) (lf 128657491050586) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 6375596059) (lf 3424585) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 120960776315028) (lf 68727060930605)) (node (node (lf 99517413499043) (lf 3285391) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 68725987057693) (lf 132507192074449))) (node (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 1835104) (lf 4094042157) (lf 4094042157)) (lf 7047012421) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3424553) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 131956831289446) (lf 3557187619) (lf 3557187619)) (lf 16040730831) (lf 66528037642281)) (node (node (lf 35736342749209) (lf 3424597) (lf 35736342749209) (lf 35736342749209)) (lf 11584834533905444192282) (lf 122060287959190) (lf 139104396091597)) (node (node (lf 1324114368627269666) (lf 3375481) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 141300197744825) (lf 139103053717709) (lf 9445818464106941382832))) (node (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363464594523139899412) (lf 123709085573325) (lf 1117024664621465768)) (node (node (lf 864779649745649816) (lf 3342685) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311917) (lf 1117012018962530456) (lf 7449960551)) (node (node (lf 57728186064937) (lf 3383707) (lf 57728186064937) (lf 57728186064937)) (lf 4765294659) (lf 52232909938767) (lf 140754200363224)))) (node (node (node (node (lf 1376393) (lf 17249050845) (lf 1376393) (lf 1376393)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6778691653) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 12684894365) (lf 3440961) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 51132995624981) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 3359079) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 53332555817037) (lf 62129856946281))) (node (node (node (lf 13825851550) (lf 141304224751809) (lf 13825851550) (lf 13825851550)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 5839118407) (lf 123709890961569)) (node (node (lf 88520954912905) (lf 3293473) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 125359358771296) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 7584161895)) (node (node (lf 10805829787) (lf 3162443) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 1761367) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 3408241) (lf 125905692598437) (lf 125905692598437)) (lf 105015844126878) (lf 123709890978005) (lf 132507057856721))) (node (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 1966192) (lf 7315365933) (lf 7315365933)) (lf 7047094281) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 136904835916005)) (node (node (lf 53330676293657) (lf 3359063) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 123709622509781) (lf 9298240007368016167116)) (node (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 9298167940976811344028) (lf 679987))) (node (node (node (lf 99516339658901) (lf 3293453) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 13134568226422339960868)) (node (node (lf 2214830107) (lf 3227961) (lf 2214830107) (lf 2214830107)) (lf 101716973625493) (lf 123159329751244) (lf 61030211084363)) (node (node (lf 1008911880453062808) (lf 3342687) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 95507501207548606221221916) (lf 52233044189259) (lf 7449927759)) (node (node (lf 89464347826477860678582280) (lf 102264782405656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 6376087583) (lf 1153058409375531192))))) (node (node (node (node (node (lf 548883) (lf 1925307) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 123155503644696) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 954848893111279762) (lf 3260687) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 129757943210180)) (node (node (lf 4093911069) (lf 3506491) (lf 4093911069) (lf 4093911069)) (lf 103366241058964) (lf 6107603027) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3490145) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 12765570287955625000986) (lf 132507192090799))) (node (node (node (lf 1417373) (lf 141304224522429) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3490073) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 128657222615126) (lf 62126769446959) (lf 62126769446959)) (lf 14832738507) (lf 130857454854342)) (node (node (lf 8117414157133615939732) (lf 3457347) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 12544200348022960848916) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3359083) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 51133398294557) (lf 13577312605488510992432))) (node (node (node (lf 5570207763) (lf 141303956250817) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027736550504854511682) (lf 123709622460577)) (node (node (lf 119309428072601) (lf 3227941) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607913) (lf 138553498501216) (lf 132504104607913) (lf 132504104607913)) (lf 6375989319) (lf 66528037642341)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 1540278906820018198) (lf 130307900350669)) (node (node (lf 1026919682362613922) (lf 3359091) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11806208975238511067168) (lf 139103053766869) (lf 141303419314385))) (node (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 1477237857751449608) (lf 7181459491)) (node (node (lf 102814874558611) (lf 3522861) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 7583965263) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3539287) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 136903762043033) (lf 1957999)) (node (node (lf 31339370061863) (lf 3375485) (lf 31339370061863) (lf 31339370061863)) (lf 141300197695649) (lf 53332690034775) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 5704818755) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3162431) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 5839151171) (lf 13355929156955920744490)) (node (node (lf 87650737709102135901454371) (lf 3260771) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 14967087323) (lf 131407411994799))) (node (node (node (lf 385055) (lf 901182) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 138549740404776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125358554259650) (lf 123710025212065)) (node (node (lf 10330428900450345598984) (lf 3244315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62126769446953) (lf 123159932829786) (lf 62126769446953) (lf 62126769446953)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 119311307415701) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 3178861) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 68725987057749) (lf 141303419363565))) (node (node (node (lf 82814444134824463330082835) (lf 1157563659344281792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 1736788) (lf 4094009387) (lf 4094009387)) (lf 117661570228418) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880040) (lf 136354743648356) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14027448523) (lf 66527500738601)) (node (node (lf 14966841503) (lf 3277139) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 119311441649815) (lf 139104396091621)) (node (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 123709890928797) (lf 9445818464107210014896))) (node (node (node (lf 10182981059645553156114) (lf 3178761) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (lf 11363464596172608782372) (lf 62128917192781) (lf 1117024664621465828)) (node (node (lf 123705863938201) (lf 3490139) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 136904298930329) (lf 62129856897071)) (node (node (lf 31338833158153) (lf 3473789) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933595480224) (lf 53332690001951) (lf 141303956185273)))) (node (node (node (node (lf 2751668233) (lf 1711436585126035516) (lf 2751668233) (lf 2751668233)) (node (lf 8560118009301034123428) (lf 1376296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 1004422578034032798)) (node (node (lf 87421443301523) (lf 3162391) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 61029808365607)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 102157552558725185994768402) (lf 1071986469458493610)) (node (node (lf 93469629776035) (lf 3457381) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 999920078253801626) (lf 1080995317645164718))) (node (node (node (lf 1433759) (lf 7382745150) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 5302181955) (lf 141302345490593)) (node (node (lf 101715631349911) (lf 3211553) (lf 101715631349911) (lf 101715631349911)) (node (lf 11216124835161333661736) (lf 131956025983066) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8707854109071898132676) (lf 7047274597)) (node (node (lf 4228112407) (lf 3457353) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 118761551593620) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 3309935) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 68725718556749) (lf 141303419363505))) (node (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 1867876) (lf 7315267629) (lf 7315267629)) (lf 7047094343) (lf 6913040483)) (node (node (lf 50031738724379) (lf 3457321) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (lf 13893198023) (lf 7584161833)) (node (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (lf 12819341499) (lf 118761685827734) (lf 139104396091565)) (node (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 139103053717661) (lf 9445818463007429755056))) (node (node (node (lf 99516339626131) (lf 3195149) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 13134568226422340206628)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464596172608667668) (lf 132505178595533) (lf 1117024664621449384)) (node (node (lf 1008894837821505688) (lf 3211615) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311901) (lf 1117015867454570648) (lf 61030076833839)) (node (node (lf 89464347826477860678582308) (lf 92369177608216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 6376087639) (lf 140754200363192)))) (node (node (node (node (lf 368669) (lf 17249050813) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 86871620378770) (lf 3375385) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3473729) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 46734814781461) (lf 62129722712141)) (node (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 68725987057755) (lf 62129856946257))) (node (node (node (lf 1204243) (lf 141304224686305) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912860231) (lf 141302345474257)) (node (node (lf 101715631349909) (lf 3359011) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 126458870415456) (lf 132504104607919) (lf 132504104607919)) (lf 7449747535) (lf 62129454243881)) (node (node (lf 10805829783) (lf 3195211) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 52232641470487) (lf 139104396091627)) (node (node (lf 125906229469349) (lf 3441009) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 123709890977997) (lf 132507057856689))) (node (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 90673421238059478307651620) (lf 2031736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477237857751449668) (lf 7181492323)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286643) (lf 138554169589866) (lf 33538930286643) (lf 33538930286643)) (lf 16040714439) (lf 128108608659625)) (node (node (lf 10625612834976808796184) (lf 3408215) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 136903762043093) (lf 9298240007368016167084)) (node (node (lf 95668787273890) (lf 3506553) (lf 95668787273890) (lf 95668787273890)) (lf 141300197728441) (lf 9298167940976811278492) (lf 203416228479026))) (node (node (node (lf 117108525703317) (lf 3326221) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3277113) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 131955422773452) (lf 61030211084331)) (node (node (lf 1335331) (lf 3375457) (lf 1335331) (lf 1335331)) (lf 95509714830349899919622172) (lf 52233044189211) (lf 7449927727)) (node (node (lf 89464347826477860678565896) (lf 105563317338136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 6376054863) (lf 2072811))))) (node (node (node (node (node (lf 548899) (lf 1794235) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 125354526933016) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 954862087519248530) (lf 3293455) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 129757943210148)) (node (node (lf 6241394717) (lf 3522875) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 5704933443) (lf 13355938164705535475786)) (node (node (lf 2886000675) (lf 3514795) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 12765570287955624935450) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 1585320401323032608)) (node (node (lf 10330320810210796666888) (lf 3522841) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737416605737) (lf 131955757547606) (lf 35737416605737) (lf 35737416605737)) (lf 15906480331) (lf 130857454854310)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 1531274456545656852) (lf 68726792478797)) (node (node (lf 10773132750418941878306) (lf 3391851) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4362592315) (lf 68725718605901) (lf 13577312605488510795824))) (node (node (node (lf 1812127763) (lf 141303956119745) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 6789122479188201341064) (lf 3309861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912544936) (lf 126459138850916) (lf 864788446912544936) (lf 864788446912544936)) (lf 7449731143) (lf 7584161893)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 1540282755446259734) (lf 130307900350637)) (node (node (lf 1026919682631049378) (lf 3391859) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208974138999439392) (lf 121510733455517) (lf 141303419314353))) (node (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 1477237857751433224) (lf 106993846205060452603936802)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286613) (lf 62128917192783) (lf 132506789388457)) (node (node (lf 123705863954585) (lf 3359067) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 136904298930389) (lf 62129856929895)) (node (node (lf 31339370061861) (lf 3391869) (lf 31339370061861) (lf 31339370061861)) (lf 7121298999747529801888) (lf 6510338139) (lf 206716307046456)))) (node (node (node (node (lf 1597603) (lf 208915598770268) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 6778560579) (lf 122610245099679)) (node (node (lf 47830836387863) (lf 3195157) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 1892455)) (node (node (lf 85837127663781805736280084) (lf 3211583) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 5839151123) (lf 13355938164155175485482)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 14832853195) (lf 1080995317913796814))) (node (node (node (lf 647199) (lf 770110) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 1474612) (lf 96218878664867) (lf 96218878664867)) (lf 1026937276964839618) (lf 141302345490649)) (node (node (lf 10330428900450345582600) (lf 3277083) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11215908654132681343016) (lf 125358956118106) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14832738501) (lf 1908841)) (node (node (lf 6375612447) (lf 3375433) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 121510330671253) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 3309933) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 53332555767837) (lf 132507192107217))) (node (node (node (lf 10134659219) (lf 1157563659344150720) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 1753174) (lf 7315234859) (lf 7315234859)) (lf 126457663250626) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3375401) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080969475564863656) (lf 138553766936676) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14027448519) (lf 7047258153)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455803985946) (lf 122609976533143) (lf 132507057823949)) (node (node (lf 56628003266595) (lf 3539315) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389105) (lf 139103322218701) (lf 8892402629997261095088))) (node (node (node (lf 86321931657363) (lf 3211529) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 58829979639883) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (lf 11363464596172608782356) (lf 7584096337) (lf 1080992019110461608)) (node (node (lf 123708011454621) (lf 3178845) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 1117015867454570708) (lf 7584211023)) (node (node (lf 57728185999397) (lf 3506557) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933327044768) (lf 6510338127) (lf 141303956054201)))) (node (node (node (node (lf 145138219417609) (lf 1711436585126035516) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5704884293) (lf 1843297)) (node (node (lf 118207768879251) (lf 3211543) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3375425) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 1744981) (lf 1941613)) (node (node (lf 1351717) (lf 3506533) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 1810525) (lf 1076488969238724782))) (node (node (node (lf 1695903) (lf 141304224751857) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (lf 5839052867) (lf 123709890961617)) (node (node (lf 119307280507017) (lf 3244321) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783085) (lf 136354072559706) (lf 106114751783085) (lf 106114751783085)) (lf 1695823) (lf 57731273498665)) (node (node (lf 6375596055) (lf 3490121) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 120960574849172) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 3342703) (lf 125906229436579) (lf 125906229436579)) (lf 105565935583406) (lf 68725718556701) (lf 132507191877809))) (node (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 1884262) (lf 4094009381) (lf 4094009381)) (lf 5436399625) (lf 7181475939)) (node (node (lf 50031738740763) (lf 3506473) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (lf 14966972619) (lf 8121032745)) (node (node (lf 35736342732825) (lf 3490133) (lf 35736342732825) (lf 35736342732825)) (lf 12819325099) (lf 999917878962077846) (lf 139104127590605)) (node (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 9298167940976811344076) (lf 811091))) (node (node (node (lf 117108525670547) (lf 3244301) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 12175328519692063703115) (lf 13134550210374361710628)) (node (node (lf 981886983952629915) (lf 3522869) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447589) (lf 132506252353743) (lf 1925227)) (node (node (lf 1008911880453079196) (lf 3277151) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570810925) (lf 1117015867454554264) (lf 7449960527)) (node (node (lf 89464347790445215167578120) (lf 98966247473176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5570601027) (lf 52232909938719) (lf 140754200232120)))) (node (node (node (node (lf 630813) (lf 16980484285) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 11953940565911115702338) (lf 1585320401457348688)) (node (node (lf 117658348617879) (lf 3408153) (lf 117658348617879) (lf 117658348617879)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 12684861589) (lf 3506497) (lf 12684861589) (lf 12684861589)) (lf 11511056563710483300376) (lf 1531274456545771588) (lf 62129722712109)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 53332555816989) (lf 62129856946225))) (node (node (node (lf 1543675923) (lf 141304224686273) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912925767) (lf 123709890896033)) (node (node (lf 119307817394325) (lf 3424547) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 128657893703776) (lf 106114751766697) (lf 106114751766697)) (lf 5302214727) (lf 8121032807)) (node (node (lf 12819112095) (lf 3260747) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 52232641372183) (lf 132507057873101)) (node (node (lf 125906229502117) (lf 3457393) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 139103322218715) (lf 141303419347153))) (node (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 2064508) (lf 11879686315) (lf 11879686315)) (lf 1477224662940811272) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 136355548954736) (lf 33538661834789) (lf 33538661834789)) (lf 16040845519) (lf 136905372803303)) (node (node (lf 10625756950164884652056) (lf 3424599) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026805) (lf 119311441764505) (lf 8855504637150434525356)) (node (node (lf 126455515512999) (lf 3539321) (lf 126455515512999) (lf 126455515512999)) (lf 106115557105825) (lf 9298154428528259072156) (lf 2039929))) (node (node (node (lf 117110136316053) (lf 3162383) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 4093878299) (lf 3359035) (lf 4093878299) (lf 4093878299)) (lf 103366442524836) (lf 131956429430990) (lf 59930565173323)) (node (node (lf 2617548835) (lf 3408225) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 51133398278171) (lf 110620845065368920025317422)) (node (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 6376054815) (lf 2072795))))) (node (node (node (node (node (lf 141841429446674) (lf 138554170359994) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160359) (lf 126454038577176) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 1053962173398212802) (lf 127558718357668)) (node (node (lf 4093878293) (lf 3178813) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 5704933395) (lf 13355938164705535475754)) (node (node (lf 3422871587) (lf 3195235) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 12765561280206010400794) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 7449862207) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 116561924366530) (lf 123710025212113)) (node (node (lf 10330428900450345598996) (lf 3162395) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695672361) (lf 136353804124246) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 3227973) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 121510599237829) (lf 68726792478765)) (node (node (lf 10773348923201055662114) (lf 3441003) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4362592303) (lf 68725718605853) (lf 13577312605488242360368))) (node (node (node (lf 5570224147) (lf 141303419248833) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 1523770) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3211559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026328744) (lf 128658162139236) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7449862223) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 12617996332616565440534) (lf 139104127639757)) (node (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 123709890928845) (lf 132506789224625))) (node (node (node (lf 10182836931263069331474) (lf 3547567) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 50032947060803) (lf 1876069)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (lf 31339638464533) (lf 6510223437) (lf 136904835899561)) (node (node (lf 123708011454623) (lf 3391835) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 123709622493337) (lf 7584211051)) (node (node (lf 26940786647049) (lf 3416479) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933595545776) (lf 53332690001999) (lf 206716307046456)))) (node (node (node (node (lf 13020446866) (lf 208915598770236) (lf 13020446866) (lf 13020446866)) (node (lf 128105521225897) (lf 138548666662936) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 1008928926708908190)) (node (node (lf 1252017190694215698) (lf 3227925) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 61029942616163)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 6107586627) (lf 16040960235)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 14832853147) (lf 1080995317913796782))) (node (node (node (lf 647215) (lf 7382745150) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 125358554316997) (lf 141302345490641)) (node (node (lf 88520954929301) (lf 3490077) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124826914795126824) (lf 126458467762266) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 4228112411) (lf 3408201) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 120960776315076) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 3342701) (lf 125905424130211) (lf 125905424130211)) (lf 11732417495893935505438) (lf 68725987057741) (lf 141303419363561))) (node (node (node (lf 10403094675) (lf 1157563658807279808) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 1785946) (lf 3288703013) (lf 3288703013)) (lf 5436399685) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3408169) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (lf 14966989007) (lf 8121098345)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 122060287959238) (lf 132507057823917)) (node (node (lf 1324083581899038754) (lf 3252619) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691389089) (lf 139103322218653) (lf 9445818464107209818288))) (node (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (lf 11363446580124630417428) (lf 12396716473473078771788) (lf 1117020816129425576)) (node (node (lf 123708011454617) (lf 3277149) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311925) (lf 1008925627905638552) (lf 7584210991)) (node (node (lf 57727112224777) (lf 3539325) (lf 57727112224777) (lf 57727112224777)) (lf 9445602263833815416992) (lf 6510338079) (lf 136904835801273)))) (node (node (node (node (lf 1245321) (lf 17249050861) (lf 1245321) (lf 1245321)) (node (lf 8560118005452542083208) (lf 105564391079976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6778626117) (lf 53332690051153)) (node (node (lf 118208171548823) (lf 3227927) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3408193) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 51132995625029) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 3539301) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 53332555817045) (lf 1974385))) (node (node (node (lf 1695919) (lf 141304224751841) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 6912794691) (lf 141302345474265)) (node (node (lf 119309428007063) (lf 3277089) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 138553095848026) (lf 106114751783081) (lf 106114751783081)) (lf 5436465223) (lf 66528037642343)) (node (node (lf 6375858207) (lf 3539273) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 990910679573102740) (lf 110016382146554406048989228)) (node (node (lf 99517413531813) (lf 3375473) (lf 99517413531813) (lf 99517413531813)) (lf 105565935583390) (lf 105180088500219139439820828) (lf 141303419347177))) (node (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 1917034) (lf 7315234853) (lf 7315234853)) (lf 5436383241) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 16040714443) (lf 132506789404901)) (node (node (lf 53328528777241) (lf 3539285) (lf 53328528777241) (lf 53328528777241)) (lf 12819325083) (lf 122060220711062) (lf 139104127590573)) (node (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 8265136760400524181660) (lf 811059))) (node (node (node (lf 117110136283283) (lf 3260685) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 113813212455107) (lf 13134568224772871192612)) (node (node (lf 1286173) (lf 3178809) (lf 1286173) (lf 1286173)) (lf 103916265447573) (lf 132506252353741) (lf 61030211084387)) (node (node (lf 1008911880453079192) (lf 3318163) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570810909) (lf 1794139) (lf 7449960495)) (node (node (lf 89464347826474012186542088) (lf 1245208) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644342851) (lf 6376087631) (lf 136904768684216)))) (node (node (node (node (lf 630829) (lf 16980353213) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 123156577386536) (lf 32438613270563) (lf 32438613270563)) (lf 117111747289283) (lf 1585320401457348640)) (node (node (lf 117658348609682) (lf 3424537) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416622121) (lf 125358687682646) (lf 35737416622121) (lf 35737416622121)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (lf 11511308769138242289688) (lf 1531274456545771540) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 51133398294605) (lf 62129856716849))) (node (node (node (lf 1812111379) (lf 141304224555201) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 119307280490633) (lf 3457315) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 131956428636256) (lf 132503030833321) (lf 132503030833321)) (lf 6375989323) (lf 66527500754985)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 1540282755446358086) (lf 132507057873069)) (node (node (lf 810742502202319010) (lf 3482023) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238779568160) (lf 123709890977949) (lf 141303419347121))) (node (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 12101532530699875680264) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 138554572243056) (lf 33538661834773) (lf 33538661834773)) (lf 1712209) (lf 132506789404841)) (node (node (lf 10625756967207516225564) (lf 3473751) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738222026797) (lf 136904298930391) (lf 9298240007368015970476)) (node (node (lf 126455515504802) (lf 3187075) (lf 126455515504802) (lf 126455515504802)) (lf 141300197728433) (lf 9298167940976408625308) (lf 25233924200))) (node (node (node (lf 117110136348821) (lf 3211535) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 6241361947) (lf 3391803) (lf 6241361947) (lf 6241361947)) (lf 103366442524820) (lf 131956429430988) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3440993) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 52232909905995) (lf 132507192090855)) (node (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 105784551419033653416149022) (lf 2072763))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca43f94cd98a02147a66bcc470ce521c60108471085a21c266ac7e7162e19ca57ac7db15ea1f92669c76719a30e944154ccf8ece20a248fc3a51721219e433891e999b1d9c665c5e9105133263388cc7995a2bde57b8990998b13b43d04cc389da1ea2660c6b10fbd32fe35687de997b105c3384cbb881a10d42304cb98b56203265bc83b104932d62ca84090a6932ce2828507160532c632a8721083619c2657c6dd106a1fca656c71f101d32ae32a87170d8619c242ac9e110a92c4627687670f41215e42b841316212c2e585803099531c34383849108e1329e02f82ec976f018c5db4869933221a44e887de994b1dc434b4ca3861a0b3c1ae82ea994321c40104c9f874620aa64ec36f061a326e643881095f32be44ea4c998a02325e031851e992b1b24649c4190ce1324618987e2991f1b14031885396ea19c2428c85310a1323621e853e99172be44a84c8993b6219428f4c8793d2218643089d50fc53216406885f90be2792641c36f1021320603182ec98ff106463ec67115f2264263dc4190ce2264c28e49b380621df44428977136531e6237846b160531de5b4867298eb0e94417493980c6068418782ee885b277c49c439d88061284216439b873a008c1cd4c7385de0bc4183835b07dd2ffe27b8bfe96fb0e4c5be4c718956129c3414c6f8f0e07643524c6d82da173c3254c3f889230fa635c0e10b2531a6256842698cf00342238c658d46318e354878703b53186256842c98af315c62fc6d30d8a288262ec7870fa1315e62b8ac898b70c3c62cc0130159315e3668a2698ab1acc3668a2298a704ec0a383ea934721a44d189c30e0a15fc3ed4c51871e0bfa618c2bb077123b661888ec989f181c3234c4d8bc2312a590c7871641312e3b1882898930b0c1f34c47962e1f7a42fc85f188b274c3ef4c4397961f7a620c9bf126530fe3c286a2987b1b7c3e64c3b96da274a61cc26b005130de19587f4986b0cac3f94c33874a2f0a618c9e7119d30be4eb895c985b2c3c29f495993e22562615c2ab03f530a659d898c921f00c41d788831362243a613c1bb0dca1a12612c65b0d6e308e21e869498431bec1a64c1f83761b9439c8684983b224c4ef88b097b712e45ed4c1b86422ef25c5c321171530661be82fc982f0c8416183e4910f25e442ec03110ba221a60ac3670695304e2768622982317a45f64c0f933227c44964be797ce14924a7c94f13ce25f2606c7d90a41302e200844c98131d3401448d790ce235a603c779105123464eb88d0980b2ff44084c0396ea2ce2418c5ed106130063a88753022e00a25ffc74d0fa52f3e3a88bce97fb2bdc4774bfb95ee25425fcc7690ca61a525fbc6530d312fd632987690d5e1a5a5f9c98f119d2fc63bd882a97df17945f6c76910512fae5eb889c97d30a5401c4be792a218945f2c86112fd2f8e36e87f097c32f5c48b4bdf8bda2f763118bdb897620a25ecc3250fe92f5e4f388ec97ab1af43f24bd38c0215425e8c92f131f279c4c74bcf8ea600a25e6c9db114726144514bcb90c22752453c9df114d2f264ea89d712312f1e41684c710552f1601880db10fe22a64f088a8978717a44164bc1874620b25dfc76d10512ef616183ec977717cc41648d38ede20aa431c8d3077a218c48d4bb9884a00a25dbc5010a412ed61b088109767218c4694bb18fb623ac4f889c2975f107c29747578eae00a25d6c6e117570cbc3f94ba98ef22e9e2f68828974b17844144ba390222e864e98b9f93ce27925cec85f13ca20425cdc55f173321143f84b978ab61fda5cac55b0fe92e4e19287f2972317944164b43968607da5c7c60d0aad2e362f0882c97170b0c1f74b898ec61a9247ac86711e92e1e2af8b3e970b17844194b819702253a5c1c8ed1703217c5bfc9d30fc52df61c8802896f71f944e989e711da0bba5bcc52110cb21944aa4b7790721fd25bac5211327264c4df895296e714841778b7192aa2dbe4c288f296db279c4a74b6b86521fda5b4cb1311e12d9e32d8b658ee21a525b1c76910552d8659d89d096bf2c5c3f24b5d93aa275c4dd4b5b8b3620425acc43b0d292d5e49989bf13b12d562b287f09193273c4644b53869223f643488fc96a314fc262882896872d0c46948d5926a23525a7c6d90fe124d64328934969b1d8c4154b4b864a2d2642187f29257273c4954b478cb61f6a5a2c43d08c117c628485f1088214fa5a1c86313b21f925a0c7e5162b2c544764b3f90821fc246fc9b111bd2cf6167836705d52cee4f889989673106433a4b378ca619ca59ac4250a562cce1818b31871a2cbe1c58028965b140c3ed4b2b8ab61542594c6870d0a12bc3a78028964f1a1c34284af084d2c6626d8b18964b195438b87069647075437086a896431e1401c4b1f8caa1c7c3824b1d93c62c6e4f889a296330a6401c4b17931e2c564f389d2933f26fc4cf4afd95fa001a589c86313252c3e5878958962321540034b0f90d22532586c4a500512c2e43f8b0980422c1e42b887290a321440034b0580ca2c0e003802110a2277c43847498e921d1c0144b018e522bfe1b7880e88ff11fc2034afd806221544f0887e95f721fc0184af9901a2bde43089e895eb270c4f889d095e71adc3f04af18d861f82577c1ad06012bb603e853295d72954574c6b70fbd2b9e1868a4895cb2924571c3171425) (q (ReplayFast.packedGroup 6 0xc245cc977117122be4d888ae90ef26c443b485b9362216a003c9b1000d24f64d8893c9113273c4444859939e216247cc9cf11f1230e4e788c2912f273c44b488f939e223a437c9cf10dd19964f086649277278449d48db93c2236a460c9e1118122364f0888c910b277c442490b93be242a46cc9df11b1224e4ef8892917f275c45f488393ae220a4a5c9e71b5525264f3896691ff279c47f48bd93e222f243dc9f110f524864f8896484b7248412d490592422412452c921114904364c2810c809726140254941930a25aa491c98512c10ffe4df83fe831726fc0c547db939a1f6a471c9cb0fb522fe4e387da917b270c3ed48bb93921f6a332c9870cc922be4c586649113262433245139296144a442c9490a2513264a084c887ff248c1ff425b91c6096a0c5c8bf0315220e45e818a90f722ec0c5410d915e0432025c889009500c6442803090ef220c018402190f6008243ac8750041216e43b8020800f216c003485990b2001a5fcc6af17f12cb632a8b2c9a031b346804c298ca630a263dc6b318f532261898c889b6b194c6da4c258eca3092716c6e71755344e35a8d1298db20fc6364ddf8642377a6ccc4a11b3138ae37387f69c5309741644e2782b20c2c1df4e258ece20aa711c0170432086c0c681de9c4311243554b478c9a191c0b78570938b279c4e28b469c3f05a41f74e1d89ba133c3e844d18f9613443e94e1b8d92310a4d4c9bf135127964f287e29c33071c21886a891df275c4774e0d83721a124d2c9e7134921fe08783e890e738443ba803110fe27844398e0d0e4e1c9401049e593ca274a70bc5091511385627b864c9c27015c0534d1f8e7a1cfc014487d90fa00c220ec43d1a3d0fc6231846507e21072708c5b11c1f0ddc4084e0d901e20341bb83750b5e0082705c5ef1059382602f837705d9381e08482ec90f300844bb88789c0b17cc284853e9c071f543384e01988626ea6ffc719101d37f62cd8a8a9bf7190c3e94df98f9612ac3e84df7853a086a6fac13f07d937ce4088b9f12b537c6218854e9bdf158c3fa4ded8b5e203242ac855000d37ae1568b0780422c1c4734927939e249a6f4c05505d924964f0892492bb275c4ae85409bcf013c08880849bcb166c4064de3832a071c10949e593ce27944074de18bca34ea6efc1bb1831377609c810f02e5376e37487f29bb31b9c3f94dd786b6203a6eac729101d26de3948dd0933326dc4cc4dd38a122a2a6e8c7a3101e373e5cf89b898131af4548475b8e9e30223acc759004e1d6a6e6c2ad006221f44724dcb8d8e339a6e4c82b1b8f0e945244dc5804a008c3ae43b7828e052c59543b5876e00cc1da4dc38d7a10f43ef8ced0a8935ee4f4897f0b6235ec4084dc18bfa20b26dfc44b099a136c3e64dbd86b2200c149823c9b77174c2e880289b7317342e780288733009401383989b6f13b43b286b90e321e826dac6b10fc22d8434c4db386020bf408e80829b6329b41b08a809b5f12ac27c4c7b8ca631ea6d6c6e919b536ae4e287da9b5306bc3424da797a211826d2ca6114ca368e2818ce49b43099c1cc4d9f859e291a6cec55b0a612cb620c8b2d0ce22c4c4e44d9b8ca619545674bf397e607da43ec9df10f93666201848298531a54614867099f71f6c67d853e9b2f00c40478883136222626cac2cf05d5364e28e89930ce936463b88cca9b1f1c7c4064d8d8e2a20326c5c2ab0f51361e3948d869b132fec28e495193ae25426c3c4191b0b322c28e4d838f42357c4dc453d8a7a118a4c8c9d71321227e4eb889e9b03210c5f14d7f90862f625fcc72917f234b4406493193ae24c26becc87101935ee081861e9af301dc17f4d778016111c04d85569aeb10642924d73865a0f926afc9e71abd35c60ac86249adf06841774d6d887a35ae29f86951ad3267c4af49d58e5220344f489d713aa359e36187de9acb07543524d6397421f82499c9d9002626fc49984609ac31b643524d5f93ca20326aec5091919356e3d389bd937e26f26acc5e5199d355e2f98cce9aab10f4276845a9aa71f7c6a8cc3b0a39353e2f2882896df06ec36d868692ab25545b782ec9a9b274c3f24d4b8e2e352632a8672910322040184d478d9e351642f8d369a871b5c3414d398d9e34e46814d4188a6187269fc7630f9d34f61d183e49a771dc44144d3997ca1f9a4c1c985130534de38c880c963b2c743834d358e2a1a12699c367102134c64ac897a9a5f20343b187150f9d2be6578872915f134b659d89e29a5727bc47a82ea936f27c44db4d2980fa033a693caf90fc1349630f88111a472e7c4be4d218eca347e32d86949a2b015468a4d1d886202a404385529a3701dc1814d19867a0c0268bc33700fa0cf268ac4090a65344e0d08b369a23312c3e74d0f834219d2686c563186d342e38a86709a131b3c6818be50fbd341e0ac861e9a0b018c1774d0389da18724cec9d7133934060d082eb16d22ce267fc06317032e0428f4c8980c632243f24cfd874a20b267dc95b13ce271267cc501087a2c3e20c853f161e147267bc31902b21f8c30f8be597ca275267ac35b102130b66168cd899e706841794cf1855607e2677c31b19d533b64ac89d099d71b543f24ce981460efa673c2ab0f45339620c851c99c71d8c3e64ce186b60baa66fc5950c993376280851c988f1b246238b3899b7) (ReplayFast.packedGroup 6 0x3a245448aa714362a6c51a8a9d0a06165c18887e313a6276c5b689491306147c2c1882d00c6035472a4e899c8612f474487fb149e294428488290ec6292c2cb89e70e961f2434184df0812187474fc94f0a393a5e4c1861c9d133a5c51c8a371d121fec51f4e978d5a0b3c74f85091d2e2b043ef89d313a2252c4ac853f10521a443fd8abb157a3a8636b8ccf157d3a7e3568a8b156a14043ef89d313a2252c4ac853f10521a443fd8aaf15621b5c6678ab29d2f1ab4284882d1d2e0eb41d583a50d1a34ec3fd8e9d1d3e2b6274bc5090d5a20b441483ad07560e943fd8ea10dae3a8c2cb8e970ece3a9274bc59715ba3a5c3ef4ea595b2342456b4ea39526333c54a4ea18a122b4c74e8e9f8fbe165c74bc9db1912260c72844bd949a390c25e8e969d3b2a4469d8a929d3710240ca86869d2f390c19f87f10fe615bc1988daa9ccb00340c68b26897b1b8c25e8a33147228dc74b8a410a02165c29f8d319a62340a25ec6d90dc612f45598bed155d12f636c86e3097a2afc5f68aba897b142437184bd191a256c5b6882d10520e943b48e65152a3a6603185970a3d39964ac897b105a20a41d683ab0ed2394454a44bd8a121b643718a9115a2165c681897f12fa254461789490a3e160c2c0806300ba035425e4889983a222452e8e6514593a5e36c843d14793a563b3865b1ad939967328a509d270aac18483bc9d230cc43fc4e659c8629347328a4e9d1f036c034888f115539965098c331cc6399436c87f10fe615a4734874b0d061094293882516fa0cd2745c4db089539a637a89e69ccb399432d8a7f199e2b443a586e30d0610943f88b7d0a4e2092732c509059e145467d894b117a238c218895b12fa23ac4a08541105a20a47348763032a39cc7458e651d1b3a343b487fb15ad3a363fd8ace9d17333c3b88e6515a139ce36c86a29ccb1d2c6acc6e30d09222628a8c1d0cce390c6ac8ab7158629145708aa91456142416783110fc6274c5eb89491112252a6acce65147228dc51a8e730ff628fc7458d5914813a2e3fd8a3f1d121d2c3428683084a2df44128d4f1b761d8c13287ca9d13353c3b3877114821b5c51e4e87833a3282742c2a1161539965268a131c8639947424e818846101a732ce8112922f5c3338a5b149e20b41d583ad10521f5428a88890ff62af433086630e021dd42c4888101ae2162444c311105a0e941d583ad10521f543f189d113b625644c1853f0a820fec34884c51cd222040cb8e6511113a161678e8514522874284894b13a639143f14e85859e3a044a58e838a12293a740c9d31cee296a73fc4cd09f1307660e8a529ccf0a843d34e6590b21c047334c1d867e399460e4e7d8ce62bec3908b089cf70eb473cc3ab161539de18887e29ccb390c5268e65149d39d636e87f29ccb29447328a2c9ce730cc5184e7181ae2c0a732ca131cca2f0a6d2c5691b4939be3fd8a089ccb068416785090a2a399445e88e319f625ec4758923128225dc73485409cdb223c43a4e6982660eac41484c510ee21f444888b71cd6160c30f80d31cd139ae167859d0b3232841b182f11b2a00f418780689ccb399452e4e698686056c1878d949ccf01142c44e658caa398e3fd8a569cb7287455a81a106221f8c72d89d29cc3113c28e4e5d859e252a6d2c3310fe930767218c1d14ce29845348a6514c6165c72e8b6d1b49393e72780d89cbb29845338a650a06165c4ad897d0a7e150430e861f105a20a425b8129050a21dc4568e5d0b0625a44a88da49cbb04a402280f901b130765168a4b183a294a72ac3ab074a394225ec53f0a8212f44168d978756365a60eca4f1426390c5268a510a06165c72e895b12fa150430e861f02523954184830f183a160c4b4895119c9307609480d301ae056c60e808e9cab06842818e610cae1964672894d12ae248447a85830b02365406980d709163952730c1a10a060b3c45f88e30fb625a443288f50b06160466c89771b2a034c245806306c6397e0ad885b116d39762cb850316da339249ec15b08e624f445b4e5b859e2db45eb894b05de365432b865900ca01741b18851194216a472cc41b0a39393632b8e4c9caf280c7288a009cab0d8c5814e539162056a728c5030b2e187430f8bdb10ee22dc0ad80f90202160c28f895112d1393e4548afa9c9b196457e4e4b95f622340334e498a121502723ce47062e0c345084e47942e0c445184e4594260c44516497786ba25da721ce41155617cc54e4e418bca17a454d4e3f8a6610042a944eb9582166c55a44e589d613945854e3d974232b271dc07f071a0bfa71cca13063627da71bca570e3e294a71ac31b002607ea719c13f02e538c63ad8029084a1a22717c293052e064a652c65b194938a604d85529b57291c4f8cdc71059279e52c8ccf14ad27863b2870493bf366c38f867093af195433849cb93962b5c38f8ac8939f13b40098462939b284c18a89f693971c643948ac6938f294c4c48a2c92cb25944e3880c939314cc08f852e938f203c1b38a390b3628da4c3c009130d270e1b38729131226fe5fe880e936300940784967831e259a4c5c6d10fc126260d08b3c930f01dc4c2c30105fe09ac0e0496592ca20324bbc2cf06120684175496b82b20c541e2496784be06fa4b2ca670b3629924b0c19f166d244e1438e288043244c010403192ee))) (q (ReplayFast.packedGroup 6 0x116a207cca1081e215242bcf3f117a19d416a88569e7f196432b88549e7b2afc3b38abc9e7714142838854808b01140484f3191e6228c43288f118822c4c031801308323cc462d861b08c93ce67398447164d3cde0c8823a9b2f0eb46cb4f358812354a784c35d1e113cce20c85209e631064366851d0faa2ce2141c279050607ca797c27f16153cb61fb894a9e57141c02e8b80881f1414207851c9e532f2c4804f2791ea2774792c7e314b53c8e20486889e432f6c30e4f1f889e188a78ecaa31bde282278dc4190cf13c663b48a7e9e2f2a046678a829e2b29f476c86e30ed22a0a789cac90ece2b1a788ca810ece2a0a787c655154537be1988dee83d31e840f487a49e1b141433088be9e1726f44a94f0980c6389c5f082ec9e0f14042a04f05859e0d9403282ec9e0704fc1f54f0185da03ec1a54eff802607e277ec70709221c32762c6870d0606347624efb9152236c114834f007e036a77cc7391de93bde00984649deb1b5c3424ef38caa1c843834e7d8caa1ddc73e4b4183421b2c5a08d949ddb333c56e4ee5834219e225ec4bd1d1f1ff452e4e7981f6396e13f8bc49caf00fc74744bd897a28b2728c8f513ba33aa2ccc5f90bee3af433188550b322bea06ac5030fc6274c5b689490a3a160c2c0882d1052035424684c11cf116b63bf86a2897b12f4528459987561ddc41544bd859e166425e8a131cae0c4472885e50bde17b45458ab70fc6274c4ed8b6d17ae260c7768afb110221f44588e5b12963b0c2d48c970a3a147c1fb806500ba2c2442c849303061894651815a8b5316b42d48b089d870c44758c2cf1d61396e5458311059e14142838859032e328c1778d9500ca018c28c836302b62c24273c4e70c493946509831114961f8c4ed89831052394472d8aad156e1d8c3fd8ab1199e1dc45598ec3155d396e18887e313a62f5c4c787dd059e06843658e5b1d970bbc28dc7d50a3619d2728c82d074a0eac1d68ee51ca1395e52e8ecb1cad3bc62b187f10fea1b643718331155e2acc777c7691b913bb61d5882b0eee1fec5584eeb832e06746594ee996d20bba773c8a318b5395e5278829105a0e941d583ad059e395c54b85030b2e3b94728897f12fa22fc4a485810e021fec56c4e57905220b41d283ab075a0b3c52585030b2e3b9476f85631cae1fec4bf897d141222fc4a487010b013b962cb8503059e0c3c0318c97129a255c49088f50b060d0c1764ee38a0a141c4284ee18d9a2ce276fce8d0fe93b7619889f69db7340c5054ed994fa1b6453f4ed79a062a52761c6d7187e3b047614ed580c627ca2ccca510b3228b2768c51110b116662cc8b659cc629722ccc599142522161d6882c8b33166425e8a5d059e221476885e10bca2ab455a86550342156c769854f0fea1ab421883071a2a266c4dc8b65155e2f8c559871716213b464428ed10d5a3b4c3668aca9da7156c3f84ed1910a294c67e88290ee21dd441683ab075a068432a86f51da223c44758b13124219cc33a87210e461be42048a5b0ab614bc2ca8a4f0b0a034c5854ed19da220a43b182cf05de015452d855b1b3a14cc2e985d11b7610a42008e3f0a9e052430784cf13ce2f8c5e787cf058229fa768c307172a296a442c2cf0a2a14e41888ed10bca2ab432a81a10d961f844e9898f17ae252c339867505d60bbc02187210e460fd41b2888519413b4636a8311059e145429c87e113a627444c78bd7105a20a41d683ab0eea3b445568655034221dc45e867505de010c20685129da30c443f089d317ae25244c78a5306220b3c32a81a10ce60bac38a86f906b60d0c41285950b093b3e009815901553b36227861c9a2b263c5eb86751a2a0bba2ccca510b323b2e2f28a4e9d93274c0c589d89d7b1984287894a9d6b056c312418b933e0b3c32d894b0a22143c75086970ee6220442c8225032e062a750c1cb03922bf2744c2c109be1f3a444c55d0a5d166625e859915861fec55e88891a762aea444cea111113a1e5e58cea911320b466783a5157e3b2453d45999d1212f452e8a2d1d6a1664346882d105222241d287630ee21d2c3e487cb1d7a249a2ccc5991d6939ae273861c8b331ab4346882d1052301c44483a3075a0eac1d287630ee2296c3ef89d313b2276c5eb8bb31882228c4c189270b321fec512459986221662493c7fb1501166635682cf0b3239542ca8dbb103e187c160814f07d516663a586670a2a15743fd8e6f1562004c440887d15f6249c2cc84df09ce1f3c735829d0c3e07ec0ab8e869d6b33f475a4ec98e9630fc3418ec1084a1f4c5be8ebf858236ec4124eb59d6a20a43b18ebf0d4611247608ec31cd339a47314ec78d0e1a0c762c26d037d3b0e3a587c89d8331c427c4ebf90521d8c53f88890e961f243e58ebd858236ec6388eb69d7728a47498adc9d730aac1de4eb59d6a398a75bcb7d1049395672a85309d6b295436b8e689d6714bc412842516f93ac61b18eaf833a0baa735c88d0b3a186c58480ab033a39aa756c1fb03f205f40e845998c3a16641f84e89897a156c3f886e30db23a24755cab715862b7c5f78ad49d530aac4b54e899d123a9e5278ea58bca2942751c5110a1e035457e4e8d93ee0cc45244e898ab61fc436c86e31111395629780550cf60bb460ec35b104922264148e8d199e1dc456844bd983a222452e84bd1c86) (q (ReplayFast.packedGroup 6 0x25ba476c19d1d62094c47681fa972b2e54730ce8713d12e561b38b41059e34cc4078861120222bc084896d9ca20bb2457c49d059e0d9c2db896d12e225bc45380211d62093439388eb11ea0d3c4ee80db0fc2000400180490d7e22bc45e44e79cc215dc25e84e71f3a28647d0882d060e17a450d8e45172a28a27d0c82d1e020b3c1b385ef0bda3e844f489e311de23f4176834b069220ac01f8e5a9f4317a450d85ed0bde178478082cf06ce34cc40785950b5e185c79787e31452156c6ce8ed30a5e153c02a86ad081210c417688f11882116a797c2cf13a62f5c47f8d95069220ac12b8f2e9f3b292c7ce830706220c3c4168f9f8bd2296c7c187f49f3b3c047cc4f9b905a3e3e7c78f01859e0d9c7804f998aee0b3c1b38f9713d2278c47788fd05da0d2c416803f0bde036c455888f1f2201a27cbcf8f10593c0670889e913c623bc47e8f009f2b3e444164f939c222ff47044f918bda17bc16783671f1e27a44f188ef11fa0bb41a583491056015c72d4f8f8bda17bc1b38d33101e16bc5a98b0910f22bec4d6882b059e0d9c3bb827f0ede0d2439b890111de26225a9c2cf16a539b673680689f1b2a5c1888f8b8fc63e26167836713a62e7c5eb88ff1a6638441a5882d0b5e17bc7bb44e789ce284a7acc9ed1306187a047c5450a7e011c0474045874a0eac1d682cf06ce3d643f189d313b62e7c5eb88ff114634cc708880f1b2a0bb42d7825700ae0114584885b194221e44148afb115a23644d688730eda036c39b834f033608a27acc3670fc6274c4ed8b9f17ae260c6998e11101e36542d782571ee5139e73084bd09ce3d64525830f1b8e36944fb4f8585e23e140344f8795ee203a7c2c03d0a1a15027b9cb091ee62bea22ec87708ba224400080689ecf1dc45694f59897a39847a784e69e4f0154298468f833a0bc2273c4330aee1a3c2738367059e23bc17680571c1236540cb8eb107560eb47ac89eb13c627b44d488fd130611a44148e6b1eee32841a788d91e4e21f2735c5af1cd511a61d583ad059e0d9c2f6882711022bec42c8b091df611a439286610e093d661b382cf11de38244c48eb107560eb4699880f0b5e328443c887d135a17b441488730eda1cda273c8ef06ce0b3c17685771ece27b44c184e70b62040430f85e91eb13e0e2ad856913fd139e7b389ed130623bc75883a507560eb42738f738bda3c845ed85af1cbf397c31144e791de3ac443b8afb116e2c240ad85af09cd3d9e1b388ef1b2a065c16782ed1d620e941d583ad1a66384440785af1eee3284584885b11b222cc448815b00d2010c43e88bf0bda3c941a7890313062f72792c6ff04511a3e2bb890113d23c9447988a30d1e34cc2d78367101e38442bb804510520eac1d688731e3b200452b4e13830a0d3a349c49f09f101161d583ad059e17b42f4861910ee2bec4568899161209341a780db008a384a347c5771e4a23c45d988eb13d234cc2d78367101e384448083a507560eb47b98f1d1ece20a469985af06ce203c70883ab075a0b3c5848873033a093439a8253069e036c0248001000622f4332868f0d2607ca78ec3a507560eb42f685e915f62c2439388011e3a2a02792c9e91efd10ce21989e917963c92793c7750451117643b8afb11223bec0348043007e22fc381834e886734cc70885950b5e3c9c4778931185e2f2c1678eb110b622441b382ed00aa2c241d583ad0fc62a5c57d85ed0a6214d420484e11f06015c0098f7d086611727c1ca9700d22834021803d0aba15045534f8191e6228c0544f278aee3c9c7bfc9011a6616bc70883ab075a0b3c1b38d951d623ddc0cb8b0910f20d3c57d88e10bda08a443988289efb36547588f7b832e2c0a7bcc4230a5d3dde1678eb105da216c01f88ad01b5144e00080050a253d9e4bf88b31ece2bea7bacb831d853dce4bf88ad114e21dc45885ed1ecf2f6c0ad86229cc312f47308f6714a134d616783670ede1dec13f8abf15760d2436e8901120a23bc4f78d951312203c0ca8d3515713dc616789e913c623bc45f88fd06960d240c487030452006c0ce80db1edf01741784f6d978e3d8e167836710ee21f44568f631a66203c2d985b519422d4e758824d16a623aa7b1c2cf13d2278c47788fd1ec60d2a7b5ca1f059e0d9c56083111ed2274c5cf88ff101e0d2441586fb10022af27b4cac119d6287a7b3c5ab1a66278c41685ed0bde20ac1b382cf11fa0d2413f834b13d223bc4a885771ea221dc57d88ad01b60194178851f02fe3cea7b2c06505e13d8e1678f0505da017406d4f6180ca3d7e178851f032e3cea7a8c50700ba147a730c4bd1ea239845284f5d933e22ea5a8c5fb16a13d6e2fd8c069cc3284c6e38f4b061e16ac69989f713da260c4f48c2f12a23d5c2f485010c3a398429f4f5993ee371c7abcdef14993d4650983ab075a15dc7a88ac106221f8c7aac311059e0d9c4e989d1173e2f5c47f8d33101e3b0c6ca8f0505da12740cb805d0a32328443a8859117a229c46c866101b63d4e114834e9ea33d2c7a7c31114b53d3630f88290c3a053c25d83e907da21f413388b1074203dc0ad4f4b8b5634cc4f6898313d223bc4a883ab075a0b3c1b38d951e0a3ac4176819700ba103c790c5ed1e41103e43e840f15f53d2632a8a3e9e8f29043b48a3c9e8b28fc3b38a409e87134427c4f418862) (ReplayFast.packedGroup 6 0x20b40228beb1d2e0ff448183bb12ca27b44c183ab075a21dc45b8f4a92cb0cfc6998e1112ca16bc7d2c7311cf53e161fe804510862962481c8431f0a20b44148ccf0eda0eac1d682cf061e3e4c7d288ef1d621394481859b1f3334cc691861c9f0b0b3c1878f9306ce2acc2cd8b911a660eb41d589e913c627b4477892113060bb459e8eb100ae065c7bf4e97808a0ff45f58e97105a0eac1d6882910860eec52c8ccf0eda3e147c18f9913d2278c4f688ef11fa260c1d583ad06ce3e5c46d8fe70b62187c7f5c01b059e040407c82f11fd30d3c0cb82289fcf3f4430f8fb18b2a16bc29880550d1e2c227ccc3671a6638447cc4f8587763b744218a59105a20a43b687691f6230bc477876307560eb47c285690fd2281c43b88990d4610c40474f859f0a16c47088fbb93da260c6814f8586ce0b3c7cb888d0a2a3eec0d08f849f771fdc52986d914a93ec6414876d105a0eac1d6836712fe27a4708880f0f363f443114e97808a2fac1fe88430aee3a5a7d4c55b1f4f1b643fb4e97905220b452c8ccf0eda240c4778fa492070c3c59e81971d620d9c16782ed07560eb47c98f9709ca3a4c77d85af1d2e240a7d2c3ab075a0b3c1878f9306ce27a46998f99901e21f42d7873119413e361858fb09f17158c3fb4f6b8a0214fa797c0131e5d3da63b38efb15f53d2e27686231fba056a79cc6d91e713cbe77b84630816110a5f5ce8f17d62972749c30f194e3ac45844e61874a0d747494beb97d612f61d284bc97d70ff40228839067e29e45e2c5e51b552e560a98b0a8d1f0b3c1b1868e9707156c6ce852f1f8602042008593004a20042698482808b011452d44338e721a0a022cfbb008a287c1888b830aee10cc5468f691ed60eb41d58f5497072fac73044338a2a0c442bb8bc5075a2e52022ce451f7610cc0228fa7143901162bb8045105a2f1c2f787e31e020d9c4e98b9f1a66203c2d78f2e88673eec7a58b8308662e447c64f4b8b563e92219cfa91e9610ca5c1cfbb1fce17947cc8b831f153e6628a84331e0214542198f989fcf145441684331f4e2e0a7f2c50119193f8e36b874b0d093f8656c8655159535be02a8d6e9fbf0e941ae8e269fbb13b468181050c453f6e5e58e769f773eec5284fd989d21c6c3d04fd78156015c0484fd58b06123c2c44fbb9f76296a7e9c4730b113eee7dd8a5c9f93004c2304fc1828a014a73ec7751cf93eee7dd8a129f7b1b3c3ef4fbb9f820ff41888fc91f760ff47e08fbc9fa3056c7e7c877116d3f3631184950c3d3f267e48fbc9f971b540098f949f930c4464889d313b6260c4ec8c411eea20a441686d10eda2f5c65383ab075a3e5c2728b090c3a126477b43fb81162154285894b07f614fa7ddc6d10fc2274c4ed8bd713063b0c7dd4fc38222013c0404fbb90521db441683a507560eb47dd4fbd9f8620b27ddcfbd10ee381c45b8fba9f8f292441e8a589f8b1ff45274fc394b220f46e34e07859e381a7e0c5e51d1e293a73ec1a10d9639f272dc2cf05da0d2c1a4805d0262396a7dfc4150a393ef641683ab075a20a43b68877116e0e941678fbb1ca60d941764e0786ca381a7ddc15b09ca188a7dcc49d16113ede57d8fb591b608a27d9c19705dd329e1678365194d3ec61678f089f5f227c4bf4fad8aea15427d5c3110fc62c547824f7586223dd275ac4e51d693e7e1b4880f049a0d22733c76f1ccd3e5e1d683ab15f53e565ed84c508c53e2639a89609e9b0e9427343fd87fa28b2778c82d07560eb4408880d0c3a3c841b48497161538d636a8e349c9b125c49ec49b1ded0d164f489e31242160c2c080d7068a130472688be89cf0d840ac83be88cf119c2c043fd9426139c1fe8a51097b2e4452743fd94a23bc4187830906220c1c27384bd07fa3e7c527859b1a6627b44c183ab075a0e8c404833f1e9a371a1fec3ab075a0e8c19f88091bfa34cc4f489e313da24844c18a4f0bca20a41fe8f4d14e90ff62f28951075a0b3c28188bf0b02160c260870107fa034c28e861f0c3a124c49e4dfd8b5637f2778ca131de22942730caab158239841b382cf1a661f8c728c9d311fe0d2c2bd882c97d72b047288ac11cc20d9c6ca8197032a0b3c1768eb115822d0455c8aab07560eb419f89651a661c5424e85a7161221e457d88e1135a17dc7c48beb1efa3af45df87369f13274c3f086ad0d092fae47f8bea9de3139c25e8fab1e022e447c487e3156a3bc447a89ef1f2d3bc65c88f0113122ab47788f9514013bc65c88bc31de22a6a7d5cfab11ea27bc699859b149d3eae1d283ab075a0b3c1b38d951d620bb40cb8a4f0b36179469989e313da24844c18fab1a6627b44c18e539e42187c43e81011ca53eae7c980571eff1794790861d15f62c2442a848b0a1e16025c1cab5190e2e0c4308f7e9f533d2c5458a971f4f166c7d2cc871a653e8e099812b01553e8632986b50ce934d60978f7697d700fc021834f129609f479244e789ce29425e2c2cf06ce2fac5608b5313d2278c47788fd05da0d2c415882d178e03ec01f8d3502622f127cec8a901b52d4e16783671a66203c24e8b5312de03fc084834b05da23bc4804beb859e0d9c5ca8beb13c623f41a5813110592fae16783671a66203c24e8b5310c225bc48080ff069523b616783671a66203c24e88ed12de04140848e0917d602b24b7c5b710b6)))) (q (q (ReplayFast.packedGroup 6 0x1b4c7588f051d2640447858fd8a04b4094816902b0ece20ac52983111316274c4d28b4106822c92815c3110da2262c4ec902d204e31044e98bd716da40bc815882b075a292c76183110c2a3c148088bdb0986116c819c41914a540ae188898b13a62f5c81790271d862db430a84c7204617e481583110da2262c4e98bd71d86263c5478b4115f60d94584872b082e3b9262dc06318b540c63fe8a8aa05f0c4416785c9201a068417780550ff614c42ac8aa2a05b0c444c5902713a62f5c76189d9137a2db436890290ece20ac1d6902d1f8a17dc188898b204e274c5eb8ec316da18548158a4aa05b17243b385e1059e1ff47598a9b1fb217dc73d8365194e0bb44ff80550ace14c2814c5e1205218543fd9023152617dc2fc902b9e0a4042814c7fb1d662a8a813c3ab11a53ace2ac8eb318da1d5e3aa8756a04b1ff4188898b0be617848118767105617ec4e98bd71d86276c45189d9188226f436883bb0c2a3f6473d853d1f562804545816f0ace172432550238ff61ff45585021926a23ca80fc1170ca13ace2e48eb2a03b26e43d0501b8caa22f280cc3911b71405e28182cf00ba035c02550158b9214c2809c1fb03ee09d41584f65859e0d947b2500f88361cac772500d8ff62b1a75dc2cf1f22403480589f193e2403c8098a85074a3aea809c98b13ba219c6e390091491404643b8afb12ea17fc2818b09082a167c28e404582620112807d00b059e2b7454183a506ba1b543f089d317ae23fc7588ca305da0d2c1a48bc71056065c098803f01f609fc018887715f6215447088ad04523af406d500d907e297249ecbdb0986118a29ecca700263ac42fe85fb127a20ac3b7887715f622dc749815f09d214f4055493d904e39ec274893d0f41402e188830915093aee75d835d03d7246448b88ef11fe3ac46ca834b03d60d22804c35d1d71401e53a8977151d401653c900392ee2ab2800c18504513aee542835d1d753ffe34a87d50a7d3ff636e87f69ff70c547a64ff99fde3fd46508ff78b5e1cbc4064ff58b623fce1b58810972b13b46818e6b0c4616c45ca4ff192fe35ec7358ca09fdf0da47f6c731101d348e691880c9fd321f444088e511923ab47f3c2b104a60da44074fcf83f207dc12782b09f6b0eac1d6885d1cf626d41b4877d1f4b1c9c4074f9b862a05641e14f958cbe072434b4f93880612842144f91803628b27c7cd230c493e0e21e845a9e470bbc29281951e4511a6281851c886b10d42344f7f9126214421a808e9ee3015429a4f6f8aba14c27a5c27703f105767e7815c9e4b06247924f0191de0bb200dc01b14a13ad62d985b51cf61b4c7c24beb83423dbc79f48df90f223841b382cf11bd0ff61b388f513de20a4699880f0eda16cc2da8fa483d72f1c4158197026209fc022cafb0ece3ed200dca1317d601141fe801b03d62e441b3882d0bde17b452585ab1a66395e4158e53859e278c47e834904fe0d2c4f488ef006221dc57d88e1115a3dc42838f3b01b6065c7b24b83884e1a2230bcbfd1a6507ae0f58dc6843f0c3c64041eb908607ac30b8ed71496179452c82cf06ce34cc4f488ef13c623f44a885ed07560eb47cb888111523d7c02e806501b60d3c5c1821f1e76216445f8d3587ee14725c1cd33075a01942f683ab10ee22dc4f68983074a3ad2310cbfd05d9185e167830f1f2617941b386171a6627a44f589e311de26a447e8b3d05da3ac45c14617859e0c3c7c988270bda16bc2d586171e962a520f5ce570c4234d44f6898313d223bc1d283ab075a07ac3478e531daf16ac52541eb9a6a27b44c18829059e0d9c4f488ef126225447808ed71efe019417881ed03d6065c7ca851f1e763e5a7bfc3a507560eb47358f729e0316c478046219a6a27b44c189e911de3ac41b382cf11de0bb47bf85b100ca040454a84ed0c413dfe41483a507560eb47298f018b5e16ac73d876d152934d61b38d331c2234d272bc3ab075a0d9c167830f1f26395c4f489e313da23bc47e892113062cf41768eb11052065c0318057152a333c3b68f971cf63bec2d28f7e9caf0b3c1878f9306ce34cc69ac80f0b5e16ac54a873112072efc73d48df967a34d47f4401b97d60d9c1678515003627c42f285ef1b8e237c4818f011f3627a44f188ef11fa0bb472b834a92070c2452448df859e0c3c7c985e51f2111a6285853e803701145f583fd12061794527884308d2237c52c85ed0bde17941dd8367059e3e0c69989e913c623bc47e834b069220ac3b78767006221dc47088ad1f1e036c00d80fb0452065c1784f8f800200fc34782289f0717a47c185ed0bde16542d785b10a6201547c7882a9f6307943d34f8f86ce1dbc57d8f8f101e27a44f688ef13061a3c7b94f8f8e622c2246fc5e91f06209c76e8a5911be34cc4f589bd1f1e1c6478e4f8f8bd23e0c74b8cc49f0b0a9c39887a29d2f1ab43fb48df8c2e16c42d788270bda3e5c73d8e971f6111a62f785e510860d9c167830f1f2629642348f8f13d2278c47788fd05da2cf4758834b0692015c0cb80db115a237c415876f0ece08a2234c30f059e3e4c1b38f851a6627a44f589e311de26a447e82ed167a3ac402b81970bca11a27c2c827059e0c3c7c985ed0b5e185c7a5cf971cf63a4c74bc2a70e6223c44de87a49707015c0cb846892cb2cac6ce804d1705240e7c288290eda) (q (ReplayFast.packedGroup 6 0x119c29d81e90e5e1c6473d85f711bd14ee4a883ab075a2f6c2074467859e0d9c47782ed00ba3ac478285a10b66237c7868f7c88bb0d9c699880f0b421c640f7cf1d149d05ee52c805b02f60c3c18388270bc20d9c16789f714963a5c0f789e913d623bc4de845d0be6293c79985b900aa0bc40f287a709be371c422864683df178469981e78b2a371c42289f082f7016c41383a507560eb452c8367059e18544e18a4b02f627a44778b3d05da01547998a4f0bee17cc7cb887d10ee22c444c845d1d263824397815f03ce07ba22ecdc907ef27dc4228f5683df227c7eb41e783de079c6e8417b874a292c1d585e106ce0b3c30a8d33101e3fbc2ca872f0e320d1407b8e070212041407f88eb11e623f4451834f07ee17ec7cb88db045205ec0c488bd0a7614c429780a713ee01c42288a7d0846003a228c8451b490fde5268d9d1656153c02680812086371a1a2c96f0bee39ea06bc90112b9016e02d856b0aca157c06b882d07ee0c3c1a289fc87ef0b3c1b3879913d223bc525821f068b0fdc4ff41f5815622944b140d786ce0b3c5058a95154a0c3c10f80630a0240e400988f111d623cc45e89e917662564432882d105214fc29083ad07560e9434884c508a23fa202dc82d14b23a8c02d88290eda0b3c1b389e911de26441d583ad15f6240c0d086c70e522fac339405b90521db43b48ccf08ce0c3c1d583ad19fa0d9c3ce872913d2264436381a10ce6195c3ea8ee511de0b3c17889e3124223f44f589bd15f6016c446893b068a035c24c8fd280b7264436381a10ce6196477288ef059e0bc44688afb11023cfc464805b03a2117415387a908ae07d2751c367101e1ca4481c46719fa2fb43cec30f060e3b7c3fb88451db1119e1d583ad06ce0b3c3cc89e913c623bc47e8921167a0bb47588829199e065c3b68afb11b608a41a780fb007e2c2477d88550b4a3a8c233479986ce203c38c872f1a663fbc48183ab075a0b3c70380ff11e223ac5d988fd069e20a43b6879d0f323edc0cb818503e5262e0f58f9113163d3a72bce571a663fbc2da85b31ec540260328e7a97fb2ff43474fb18bf217dc6998fef0b4a169c7b1cb0920553d868138f6c9eab0d9c16788fd0696409c5e381311ec5262e7aa898b14b507b673d8f6503da3ec27a9cf97059e3d8473d4e5191520b3c00e84930a46017477d80db03120d3a0f8c7a103e21e924c5c367059e0c444c589d3173e2f5c47f8d33101e3fbc17590271c0e1cbc38c81971ea60d2c72881311eed3d4e70382cf06ce328446f88d90af63d4a7aac367059e185456e8311168239dc7ba89d3173e2f5c47f8d33101e381c24e8879135a1cdc1fe895d86921bec41543fd93a62e7c6998367101e12745eb83111c0e23fc5a083ad075639ec2fb8f55115d0fde1fe85011052333c3b4876d07ee1a3c02e89e91b2e25727b4c3ab075a0c447ba8e771f563d542d080d49e9f07ac52c882d1e9e3da44148a5b0eda3ac41b3898b13a62e7c699880f1c0e1cbc73d468f9a663fbc80343f79f2e0d9c167868f05e2065c0d090071a6627a44a888bf0a460fdc33250078b6a16cc73d50058b4a169c73d4fb593c624842c04905920a27ba7b4c36711ea27bc4ee882d1052333c699880f1fde262c3b68ad90e5e39ec2d388011569035e06b80d300d135be28483110daa1f844e989d1173e2564699853f105204242d2843d08723ed20f5c1eb1425352e43288e293e305bc32549a3861632020f5c9f1059e3e4481a89a31a962b7c54383a506ba0c240f54d4b859e29646a5856b0aca157c3fe8f6914ee2a244ff835d06123bbc5f0821e9ab7132c27d4d4b94b220dc3fe8f811ab623c45eb8b13122e3bbc6b78a7d0d8e352c4934eef874a40226b7c8371ddd356e7b48837200a17dc2fc8d5b1ade401c281900f12ee294a807ca7d0d8e403a6b7c2cf1ade0d741768055202935be53e8d6f2029356e2fc85f71d6220dc2f082cf169e356c82285031dde0e941ae90091b2a246448b8197117e23fc1a4902710561c0c7db4eef969e3bbc53f504594ea2a4472ac3a516c5356e41b8b4f059e172432384df1caa29dc55083a50556402435d87691ab6246a72ac8371caa3b4a802ca79200a0e945a78b63155d3da616785fd0bf617cc53c83a506ba0c248048919122e23bc47f8d9505da3ac41a590271056065c07d8f689347268c52e5043908a05bc325864f0952133427d50419b3a14cc2e3903f880210a2799c5b90a61268e4d18a589e172a4c28080631e65268e4d1855f1d673c2c52649a3859e3acc4d1503d8d8e352a443c8870bfd268e5298fc50ff61b1c52b87670caa1c5c6a589a313193ace4228eb31f030c1c3fa4f0b8be63f12759c7fb0bc2211430a90271f8a17dc2fc85f314ae1d9c5268eb30aa21fd452580871dba004c0318f811e1540ee3b8882aa073004c2808063061e0b3c4a8889f11de22fc29080a905de329c758841507ee022c7bd50378c96194426784fa9cab172472a50359cd229725b9c41916e524e65638a0912722a4a6a5c1a11a9540be5b88520a04b20a46678769159d27c64f88a12a017182475dc607007127c675d900b059e27c20f5c1eb20113aee75d8a5914ba3e44734902514b540b61a0882aa01f403c815cafb1f2e234a807c1a1059e3ac478282ef161201748078f3f20232c4c45d4f0b95f6) (ReplayFast.packedGroup 6 0x191c32885e107ba34420f2c31103ca2d0452e8a5310760b3c188817b074a0e8c3a587fb104a14f42818363150211762338bd712960bac32d81951dea29fa1b1c83b0e9620942ca86650d5a1f844e98bd705d6065479a868883cb29743cb83ab074a0d8c0f281f186220b3c0d086cb0fc2274c4ec89d1131e2f5c5d982ef00ba146c42b894b118e239c32c865303e1079641d834306c60d941d2845d0bc2079453e900d0ffa31b45e78aad104a140c2fb85951cf611ac2c38fdb12d1079618881e508cf274c73b41e590761d2c41285950ff60d0c1b18365074a0e8c1678b6d17ae2524233853d0a0617dc2c3869103ca2a02348c5f30bee20ec1b1836507560eb4814868f88d62c2a332c83b0e9620946dc82c107d618f43e9453d8b7a20ec53c8a011b7205bc29dc2c107d5119e5eb8b6d00c63c8a22ece7710760d0c1b18365074a0e8c4e98949105211742ca85bd0a222ab43a584668a23140c2c1446787ee29e222ec8250ffa1fec3a58aad158e140c3ba8fd51cf506260c48a5a83cf01340404189874a060c7c88311031217840f38a9914ea20ec6368bcf08ba2d0454783fb103e2df427b864688bb2a64188835b06ca0d8c1a083fb151e1b2c3f089d3134a103e41387fd0ff62a2c54985f71de639ea1fdc83b074a29d418883ad07461fec3fe8a93151620942fb8db905820fac31e87d30d5a1b5c3f08ec91521079e16781e714ba0c442e4853100aa25b20f3c35b0bc2297441d85c9202a192c60088248313060c7c8818903ce292a1fbc83b104a36e416083eb0c7a34420f3c31103060b3c7c881e714ba20ec2e4881d0a62015408e882905da1d8c47a89dd0fc21ab43e587c904ce092627b802883cf0c445a0824914ba17240f342499cee0c445a083a5059e274c4ec8bd718820bb441480550ec640545438acd108e14c429985cb0b8e102436a801308ca1d6c744802883db0b043e741eb8a12150429f83fb098a3e5a0c4c3111d0e06220f3c83b104a1d2c5e7853100f628120f2c46b1cf5062673b835b03ce292c414896906860d8c1b28311059e274c5eb81e503123e5c73d888d1faa144428780691f6621520c4c3110eea13042c2859503d606840c441eb94ba20ec412874b201907964e9898f06b6292c414836306ca0eb40f281eb1cfa0fdc52e41eba04629720f3ce771052269c4b4834106860d8c1b283ab075a1e5c16789d313a2276c5eb89591146079c0f481eb1f2e39ec42e89b51faa1f54288850f10aa065c43d8ea10efa11ac385849d0b0907ae414896906860e941d68775098216242c285110a1e16540f580550a622a643fd8a9283d70d9418882cf0c2a0bbc0cb885503d507a6284853f0b12160c262848f1cf5079e4148365074a0eac1d6861503d207b443b88b702be079c12443f7907620943fe874b1559092677389da83cf01540f341f183a20ac40f941ed93b231047e541eb912a22cc048815f014d07a68188a9883cf14c40f2c5c90b722ada0c4cf2705dd060e0168a1282f7018c648810d962a0bb202dc17f049208a2022c183034d00b60f58f910c2a262c02d8a59021a00b42b585650abe0b3c1b38045061e27f44ff81e70bfa17cc72b4045859e0d9c02281e702f627a44f188ef11fa087c1a5882b13fe04c42f98e5282f70d9c1678d3303e21684475821f13fe17f47b0404582f607940f4402d805a0c1c184830f008a0d9c0c481a10d8e1ca440789e913223c6a0c4c02d060e0c24187804506ce0b3c0f689e913c6254447e83490696409c4158bc702621d9c3b48e5315f615ec28188bf031234d433241ed805a0c24183830f008a34cc7f785b30b6a2c240f685fd0bf640aa0f6c3f7149101161b382cf204e20ac5e3804503421b1c394880f13d2278c4c888ef11fa19cc17883490696062432b8131007e2bf2022c9f7008a292a0f2c367059e2e7c47f8d33101e3fbc7d8834b0e5e03fc4b7404588a23c543fb402d83ca0d9c167802d008a07940f8891511d63bbc0f641f19a6616847aa41ed83ca34cc4e18367101e1c542d082cf043e2cf40ca8f610bfa20ac1fb8a7d1e2a1a12016c02d005e17dc7b641e9922e3bba0f2c367059e18545e381e5008b27a44f188ef11fa2cf475883490696409c4158197008907967d88b52821b296402d8367059e1854413810d0ad615942af81e9061e27f40f3868f1f2e1b4c4f489eb13c6254447789bd11fa3ad47c281e51ebe1cbc80441e9859e0d9c1d2817b03ce2ff41d583ad06ce0b3c7828b3d05da3ac40cb805d200e1a3c5fd840e83cf17ec26184b913fe1b4c009821f2042118a0bdc9fd151217cc369801311da27a44f5889f11de24c44de853c821b016c52c817b06ce11744f488ef13c623f44f589bd13da07a418783ab0c2a27dc0f2872f0e621c640f381ed0bee3e5c73d88db00ca3fac069810c83db18540f4845d13d227ac4de89e311fa0794398872f11de0c3c41381f10bf6119c0f641f187ee371a0f3c5e103cd07961b388ef12a2209c0f88bdb1f2e3ad423385030a761b4c6e88f8503ca3d94584453b89261472233c3ad075621744bc8881059e0d9c47788271d6a3e5c4a885ff0a0222fc29d849308ce148c786866300ba216229dc3671d6a1b4c7c28f5288cf007c72841e9904e0eac1b382cf08ba27a44f589e311de26f447e8f05167a0bb4758819700ba))) (q (ReplayFast.packedGroup 6 0x1a624dacc0f08c510fe21f844115f90e5e1ca83970051262e2818e9892db27a4407496392aa14824aec7630f9524f63d08b5d0fc109ee13d8185044d24e60dd8684924f0dbc18481a111bd245636386550ece19c4481cdcb1203263c4dc48ed86e605541e248df932223bc33987d705d504fe09f8170915f4044338485783761d143a182fd0602207e08e80288f3b0b4445f479986ea1abe39a880e8d231964168894a8ccb1ca432986af0ed220ac41481370cca1a4434a8c2917f2266c4ce8499131e2e7c4dd8b37101e1e84085825519422f6c43e46918ed220a434887690d5e194c39489bb137226445cf8b370ce22034407882b04aa105c08586650efb2c2428d46918ed21abc32987290f421e8c274844f0ce22c4c4f5882b101a203c332851b0216094458446658ed21abc394828104ee2fd44cc87a28b7b0d9c2d082ed16e2147a2ccc323183114f60a0809a8a37130c207c13715f50ff602b82d305d90fde1b7830b11de264417982eb00be015c3eb82d10ce619d43998735081a2c0a1a3c5310a6604845dc43459c762cba0f5c67d0cfe12ca0f4c6cb0fc1035606a81830f2e3e440f483f714b60d9c30a83471cee3dd41fe8f6903d60d121fbca5b0cce1e5c1fb840f068b39dc4e98bd706222e7c6998e07059e0d9c176880f11fe3dd41d68615068a15842b38a89115e0ff46b743459cee274c5cf8d3306ce203c24e8bd70622381c16782ed11fe3dd41d6861513fa15641a288af1ade27fa0f4ca5b01aa103c18880d503d2292a233c5f7180d103e188836707560eb41678ceb13a63dd47d58b9f17ae23fc699880f05da16842d9851912963ddc46f86ff069d0d1e1888b4083d70d9c1d283ab059e185418781eb0ab20d1c4c48eb105da2b2c54f8e7700261b544e983fd173e35bc47643fb8efe1a921fbc30f06ce0eac1d68e771eea274c4ec8b9f17ae3104699880f194e127400986d507ee20a449e83671cee274c5cf8d33101e12747ba8e7a87ef3f2c5854347861e0d9c16788f111d623d45d988fd13de2774699880f093a33ac5658013034232b4366873503ee07ec7f388e511ce236458480ff20020d3a0f5ca9716822a3a0f4cceb13a62e7c5eb8d330b2a0b3c1b38f2705d9062e27a8c4e8313154c26c8c0a81ab060c7c880d514ba0e94167818906b6062c0f5856b0abe07a44fd8a7700c6087c28088f310ca1484204841914fa1d2c371868283d3157c2b5835b0ffa2df43fd81e9068e23ac479886507ee28145008a090a06406a1fbc515061e294c1fb88bd0caa3c2c55143f78faa34021a3c515043e24e45028a010caa06843668b390a0640420f4c8410dc61fcc1eb8bfe831706240c583a503d2371c4208b7d09ee19441ec87f483130e94167818903d615ac2af834713f629dc18780630a020fdc53e81a116e50fde420874b0dc6209431a8db90fa609943424347874621041a3840f10490d1e3fd87fd068e1c545298a4f14ae1b3459643478dc619920f5c84117c60b3c52a87fd0ff6293c52b85030cb61dc469d88bd117e17dc4758969134e3e5c7c08eb11e0a2c242cf846b1dfa0d1c2c341898312062e2b28a4a8313210452590150b9220945e787f1022e1ee432840d583063e440c480d514ba062c52d41e5884a350a0c5c83b06b60e941d682cf062239dc7ba8b4113a627445eb895905d60bb40cb818b1f56018c02e81e514fa28141c88b7d0ac205bc6dc848909ee2a7c3268ca10bc23dfa0f2c311059e0d6c73b89d317ae0bb40c5805d00c60bac0ca89d112b20e943a58ef503ca29fc4fd856114ee140421e8f5b1b2e150a0f2c311059e0d6c73b89d317ae3eac17589d1032a1d2c77a835b0ff62df424482cf05da01747758f7d117a198432e8ace83170d6c18882cf1cee274c5eb82eb032e27444ac8b4103162a3c2ac85670ffa2a7c5028aad07ee07ac414418b874a0d6c18882cf1cee274c5eb82eb032a27641d6874b1dea1ff43fd81e50d0a1a24356818b0ace10945be89fa83172a445458a930ee2062c0f8c5f7105107a62e485cd16fa29d20f2c74b1dea31043fe86850d121ab420481e5124e29fc53c818b002610ec23041e587260e443fd87fd059e0d6c5eb82ed00ae329c5be8e3109122a2c5498ebd1ef9035652e8a5b03ca0e947ba8fab06220b3c73b89d3074607a42ca86390b7a3cac0f88a790a0603543fd894b0b322a020f8c83b07f507a63cb83ab074a3dd40f8883b104a1d2c52941e590760e940f28a750ace17243fe89fb0ff6209438a874b03d1079641d83a303ca103e31c83fb87d60b046dc41e583ca39dc4e9898f107620943fe87fb0e2a07a45258a530ace39bc0d086cb1a9107a618882cf1cee274c5eb89d112b207a45a082eb151e2ab41fb81970ab220a40f58a9e83d30c4473b89d317ae329c4d2898f1eea0b3c1a1834103d20fdc0d086cb0cf2103c17784091ee10fde5478aad0ab20d8e2f98a9e83d30c4473b89d317ae329c16789d112b225244c78f75075a20a40f481a10d9619e4177840900aa39f429a8a9283d32a3c556855903d22a7a0f2c83b07461d2c41285c907f60fda0c4c1831f22062452d81e514ba0b3c188835b02f62d041d28363107629f4502839116fa05bc6dc845d89ee19421b1c81f0e960b3c188835b074a1ff43fd836314f22a04281845c86c720ec3a58b7d09ee) (q (ReplayFast.packedGroup 6 0x42f632990bca247149402a8304a24301f4181511f86de249c4b64e0396da263c701408580120212157c3bf078a09dc1574e039c06147288ec4190b5631f26d9c6c30caa36ca88dc77b10560a0488246af86d21aba88cc98f0ce1445e0058080a22b1b34009831502b20aac276862312fe26044688931137a07ec77b866f1985348e691861ea22715a47fe4d5f8bd214042d58d5f0a7d444620d8d52a21f094c12c83c4a21b127424b8624a217094415751098bde441e1d4882ca20b194c34b4feb86163faa881c71f0caa32b4339835b032a0bf2880c21b043206340e250ff880a113287ec76f0f4d43ee08283bea1f3159c69450f78b4e169458450f58e2a375a879c82d21e304cc2a04d5f9abe256a877c5011aa543b61b990678b6a20427dfc5b31f7d0a8e151906685531cc415487a2a1d71b643f950e9887a142c49650e786e21cc44f250e58e62203c12887a2a1c725645a850e1836a0c0a5f8c3a717e1437e3698c2b80260c5461550dd9906436e5fd8f74a1b30d8440744b98972131c3d050d78da2339a6d9c71719ad3036180804d1b6505ee189817b00c630320a9c1530c3d435612983bc984b1f7c58b867490d321a461250d38e3e19ca868c7331019433e2d2880ca19b160437c882898fb1ca463e4d858e323612865c5a1101943262808d6ca18f3edc1df50918d8a4242862c6b91989430e6db85ab218326e485fcb9f1a6d240627684190f42240433850bd8b5631fa85dc4190b42364a7d9c2d11f6542e62048682a16f1c543e650b5819a033c026809ea16701f429850b1806242be46581cea15b2924855c361148d42a616187ca98ef1b340d08c7712ed429e38b8704a14b219c1de50a3823e31a40058082a1370c0417e811d2135428617e909f870a0e1c014509d86020bf43428687023a12bc84dc26f005142663678ad0a12f052c01c48d384ee234a84ac6e116d531b640688110e5e0dac650450b967625647ff853f0a8a1de43ea850b0a1a31b27ffcb3b12b23ffa073c38101ce048a849c299077200d43c850918e2e324a847c55b0a5d4236258812100513b462878ed0821f164c4028139021e03c2845c2890f9942264a485810a2220b4260812f007e03ec142887711022bec45688591e7e036416a894a9c9f16242c0812f01fe393a843c50315e9421641285350d020c0a841c431087a29342ac854ea1031b7c83fc1d70d4932f63998cbca0fb39d452a507b90860b041f3507986ce0dd41d7890b194141de735861d0c3e13840818b0a9d0b24f47c287a31fb2138c7425075907a0b0c3e950738b722faa5e4c619179141c64158bc71fa609e457d506f804226bc39b506d828e026a835caf1162e32aa834c765147d419e1548b0aa0cb12bc2144e958d723a52831c4290a69418677d87dea0bf1284240505d822603c211dc25f0475416e20c8d52a0b30e3c1e7811705fd415e2f98828a0ab1ffc1dc5053823605ca207c4b9081d413617f8303065207026a4cd49123520561b7881492c32cdc4b0904ca0a302342fe8540a09f1dec34b504d83322c0a825c19b05a20bba61dcc3b0a4141262808dcb80c6372a823c6e90ff141163748b3e8c2f185c59e50438be633f281cc0131dee3df423050358e6a40c61b8880ea05f1eb43264dcb8d9a10645ba8dcaa05714242f98c8ca05302342fa8f06a0471ad421e84191f913fb60098feca043169c40850118bf220b202fc37700be0bca807ce43105140362d08d52a0130fa41f287c510913f9e2848fe69b9706846e587d71671401e20686570ce9400627a87c89fdb10dc2304feb8b562f743ec8c969fd30ea45854fe78be615027edc5090bc615027ebc5ab19b93f5641c87f29fa704ac096882c9f970aac1b78dd09f6f2e7c48b4fb18ece1e8a7d5c59510193e060b386489eff061c0be82ea9efb12dc2774ef39de60c0a7bdc40b160535a620c8d6919293dde2d0881097c720d45f14f758a06168428f4f6d90822f8a757c2ab09da1e9a1b6c36d1d5d3da62d58d329ecb15742994f639186069a7b0c36f077906760ce8f7a97931f8c5e483be9ebf04ec04f4f558dc21fda5eec36f00c616ac7aa45e78bce2f727abc6e906693d5617688ef13d2320a72bc0631cad372e0d086cd1b952c963b38b249ea7076c3554f4f8eea21f279ac7331dca3cc624c880c9e5700fc06c4f2786ea3fb21bdc37b10b62422624c83d18913c8e2d9880c9e2b0c041e383029e17140c7854f0d90b624241bc4f0b80c616f277dc8bd13a13bce1ad89e49c170eb47054eef862605ea418c76d1061040677583bf020a040466c4eeb8216041c66c4ee78eda2e9a5dfc5fb177d3b7e0eb82b705353b662f18d029d930d9c4f24eb590be203a758c5e11b55335636583110342195466a4ea382de0fb274cc2c304353a5e2af8e89908a2f62743c935123939f604b81749cdf195c32c88509caf068479882ee9ca7085c10d8289059139464de87a29b97106459c82ef0faa40ba4aac9550a49365e19987f49adf1da46e84d698faa14826a4c9bd198534d632687e90c9126fe4df82ec9a2310f46904ceb929e187a636c699189f02347504c0f8836104c5814c01917a278a5fec65b1ad52fe62f48daa97eb1cd41b8881497d715642984b73834635225b8c7450e8600a25a9c32b168301f417f4b2f804a008c3b04b159ad2) (ReplayFast.packedGroup 6 0x2ff65688ad724ea1dc45fe5275887a2b42939cac71a762b126cdcd9b158e196c562527195b634ec56a525fa4be2b72937cadf15522b6c6668ac2a4bf2b6454b925f158149b655385e9158149ae58989d90fbe389456c52698cca2aea933c5e9157149962d58ab8a4c719546125261954e2a7c5528cab1545497e2d58d84a4bb296452b8a551b6e294292dc69f032549662d58a7aa4af129c21352558f461e84407880d09d2042c128896ea4a712544b752518282014404f524f89f61924241810ea49b1c5c32a88aea4972b542d08aaea49310f4280845b126a238a923c025004e0e82922c0cf1c5600628bfc84722fd48de35892372209490e0dd8321060949061898bd48ee7072c3b9869688bb211c22e514f8cb6453a91fc72919ad48f616186df043148ee66e851d0a062a6a8eec0291662477291cc1ad22d948de5b087e4a46b1b948d4523385ae22f2918c1d5242148be35186ab0db6076a916c063145948ae36d9229835e2c9a913c55d216548962ae8f6500fa14c42568dbb072e488e0db8304a44321b400a4e718db61a92069c0d31ce13ae618b8eb89ecb01f47b24d8988323622481d03d0e2e240a4e7ca0f15be273c561521f86ce44b4482834aa43b0d9c6ff521b82b20dbc58082aea43314cc4e48080a42f18b4314852e8b7b018c52f85bd150d4856223800ea4270dbc1df52118db61aa2907c4470d554836328860709f5482e14587ce981b3a0433f8c0ca413102465552078f0e00e2902c7d10f9209a41625203976631040fc8463053a137c3e85201918621d2852d0a513dd47fe2248038a3fb00f404851fb8b3634928fcc6d1144547de08f80829efb11847be8464a3eb086410b8265059147ce01484250a5d47c6012811709f619225e6c31b00261f9c5e680a896870c6c0098b42a3df099416351ed899a112a8f5c567232614c28f4c1b50601479e5d08bb4a3cb0c0417f898503d62cc28f1c0190199426e0de909b0d11191600c80cb018a19142b651e18a0233ea7a7c7771e9d477e36f9074a3bb01e417f45878b42161a3e2c7c50f6e09c28edc07b00513ee61b7891913d23d841df8aff1906094c83881051f7147661de8be105d5475e2ad854ea3ab27dc74fc319149104fe328813f0c8d178e2cb84191d3e178a8e9c261047d0d461a8834d05aa0b5c1b58369160547465508325153e1da43328aa910721fd48e885651539474630a88290ffa390a8e7cd3b15453e6e1558f9a976325dc3298bb0a1ef286c06a8a34a00b274c5cf902721ee40148e6c76d03e140161d68fef200a21f463650f7a04e274c5cf8fef105a2f1c2fc887d15f643dc6364239847200e28e5ce4319f93bee32d8efaa3931f0c32551c78ee22a828e2c38106fe00a268bc2fd1a2e0c0a745c6a51d161aa286ac25921a9470e18383011c891e063c08783007147068e08a210d7e2b128e0c6b10d96288a8dfc2591e1946f632986b10ce146ee31485d4a37317142e08028a36f04645a04efb9df62bca8d2c07d2349434e32a90d2a36b09ac0e251b3802e08428d8c30b07f946be136830286db215458482d106d946b638f8c7ea35736ec3af51a9837624e434384af2135469e325864f095213ea8d2cb4106020d148d1c26b234304841cf519f84de09b4182519d80f20c8c17f519b8b56363a817c7ab205d46662a89197809a026a5f9cbf31f41138621d84e108c5465614b81daa327171c2e58028a323332c51c5047865e210c823518f89a61014240518d8dc21a928c5c5970a06416a8a9c14122a51ef632587bd0c9146263298c94a30f045c0b851858e3228fa8c1c6d70d49460642390a8a2ff05bc3274f2b8b0e16040988f2a95eb195457a517d85820fba8bdc14b0c993ade3e587c9058213dc6dc8eb6a2f3026400751778e2a137c3e4469389961a4a049c093001d45d60b38038a2e7059c32551719f2228ba318c63102da347c3e7516f99a228ba8b6c1d5042d45ae2af854ea2bb10648ae51698ee228fa2a3c5fd105a04cc2a35167887a45963b88c28a2c72e7c86c5161924220b44148581050a13044d9515f887a45763598c288bc7178c30e515b980220328acca69034228524e3c9c71425455e1848a12a2ab29bc3948a68a2a701440785069948241a451e4dfd9bfa2a342d08aaaa2a3025c2a8514f9eba3482675c15919d6325a85ec297007141e61b7907881ab0b6406a4c7f8d6631fa016c1e10059395e35990bc96e70c3c72b49158e2e24522dec5030b79277e1dd8bf880370b6400d478f8dea277a3c6c72316e517663c680370f1d17562ea80250bb141e61bb907881ab078406a4c7f8ca631fa480c6c512014476362911c9caf1b3472b45bd859e16f20c1c2d9030521a635e88689e170b3c78550a78caa429a5eec30b17b90db6184836c83cb1d340f24f898d6a3e22688c6b91a21424632a9090a1031e1c840514d8ab24052792c24d1e493cde1478f36a1ff134c87f423b831e08ea29ec0510a792e8e5d187e6a29706fc34451499ee20bba8a3cff51cf545162f2859b0c39450e5b68cdca1fb234c87e5141831a1aa289fc009010144f600580f0a2771b8c5a54b118da62c4289ccb09081d44de1b389bea26b17845e0513380fa44c61938300a25f01f42b9512d86ce203a895c1bb22530c8417e51279b3a01345954b89838e2e22892c8431d21))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4e12186ad074620b42ca83b51ea649ec93592610bd22b0c55c89d515813d4e1d182c1169a3d9c36f8f52a5fb02dc256903f2652149c2a785c3237216e42ca83a308121ab401b8299052a0a4414592f50d563d9c1da92fd252b4b3494a9278a5fb210c0f64f6787461ab437592fd1ece07b40ca9324a65b12b42145329816e4bae256842ea58320e46f752959b364a5295eca99155243bc5705295901a27a44c8867125210e7684f8302816f200440287fd076a4b041ce867f257a4a542118425016e1b8c36c83b9006e003c6cc84fb089a346c994932d0c22159442292eb0fe94cb66ce855b009a154a994c6d91396475c90ec565257102de1d18b8d016d41a65388ad915c22b7490e8a42816f0e7433f83b5252a109495e842325824ca41dc800f1a3600dc27d8d9905160a4414a83a30d5a164c06880e5263600a436d8271016e41a41e483cb0c9a49e2995cf9114da38945375329873a4a541da867f07461ab437286d7171a4ca268dcb311a354ca696083b9006e36641d189cb0b2614ac0688f1518294c961e58270a61f28945678aa3261e282206bd03b14d60b3c1b380d722594a561da839d0cfe4a5437186e7226a4c92993c8110b562a4c6ff8a94a64b4b041dc80371b32164c95f8f15264728b4989c183148d487e167921ea5b72a5c56c931315c14a561ce83b5226a4b041dc80371b320a2c14a867f07461ab42c980d1257e3c54990929525b602de33f86f11816155c2a7853d016e02d410852959b32164c06886ad0dca3056949929913a623fc41591691b3e291c60a9294a5b74a4c83492daa6431ab436b86db263a164c068931ba62e4c6c41587df13a623fc7a292b3263f29b43b38a6ea63b12842018426a0d341a43ef931b94e22b6456e8a43059e1c6490f506993a620ac47f9069256629ac3b48a6ea633454c2c9531794e6060c522531594c6060c51a531395822b4c8618adca62301cc029530f887a3f22986ca6d0e3229ba985ca7714fe344454152c1806a36649605309a5261f844e98bcb11fe20ac97f9169260e3ee45395307859e0d741a553058abe4c0e95b9301030629845368a6b14de430c5335301948228f451c8a3f218628ca97fca81207629fa1cec80507394bf642687cf0dd50e763fe839ca5df45645174bd197a23bda96cc991133a19c494f49cb9396164a8b4d16914790e761e6839d07714a265658ad915c22a9c56991678e3e459a7c1c43d1851272e95f8530873b44d41ce43cd806a4b621cec39d074600dc0198299052a0a2c6cc8593257e14c41e683b5139615942ac86eb1d932d1435549cb9b32164c95f8531139636742b487e90fde37741f7811301e2002c22586ab2591272e06884090d5a1bac37988490d561004214844b0aba377452e89cb1f06491c1f7830725f23b249778a429d93272c7648a41147641ac51f4f8386420bfc180835b032a272c97389e913222f2c33c9288968b100422543cd873a00cc95f853105160a5414c80370a2a0e8c20486ad0aee0ed41e686150aca15649618847094e190c214800b080203c435580f702261bbc5c58b4499ab2654589893513b21f945538f8315a52d166cd92930fbe274c4ec898f173e267c94f8f670ce2095c94a878f0e6629b451f896f1a650f361d184090d5a4bd43e783cd0fd20f2c17f8cd50dbe4a4c3ef89d9188220b44158f67032a084400880170aba49f43b88b45154533567c88a6d14d229cc5388a15145e1c7c66a52fb95b61dc456a52f994da29a4538906b14dd4bde19382fea5eb129c27c41c3838609c2968c6e11ea50e76402839c95cf2b9c52d439d873a050c4d8439d873a4b42979c43d23c14bc641e87cea5d70f4497552bf809e4afa977cd9f243d497e54b8ae1154e140492f52ed80a214f495f80cea5d70f3c32852e9a4de49ec332927ca5cf272c40752e58b2626c6215842f001626c2971c4a7085d4b860878648a5bf0094013839ea57b201495e52d3836209c295ed2bd25b200e41488be925a619fc0c952dd8a92112a96dcadb15aa2aa44348adea5b3052c0a1859310023662969c80125a54b5e1558a7ca5ab213c3fa52d3a57a3664019800d001210a401280f125a344d42c952cd93964b3456652cf846e064a966cadb0e2e2b7a965d1d50fc14b26416882b24f61da493e52c7a5324b165148a71005a290a961c8470f9d4b060a581430b254afe08880f0a57b00d440292bb806e0ee295cc6e30dce3e445318a6b14ce304453752b79f2229ca4b2c96523ad4ad67c88a6b207629b2655cacd19562b7a959c2cf182932ae6558adaa56328f451a8d11147d4abe61d87dea55b196c34b52ab8a022932954ca950a022a92953ca930cb62a42952ca630a022982951c0f1004a109a932d265151d4a866cd8991133a19d494f529b9b364a6a94fcac7153e2b1494ec43d16cd4a6e33a878f147e068451252999c8a1f821e6c3d1079a1f3a94bc32316814a5656d903b15a94a4e56c903b15a54a46947882a9ecf366c415928f184a3d9c56c528f958e1dc456247e79c8e1f9a946c7df15a54a2e56c8d3b15a54a263ef8acaa50f0b1442687cea4f349e456f5285a04a49d64e58ad115ae2b24552927522c94a0e93d927f25032aa42f48ac2a4ff49f43329267a4ce2a7a93ecabb0bd22a8293dcaa50bd22afa93ccaa91586304456a5277954a) (q (ReplayFast.packedGroup 6 0x4e437880351b32109427d884b20124f7c306859318d603ac0a08029001e155c2a8869f0a564e1489a4139806a366420481390db611349f1925b2772497a9f1c035089a18142c981410aae4f869dc8a5aa4b718342ab86458282164a09cc0351b3200cc33f84090de2109c01384a7047e0b1c92d864527921ab40198027047e1bc42c980eb0282003c0c9869f0aae497c3ef89d3173e04e29e4c5e113cd04e64248033004e0b1c09c83eb263f0d6c52e932714a1191637881250d5a18140b393c32012164c0758141001e064c34f85570ae2296c3ef864513a64a949548b9f263e0d6c1f2832327a94c7e52e8dff14ad19163ef89d9137a191497e9317275a4f247a28183263d4f2672293d514da285453787191d091916191864500aa4f2292dc033004e08fc425900927be18342c980eb0282003c92d8556a7bf36ac93d93dda6de1d9c9bd50098c0a40242c953db8b2631ac07581390052003c1f5825d03254dee9bd8cd120d94f663c58038a7af346c00753d5830628b29e9ccd1148d402609c864c841f402410783eaa79f4f3c6d553d180f647aa9e7d27d24f64b243b4937b074a4f3653385e914c53c6678c8a82a797099c1d053c9a55e292a9e3c5e127454f168f5833ca78718147c053c1869204bc06d53bf94ce355453553bd9472355451e42538f4e094c3d04229869e0d2c13e8228a7770dbc52f53b994b2295452b8869149921fe089887ea76f323452a53b581ca003a9d9ca9d0b562a229d8c3e707d60cb46ee53afa40206929d6d2af0212354a96bd2d71441043608687e0a7570cf44c253a98b562aea9d3c32106014e26547938915314e9618989f6a74720a49d0ca550ed229629cfd3690fc1074e0e98192a73b06ac0c9539b94de34cc520539981d6003a9cbc72922594e560db82fca72709544b753919096193409c8170a71f294c9c6c66514b14e2e3328a82a7132a543328a90a4d32ae49348abea70f135c6cc53858362064c130830287b30c0418192df07b60f64328538393d226449ae536d90024db29c0c367069d4dfe2a9937d809a003a9bdca77199629ea9bcc02900eb01d40075377a57e0c0a9bacd9f14594dce535927d26e333f453f536f95462af49a68bc2a6db1ff49b1536b8f0e0aec961536995ce28b29b3d2891b361f7c4e98bcb131e20b4414928f184a19c412b92fb0f1e29b45518acf157a3d6c6bd8e7a9ebf033c4c38f5f01954d963ef8a5aa6bb4d74529536388121ab49b0ca5b26bf1f7c4e9898f14a629749aeca571c6e275a9a9cd0f0dbe498694987df13a627644c7899f253e4d4c794ca7315aa2b6c3b88dc89a1f0cf417f92611a1e274c3ef8a7115962b645148ae1150a290c32a871f18ed343e4c7935f1b8e4d747948adb1456291432a8d0ea6bf29a453692ef0caa19d29aecbd7138d4d6e2c986490272272a9acc55917a54d5e53483a514f94d565118a6b01aa28f24efcac3150e277c55453539b3638dc338535194e60e94543534f8ee23342949ca71150a0e94949534d94da0e94540534b83422912630c5b918c13ca65348acb14fa28ec9838f290fbd4d2690588111b1e36c29a3c82b26874d0c3b48767159d4d165688aa5083a2b5a9a1cad10ee22b5a9a0c6e3085102d640280b49b0b2a5c56c8add154e3614570533f944a3bdc504533d93b24cee4de925ca6732a8c2f48abc9e1f3c3c54f4ad395b22b4c56e8aa715c234dc6968d10a66f051c01c533394ae1c6452c53258e324c163b28fca816b200405a52b58a4e31a2958cd3314b944d67c88a46a0db299c6658a629b9f16fc01440b5a26a02d20e1d335261a203205bca990a022aa205ac1c30cfe02dc2568595074610246e7800b0802108c3fe906d016a1b6437392b5260a4c5c97e931519ba25344a88b3b13d24ac499a80d714d936162808d84a60b4c142a751c7a38e2a8a05ac7fd0cfe12b42ca83a308121ab495a93330de24c942a78557028e0ed495d809b07722fa405a832d05160842992d29310be0f4499293359a66290469b8a3ea667165420486ad0db64cc42ab814721264aec5f486aaa6634b141e89315030643bc519495594e2290c1b38954a56b41a499883b4a0db373c05b800b0ffa070c21184010cfe12b42ca83a308121ab437286d70dc64ad42df83b526624ccc2a785570ac241b2999d29310be0f4452e8d3314594cc678a8b31265f020c19182fca6572a5c5388ad9154e2b4c521850119ba196c1678d4a92ab2a5c5388a29141a290c031830f059e2552992ca9921de2aa295ac5df256a41a608f81210605373e0e180b7264a373c2dc8527074641a495d844d0a9e4b2295dc035257541a62dc852d0cfe0e8c36d83b51e2a4caa6e7c0b7264a14b40e185b90cfe0e8c37286d7256a3c541da4db795b22b845608ad315ba41a46e78db6a5634ac452053299662490a992cc69016d0f4653092a51aa50f3e1e783d10c9d4bf653081831465070e40081c2a52b0d9c1b08a30a4d7014c00752619c8e2734542520b94d22ed453e4f6796620bfa7a9cb310609070e89a81c2878f0a6490541c39ea64bf405b84ad207e4ca4293854f0b8646e42dc8595074610243568429001a070c94a909325a1070e12186e9076a0b0442187f517b20f1c0e14f53816e12b481f93290a4e153c20485c30b724bf48dc8429001a3d4c97a80350771) (ReplayFast.packedGroup 6 0x16549b6867f016a10243568c690de2171429691b90b72078412288491aaa47941dd82bd25620d6c9cd8a7315aa2b7c56187691a1213b42f685ef0fbe27644de87a7204e37329cdc6ad2653217c40852b1841e0f9c19681731c6600d4629844d0aa947968f287df13a62e7c9df8a7315aa2b7c72a8a86a3cb44c4965880123c935563ef93cf13a627649948b9f18823554408939b277a298c9588a34a81b391c3f089d3173e4efc98b51e7a3ce1f7a9fdca7521de29da9dfc811252a28bc6418a5ea77b4ef41b393be9aab2b545548adf1aaa2b0a951d295277628ba943c811101a36c438c8a6f176a2a0a061c7fd0185470e3b38d18a15f1d8c6e450838ec634666e48a4692f3308c34d80310cbe42ba075ccd11461030e9b6867f0d5a200407580c30dae1b9468c8a5b210625e489a8a552106295c3b88425244e1f7c41489d90bc2267c5238b671b922cd45998431232e1552841d08322a729549fd8a56a107296c52a8a570fbe27644cf8b670ee220a42f090829a334db406186e50dae03ac400867f0d5a346498e8427004a470c253802727de17842c991530aae113426d8037250e291c9518f90a7fb34ec52b51c38c02164c95f91530aae10c452d91c30fca27644cf8a551b6f2d9c52b4d19a6da030c36b880108121ab452d8d190fbe274c5b693fd23093466356880126da030c36b86e5084e129c98e80eb1a3236dc52d8a471c8a3ac46e3859301a24c2268cd36d0186109c25380eb1b6e109c98e867f25be34629a7d34f1509502655d8a67269e29ea9b9d36f26f61dc49b9539f8f8e0fb29aad35512eb1dc432d8b67194a20a414084c3026e21dc4ba8c230bfd2d863b88b6118454c7e2b390b2a4ab495494687df15b22a5c55387710cb6432292ac9d316da20a48c2877115aa2a845488fd71575461656d8aa3157a3f5c5494db7908e2d1c2f0860300720aec62592c287b320a441681dda69a1dc49ac40c381d620049b680b50d5a030c1ec897903ba4e4436d931f1b6d346e26c844c83bb077433f84251a36489c04d89e70bc22cd42a84b578fbe2d5c77b49798c0215644e58d9909a6153a0eec4250cfe1ab442589790db646140ee91e5273e36da0eec6010ab207728c2d18523ca296c91392caa30b41cc03e940892f31454356857712f2495430a913492f3489c19e8dab0bc20c04295919887b3030c33f86ad263a109c01283d9230a1b6c4bc9365a5b64c7e52e933d0fbd25e629c85770c2a18042c992bf22a64e9c2ab8431089a12d49b289d313b22e7c4cf934314ba279c41581370bfe25e452c931f16ce1c649efca6b225a28f298fca6d204e21728c2c427004a1ab48c2931f27234b1c98b8f9127fe50044ec8a1514ce1c644de8b10a63f4f24951d31d0b264afc8a9855106020c8c2ba51858de2109c0138025263a1ab43008593257e454c951855700121a7c34e91ff04820a6c14e9185258e4c5c4ec89bd27fe50043b3924f8e321e8a8c2c30107ae0c0a1ecc4a7004a4c7433f86ad25be0f648c286db25b634649b487e123cb27644de925d14b9461698e91351a3336ac2f093770b250f6642586010b26191c2b0939081870f6468c80c29d0b2cc489440c3a7ce030c33f86ad0c2a14542bb92552792109468d8b351662272c0ee924f099619241f182fc87b3346498e867f08121ab452d83d902721f7c4e98b9f13ce17842c992bf263e0c0a1ecd3c90d5a102433f86f1084e129c98e80c30b264afc95191c300121f844ec89bd07b24bf498b933127fe50049ea93210e3216d43b38829142a04dc74243d987b2479419185709ab7015418140c38cfe1ab40618d198db64f820eec6471ab6272a061c0c3084a502c9ef8eb10812077468c918483bb137c27d84cb1396159c0ee87de9a33212c323852b0ace3462061c427094e502c06193dea81729c456c8add1b8e3892061c84b1d62030c8c2d2c7262e4ffca0089d3230a1c645cf8a5f15fe28ba061c6470c9a15c405e80c30601502683986010ab2501e8c3864aa80b4d0c414540394161c64504540194de060c52053ff94da060c51f53f18bc2164a028c051001d46167239295030627948c28a40a7b724d44e041dd93b226f4620933f03ba1d9c41587a10e324d420eeca271dee282a09cd2fd262e4cc47c885ab14cd03ae400936d0cfe02d420486ad006a00cc6cc864502721b5c372844d171e4fc421281dd01d64f6c52d87df13b231045238f9116624a5c98793fd94aa4fee3b893f994a24fde9f18828a7b71814423816727864f6c32587c71662159c19d83ec81d700cc9b681390dca1b5c40080351b321ab433f93f10f2a03ac2c9860525ea4a1c42687cf04ce345c89a40eb8066077406880eb001e064c8e98d17182a4fd66e38a46a7e7364453153f1806a36640198427004e08fc0ee8193001e03ac2c985e127df20a49f6ca5527d71dc452b53e994e6299c2d58a60a787211c804535994d60e9453f4139900200d46cc864526da04e436d844d24b72e3c9f046458292191209cc801006a366405a936d0272109433f86f124b64f0c306859318d603ac0a08029001e155c9ac869f10924f6c1308192a78719fc35693c327cf279c9f2ca5127c717a452653c3806a109427d85150aee18549e18b3524ab4b1c98b89d313b22e7c4de93d514da29bc3b3871924a9496e9b680b51002))) (q (ReplayFast.packedGroup 6 0x1f7c4e989d9131e310499f92a114423bdc502434d8ffa10241a693c3094e1f123f3d1c90c911f16377859301c200a415f86ad0ffa4f0c42383ed09be0c1c5b08cd526b91bee2c980d10ffa201408784090d5a417495f80f113624d8c839802323d64d4a1a6c6ad24c10776941840324ea002c2009411016a4a0c005800d080649d440088050cfe108436b86e50ffa164c068810f0d5a15dc0ee803301c2090c0148a5d14b61f9c3e2835b0fbe274c5cf88ff101e291c6e3834d1b921bec52b47c584e21f149af47e78d5a18549b18b31182a4a644ec899f26aa295a0eec0d10d5a417495f936306064a4c3f38e4713b24c244cf934d03ba4d6420e90f714c550462ab854f0c8a503e2b0809aa6c7211c1f5935f8f8e193293ac7fd26c649d2776d35f1dd94d8e400940f10024d8aa07c5e10dae4fbaa06c2bb0071502ea008ccf27fd4fce38b93f18caa1d9c48053a99466068450c4eed9dda2b62877ca951cee43bc552516795322a248b38a90a74f1c7c72b5383899e13743e7534b953e2b246088ab8a59f2b3c9678aa2a683178436e93eea61f181401c52a1a4c6275c38f92a096a72d4c0ec8038a5b708cc0c952cf95ae304455e4b1d8e322c746ff52a1a69628aa5a3c847168d39de73b8a94a5232694383528586de37fa6b6c7711ad94a0e40280c2a1d32b3c5048a2521d24c3a92ac37d252d030618180c105f92d865708ad515522b6c3ef865b16c146162d58a92998f331c3c74f53a2362c2a630c76714b12d4e9678038930f4b6c93c92550fbe49ec4e98b6d173e37fc8c240c38ffa030a215d3572521030e26a80c3016a10ac6308b530dc2261c89a4b839f224ffca008a69142a28bc52f87671205261e7c98429004a12b401386dd0dc210243568b830fd21fbc4c38f5310024f242c9810f01e20fb401982c697072e0c98c92758bc238ca22fc01308bd38ce40089e6970714c440092cd00ee24541928a5d13ce17844e5810f00660b1c1f2835b2706203a48ac9e724f62e0c55c8a1f14f6245455e4b83a4f617a454f8a1b14ee24545514b5398c2030c21584d517061ba45a991349c534fcc5364b53a6821ba420486ad16a6210c19287f50a5615a42ad82ff06020d6c0ca880114ba4a844f48d9b14a619d46568995126a4c3a5a9c4ad004a3e4c96f8b530a561fbc17f4b5396a614c403b8e3326321834305844d1c5138ce400937297073184061842b09aa02d420486ad1f2610a401284ad1c66491c5c192750ab649fe40091d0a4eb1bb419786ad0a6220048e8940b263218343058039089a0adc2a980af07c9474693c927524fe4a125c1c6ad109e47442ad92831705474637686ad0a621fd4199940b1f864fc45c14e339f2610a401284ad0dda10241948f5323a214ac3f48569274e082c1f68e331bba164a8e8c6ad0a6242cc400940f24f249d48e889e724fa17a43328ab89ea74b7c42782ff0a561fd2630c0c30856135463085651ea61b747c98429094e20049e4935aa64b060c51d4f53818610ac2b28f3309aa318420486ad1ea61ba49a08841004a129c32888010fea0c1c05d813f064a29749ae92b9932e23d44e38a469ea7030c215856509aa318420486ad1f2610a437684a726b64c942f08b83108a0cbc3fa4b83900220b49ab935126b2199493a442b885613563fe80c30db21b8c33f8b83084a135429693a9243a0c947a9521d900243fe5238591a686372226acb8301861b6437184d521fe200490e853125721644a05807b1aaa4c62a05cfc3281a164a992c60126b54ae690e85310db21b8c95c884508a23f0c6aa92e18b26191c2658d98a1ff135406186e70db21b8c356880114ba4f5487f521d8db2156c90e50ff942a29ac5378a2f14be4c945364591a1fe16448eb44d597061094061867f09aa0c9459882fc89ab2e0c061867f09aa2004a0586d90a6242cc03f92e1281f4c64a06c60d0c16465c2268552a5c31b8c21293cf0db24b849de53cf89f600d426789caa5c314c403b8eb125c11356061867f0dc61b645c190ff1002366401a84d50996475c9e7940b8a561fbc18053cf8a6242cc03f81710c924ef69a1937a9707030c33f80b5170620049d48027004a4c7463486e70dc619fc9e7832505fa0c049de87e9281601bc05e83ed058e0a1c1448193001d4ef69de93c926334c642a853bd80324ef4a05c083009e4f242c953cf804a4b7c4ef8303009e3ac42c953bd864a30dc1f090b50c8a033293bc56b1d1140968129276a7531b8c9cdc6e726454e165628a2314fe25dc51e536d93721e8a958cdf1152147969d98aa89cef2b7c2d58abe9be34ea456a49df86060bf419580828187030c4ef85c318d135562f0940493bf030c256936d0cfe355436b86db18d214b42dc89df14e237c45998f909be32004a0549dfa6da355436b80c318d216e429686db256a12b42ca867f016a102435689df16663e4450a8a6714de28bc73b84ed1a1227642f085e91882298c6f8845a93bf1b5c36d85950d5a50342dc91b90db6165435689df0606099c130858b0aa2153c34f869d08920a6c9c2800f013200e24efc9df0fbe274c5cf8cf51a2d355606184ad26da19fc3568d550dca31a42968a5b0b7247945999134a3cb16548f28f910fbe29cc4e98b9f277d47962ca830306020d6c18387e113a62e7c4088a5c9aab296c06192b5095a) (q (ReplayFast.packedGroup 6 0x44bc29a4955837a0e7248ac87d11ca0ac243dc77b0d2917663b88d6a8b1b10dc750458b832e0b440e4887a8a77101c00744d592ea40ea1e8c56102de1f9a1e7d03b14ad0d3623c800e83bb13d41e7413989ea00e2061c409027212b40ee80b501861b6436e86e10b1640fc214852d0b72475c0068801100a0d3489c832513090d36400891481871ff405a81dd027210243568801100a16340619361001612b42ca84090d5a19fc36b86db08460d349988d8520d20f44598932f16650d36200854f0aae1b5c21186db0cfe12b42ca86ad069a135483485610bbd135621186db0cfe100425690a3181a2ccc19e434da58a4c5ca008d4527fd02d62ec8139095a10bc3fe80b4818317a454440b5816a04e425685d9069a201426a8401001619fc0ee80c11002255429d939b1662277a4aac5bf20d2474229dc59514ba4a1c9a189e9133a4f4c83940c1a2d6153c2ef87ef023e0484182880123a102d63fe880509aa1004005867f0bb2077409c8595016a1ab4400853b0de203049dc8ad28183153c0609365095a16542df86390c6e00a415e83eb06b6297440889e91886296a29dc8010bb2201426a867f03ba04e405a86ad0dca10242ca853b130e003425689cb0b7e00a44aa835b166226c44f48bcb0fbe4caa4aac2c1108e0fac138863d04860a4c0f6453b895a002c200854f0182165420489cb0b7e18dc31a85610a7600a40f6835b16621d8c4158955148a29cc06a8a2a92ab204442f8954939712b489a90690bbd14ee2df86390c6e14ec01440c1939603047944b6195b64d4481d49cb93d22f2c3ef928d14e24d3c56c40c18b2a4efc67a90690606030404149b190224af21e8c3d12579261e95e929307a30f448f393fa8f8b13b454646458bd2279a2ecc645027216e42e181dd095a102435687c50bb240fc8eb927e8f8b191409c85b90a4e077425686e30dd240fc8eb8801100a4dcc6bf91348df7194c61146458272149c0ee84ad0c8a176481f854e8c8b04e42dc85c30b2a102435685d9100220149448b610fbe274c4ec8b9f133e203494f87330e3e4ce49b345d988464a0a077c0ef001d162e36c842e869b1b8c217420f9546333c55241dd8b1604e605a9283001600342018401027220043fe820f0b2620140ee86fb0f8a0d344d88035006619143c88b8f22ce1b84a0292e924cd0d362008403001619fc36c842123a217641a68bdb006619145c792791a1e164493d927d14da299c8618a608f8b20142c9810f1a6a129c27d92e3006a19fc373834d26451bee0ee8403001a2014005810f08021024356842323ae107c37d8dd70f8921fe07892bf20ba008c82647c58dda1f1401a80330f224b423e2c59301e24afc82e89cb0fd21fbc43f8b828df715949e7864883bb100c00688050b26002c087840108121b8c3748987136210bc97180e10c8a009c5c781c124b6077496f89df2269077635686e30dd21b7442187c5064a0c044ef805506b6297452986fb198e2a8c55e85e903b91f1692383e90fde1f1283dd07b1489496e4209008930f1b74201800d100a164c005810f0802475c20f925b130e4dca92fc5692165261e37486e3108636944c38fc30a621fbc43f83e907da099c014525b8aca1f9a776d2cd1dda2b7a8e8c6d90dce4c0a8e4cd9b25b1461619282fca2cf4b4437651399f224c549ff9401199a299a87bc4dd0f212e0e17f8b82a1df180c987507b953228ac5668ac316e6283a839d30b1501412676b8a509ddb2b6c54c8acd27e22b0a764d1851579375e37091d09a1f100400692d12809083e400820f2791335666a89d7147d33564eb8ee5144932ae5128aa3147e2a4c8248a08982b0aec1f5498796620c9483d884983820bf23e2cbd914ba3e445368a6b14ce29a49d38a608df7459c549420f827220049a041dd8a0214844a68959276d04e694180b524ea077420187fd0df6164c40088050016043c20084090272083c2ab854f0c8a1f144d8420f8d5a1bcc96688491dda49b493d87df13a64f744c78b9f041e375c65541398df6100c3fe8801100a164c005810f08021024356867f0846108409c85570c8a0d349c886db26c904e642486ad24be43bc9ee8bdb02721b6c107835b130d2f6e598834d06060bf4070832301051bee40086fb0d5a10243fe8a5b0fbe274c4c7935d19551bee201800d100220142c9800b0802108c37d8bdb006a00cc3c8922e97b71b6c3fe867f01a21ab42bb80f1069a03dc60a85390c2a4c5c97e92c5263650049ff87df0ece1c644e989d9173e26f46ff8d370f461e8441485b304a22f6c09b85ff161225ca60ac7fd0db64c5c20486ad26624b1c99092fd13a627642d98b9f137a502ca0093ff104e1c646ff87a30f42234c12891388df71bec322925a8df74f842ab940f0a9d0776941927503ba1ff440084090d5a1bec9b047c58aba026a3d7cadb15022af45048a3f1b624d3471346fb8806200440285930802002c33f86d70dca44d41a68645171e454a1a6d05d26ed077693a92830016100c08787fd03ba164c068800d1002201420080b50df600d40198645171e0d3436f87c5182a4b8c32687af03b63b2260ac7e7001a10242958567182a4eac1cd4cc98caa332260ac6ad1a1d1f163f3859301a2102435693c326c6137c25392e31662159c3e28a7115c22b645658a2914861c7c06a921e8f8b) (ReplayFast.packedGroup 6 0x3c0e0b692e89d973284742cee3246621426b5c14b1e0533d616788bc8c630aec3c18630997f1d4c1c88824876347141d883ea9967263c5eb8ecb129532c6004808292130c840db8210816b1ff405a489985c24aba436ca67059e28e205ac0b510024a2c40080b501ae49cc05a880124e21ab406b80b5100220146cd8899159e29ac38f87df13a6263c5cf8cbd10da32b4896836b1211226605a880127f921de08282ae90db1cd466b8255101d1f0e2ca91b9048a10f43298c07105220b4705877b0f8621dc4ad897d113239ac30f808f02ae39ea3e1c98f173e32f4377470d997a1f547df46ef8d5e451a28dc2c30642211c59883e688fb13dc23e44c38f1a2bdc3cc40b5816a296a174c5250a3a019465940b581ae1bbc0f086ad0aee20046cd80b5158a4a3c1748ac6816b200406b8d9b0dde07843568577016a2b5456d92fb05d31f7c4e989d9134a267c6528b6720760a04261851b086e04dc440893b119232a40c281ce816b0ba440080d70dde02d465f4471870a4e5205acd9b0bc21ab44e9898f173e02d423887150f6e1eec3dc880f101a0d6c2ca870d0ec212942c988050a6a4afc0a19009276221b2386c9d3173e1c54407870d196220143e14cb1900a28fc1b38a6c8e1b2014658447193a62e7c3568577100a1c34238871f0f8749b49ef447193a62e7c28a86ad159e29b451f86af08e20b0c540929325891c364e98b9f131e1ab452b871f22060c84436447193b2267c4e98b9f0d5a2b3c5368a3f1e62446c23889d3173e34cc2ca82cf06ce3cc447f8bd70a2a1ab430a870d258a25bc3e18a811c0e03fc1838313069628241d18ea29963009c4e98b9f036e295c38f8e8510db4fd452390d925fd1c364ec899f13a62e7c28a85e10c2a4b1454088472586191c3b1855918462a8a238d30b0bda17bc94c42e99002035c6cd86ad0aee0ba4562928f158e2b3454787df13a627645cf89a5133e32945b3841d20760a042618437026e146c44388db127616ac65c88110e4e1c946b584710e190ba606b88011b361bbc3568577100a1f7c4e989d905d2263c4cf8ad515b62a645399189194a2d9c81d8c47083232c43918f7c85d3366c0f0879713a6276493e898f16da2e7c62082e91b36274c4c7927d083627644cf8b9f05b221b497e930b0bda17bc7fa919b19722b3c39a8f5290db18544e9898f24fa366c6238c95032a095c67a42e985d2448c2d58a3f192a1e64436530b957649b455e51238e3e32527bec28102fa130c3be8f7d1f2d33d616c8d9b03c2274c67a912324fb2a449368a92a247274c4c78c950b6a274c4c7841b13b2267c47f871f10162b3c5368ca110ea49f488d8b3911b2230c02d81a505aa0d2267acb9f16da363c67a934915260c8420c91229efb3cec9d6486d8e3e1ccc4058a93083216d40bd8b0910da251400a8f7c85d3263c5b68b9f1b1e20445498a3f167210641748524a6131e6465053038ca6295297ec9d3173e298453393e914d6395c408873313a62db45308a6714d610649498525020e46fa974c84717154b8e42392d917154aae9558a4aa5b3059c31e878125854b4e196816f07dd4b465358bb514fd4b1e42381671715462656a918915314b163298aff061a320c39987e112de276487d899f104e04dc1d386951846130c44352bd836e09c27f4c3a71fd111063bc84410d294ade7c48af720691bbe06b86eea54308d496952999c222c2a949c9d313b22e7c798899f206a446c941528d9f2229a2944c36b1cf53fce2da8ff285070a0c4158277050207ca23ec73d018611f2941c5ed0bde2bec58485b106e62042882c1cb0ef6441293fc49d0ce111f639e847d0b7612ca87dc9dd10ce274c5cf837321f62042798cb9f131e1ccc79891bca4fb194c4e9898f083627644cf911b173e2db441381370d2a130c93e8886a1a3126c406506786ee419a685c5af21a102d635684091a1602d27f4d0ed1fd149f62fe8afb161249d62da8eeb1021106e20d87330ce1242642d8909194220a441687751e9e39ec1d48378a4db274c4ec898f173e267c869878f1b1e32b45b3911b2076095424c810b0ef944be4c78b9f2205426e1c188248e1b09ec3864bcd8342434a06bca5b0ffa201440086ad01ae291c3ef912f14b9035e3728805100235143568bcd01ad1356013909a81af1ff440288010d5a15dc06b8ad515b6291451592b70622185426a4317862e0c644f9526194d61dc453651e780ee14d2075c0eb145d3ae652c8a131d7229228eeca4714aa47466e383cea2cf16d42d98ca090af06ec42b8688a27312e426189bb133a2d9a897d34313a627645cf89a5137a50149a38a5714b22954999865b1bfe12e46b550739e32372282ed33314b9375e21d8b66971f01fc5c7494790ba251c6eb4fa586ce0b3c1a44f4b86220c6c4fa4efd83963d2a6ebc46108c6124c2774dcf82aa2c2a6c2c5b9263d35ae1b4836b06823bf473d4bcd8fbe274c4ec899f148e284c52a8a570ee22d9c652903b083a10ec21b83ad149a3a8416b89c50a0e010c0238a4b179a3d944fb4d458cf602d226ac7e113b2267c26a40d7a532274c5e58b9f148e28b452b80d701aa284a687c35b1d6930561d88038981b1da452a4bdb934a1c125c7d1b90a692e0e2ca932895a70c8c8ee49cb8b76373a4d8c56122fd261e1d88c14930b0dd47d249758a5e)))) (q (q (ReplayFast.packedGroup 6 0x4445a4832f0662266452893751d0e41ec2d587e88df7140432988bb1626106435986fb249219c43b19176969303c45a4411181e22d2a027c04f0222020a836c34b117e04c42808886a05b20045364ecb8d663b2a5eec2cf17b92fee5fd8feaa04729ac56a8abb14fe4d6450392d11f6e139a4b5c41912d533e65268cf914a53e3625884a90fa534061b38d008fd33e4453486b30fd13a1e7c88a609b6f1d8c9fc4d4b8d822882078c7fd01e1331e51d8717147d2ff653e8a6914762a3c55c8a05139f0e947c649999f2229aa4b5cd4b0a391fa63298f9122e2298450a92ef14ce27e420c8b730fb2364a377d3cf26b503c60788a548b230c3c4fb442b95be0aac5618a0f139e3a1c4b540f181e202d46db86e708564c8a14ac29503bd13563b48ac8869b29cc54c83459586283c5438a4526a23e32087d34f149903c605a8bfd068a35147fd8b8f0dce10ac2c891e70a5e1fbc3f484d500520d342c9810f01e20e7c01a82fd09fa07aa1a6c4a50d1206d41a6410f821e164c078803302860b1c1f645918d5a02d41a286e708562ff46a28ffb100246e40de84d50d120c9438a93bd23ae29642188a570b2234844cc9330868b02d4663832917fa10ac35688010eb2030c7fd86ef0ab6423c3fa85c123720d1442746ef9b364d2c967927926861bbc8044ffb8b7215942974bfd94ba2ff440080b51b6e1b9c21586ad1a234d0c6888e9722d610c452c8a570e3234844ce89bb1b924cc2688ca5914ae292c8618a50936b26d434a4bfd94ba200421586ad0aee2ff46888a469f57132c24f84fa9a234d0c52c861526663eac6888a5697fb2ff49a192cf0e3241b45288d1121862a227d5caa3105220ac81391391ebf0eb44434d118cb634444cd8b9f134a37fc816870697fb2a94954927b17f936de6db8a5c84cf099413383029b6f294c215938c998f10ac3764c7795922b1c55c8ccd153d10ae400842a9853291c5268a4918662942611c07d065615a47af448b9246238a080c43d1b8e194c4fb9023125e24b449b8a49131e2db459d895910ce273495b8cbd0202151c2454c03864a2cc43c74af790821ba400c833102de15ac066864f216a051c9cf47b7834222f44c68b388f1f106417f82fd00aa0654601448b8ca64414245843b1615122e34a8779161510ae05a86e90dc61ab46cd842b0fd2210c3db88410186122c5358a23158a2aec5678ad514fe1c7c1b08c7721b2331c51e89ef0832219c5488ffb15da281a245c0b50856210c794842b0f6e030c05a884110861fa437186ad091614bc2ca878e8f870564056478f8f1e1ee69b7877126f51e3e8eb8431269227a44ce8db6885729542158a5c8ddf308c897899a88571ab405a86e30dd210ac3c78a530f722bdc5368aa3157a17a460387c31f22497c55185e9087a289450490e90a16105c4f186ef17852bde35680b508561b8c3c78a530f721dc49bd87710d5a02d437186e908561e3c52987b920da1dc47c88325225e266c37d8a4c8f73475c2188a570e3e1dc45b38c29133610245cf8fab211d1e3e21580b50dc61ab43c78ac515762b3c5488ad50e3e10648cd8af713ad122e05a86e32572366c37487970d5a1ee47c1848b14da36c455e934d1d953e0e563935720751e3e52e80b50dc6294c35680b50dc61ba421587b91496366c3cb8a570917106438f87710f1e45744c68995162610c421d843716762c6c49a89eb0a9e329458f87071972158c0c28a1f14ce122c50147b98f72366c7c18a9f251e499c8644f8388323e0c5518abd25f633e62f48cf89f071c7c3b891c91f0627a48f2880c8f732a345449353199510ae05a842b0b721594323852f0f72030a215d29b016a1b8c356842b14d62b145678a9115aa29fc20c8361198d10ae94d842aa57329d45309165a6a63342215c0b50dc61ab495c916b0862292c52e842b14ae106438f9164a5734d7c526529ba6c202d437192e10dd21ab4526855f1d2e1fd41838a5d14a6292c95c84192535122e77b8e850916250c27753638016026a9b0c0b50dc64b843569360a5c316e42b284510a623a242978fc325c14d8652a935f9b364fac52e8c231336263c9ae903314954d563b88aa2a6a71dc4549534f933a308a9a0c26504d60faa1a2c34527294cfe27b8b30a67306f4344533194d629bc536876514de28546738a5ea65f135c241532b957a0564504532184d6044c0144c97949628b464b89f6a4ff126493f531b95060d74520453b89b6135c29d426384c608fa98aca6b14de298c4348a6c90af0c8442b49e18cb627828aad20b101a20448aa872906c22a0a7b3c3211ecd4c3e15e83e4a61729bc86c8a829d97194c2d5881113d2264420d89e311fa254420c8b391cae147429287350fb214141a5834901f605fc76552ff8622262297eca89153a466c55452fb9d922b6a962cac5151e3f9454f52bf94d6298c9528c8ca53329f486c8a68a5274d249f492651d921c7c86c8a75233629ea945c16d0c9949f694a880e971f008c5c752738c3e48ca938caa923ca29dc5da8a62a4db0254007523394f62ed4533519f8e56328482582ef1dc619bc29042e98e560ba28c4c28f0322077a72dcbc71cb5451e03d8f3281af467c8dc40b5816a035c3755123822e046417f510393f227ec5da8a0ea0132a943328aa89efb010c0344f53907a20941f78169179d) (q (ReplayFast.packedGroup 6 0x40266c88a56985b14046164fe5804a008c3af4f99804606f459449198dce24627c7d09f21420bfc0de807900513d7634480c30d093d663718432980716c42d782a2902b3e3c40a415782ae187a23ec47d14aa1ff43184783a0122a7a318d38f14b911f652a8a4b01d6180c19288450c0a17846018039239e0aec3c1863107de2cc423e8df8980703ac30187fd0c0a17846014ecb96620fba601cc030ca6294a601c50114ba294c01c82bb1fca1064359895b180643244c7802509ee1d8c9ae8eb19a3e4b0a6fdc56b216937d66e388329be74e2c53e4dd9837641cc699c21b042e0a240ef4c019d6203aa5dbc1591eb1113e86c92591019087e10f8a550cb63c7210fd147089e18142f08d3314d64dc410f87fd15a9087e4228a911542140453582cf117a23ac471886506ce37cc6008a0700c62edc10f82ed0832288c1838dd9158937ce5358367059e22f44f18ad1225a20a440890671e4e20b424e876d1cf537c63748f5c9a67451c2f08d3314c2298c16c843d26ea4782699d1470bc2292c16792f314993006088816f066215ac374801921691ee61978dfb208d113e8a38c010ffa1ee45508a91157629ac3ea85e11be22b547cc8d3313d225446178fd7089e14fa3dcc65b205a194c3dc8df30bc245943dc86531d9637ce3fe85e105b237cc3718df51f2137ce5669265258a0d9c6f94df590860cbc1618e1d0c22052c6fa51778fa236be6d787ca980330048a3516597da2a92600c5e118024a9495f895b1b3e252a600c7fd149629345288a5d0a0230028aec30b13ed340641a86e91a01451e0758a5aa26f019428f50898a0642224ccc36f1331258635a896090e71ddc4394c6d9fde31b25a1c6d51685447630a801aa1470e348ce509d864e48922c3c5030b0d4236396919ea0bf0c2c90d4dfb908e37ea2f1c5010bc52fce35a8bf295ef2bdc088502382824bb27f6c11f23e13fae358911a8cbf1b047f6402d85b200b20e6c65f039918c631986309f67003491547738cb61dca7a6c6c3247d3ade4238eb69e870b3c89b4f3b8ace451a484c2bd1211162e32f858a9e530b3c9c04f09896246aa780c3111f6532fe41e8cbe9bef170c2974dd189b24b72688c52d2145100e201905e995309bc8464c01859e16ac6008d32839b1dac0e6869697bb00fc11440eb8ffa03aa58ec4a50eb9240653d87af15011f6e198856e8f5f1c5c48046fb9e861f4a112cb4d0f95043e1768cf511d504065258a2d14a23c244fb40eb81e2043c075855f17361fc4420921c81d703ac080832f064a44d20e1cbb51f6e3d32080c80123b903ae52e8a550202043c07881c310020894075450587be086a112c7f310861fdc2b18017044a34441a2c6c10d72289a112d0730376086c10b82b703bd070e4008f291002070ca048abc8387291c0788101021e1fdc2b1801701d6200411285ab068a29fc9ac8a0720464b441b08159062a27bc511886703850d1640091d0844b2984548916514e9070e1e081bb1bed03ae52e80f10fe603ac421880126860eec52593010386299c55d886d157e2af41b386b90e32196c6ff8b1d005a37444f482250446088415688bf1e76239a0e1c5ab03864cec4f540eb821e03c43fb85630aee1f6c40080eb068a29ca075cbdd01d6299c37d8a0281d716ac9df89e913d6278c4f689ef12a226a44c188671e420f643d785ef0cb61dc4075850514be3fac4fc4505905633d41d5850515f624ec79d822519511f6e5308a9114ea20048b2410f81e2043c3ed8f0120f721145c94f01949a3c047655073836a4272780c0f1021e2d2c3ed4e29895a1a0a3edc10f020238a452e8801149a291c52a8a4b26ea28b428080f1022221141b389f714ae196c3ed88f5043e38b45094e29949a38a4765ca512742332a714c80114aa3b2c7148a669d9704040878e559f22210c716410f821e29724aec56b1eb9043e523810118523c040879073020230a47808e55021f03c44208801220a291c5248919149a41ec280810f14a924660dd83292139043e4e689191d96295c3eb8a130ee21b040874919874a0d8448c89e9077a4364415829d0e2a2572882c56b06561fe2780cf0121d3291c8398e5594aa395452c507ba2ca2a42780cc2901e23c027aec3330ff13c0642087f10ad629249ba8a47252a292c5168f5d13ed1ee640087b89d9722fc32d8a569d2306d45934d0186661fca37dc86d252a29ec7ae8a38820329740808a54822321142b58e9082034e3c08880f110823b2c1838a4b02020c9419783311736294c9ba86fb20f6194c7808a351a02286a080c111108203c4080855f0fe1430e09d8170a0f74a945178a151f07372c4fc46fb954228f45118a070a02372a080ca4714aa294c0888ecb149a194c525884101e21404080832b26ea1bea080c501108203c478093750652284c35981009b970c3c6e54dfb8586086410d818d236a07141f7826d1bf53c063298f009ebb0e944cc4f018a021bee7ae86fa9d9704440788e8790821fca5eeca6b15222aec53f8a3d17ba281a5a4ca8f163e2a4a088c111169249a45614b499692044456a8a91158a4ac45688b61a23a1f546c34b4994ba4e3c088ca55022229424ccc30b00c622ee7808fb8822304444008b611f064ae42d588bb133246b4536499986c20e9476548bba35a2a023f4c04f05fe0c0496f93208223) (ReplayFast.packedGroup 6 0x28b44fb8a491fbe291aa21c55b28853d06a22943d0dce1b843568837288e36ec84784090ff629649a18a51289613b44dd893113ce17847a091d6a88f156ca23854f289b1784734544ba33a3312a24c595211d511e013903f1032423a9cad395005106262ad8188a88b156c76987f526ca1b9c37083292887346ca21818983122caaa21c55b287e510601a81491816475aa1fd197013614c400585d1085150f637488351da5346e2999219009a002c5958d1b0aa52bb62b48aeca87715949a95439906a508437d88250fe6099410483d7058950de006859d831a3a2a21dc1a10d8e1ca446f4437886e10ec57e41578b3a055a6fecdfd156e2b0c2cb8a9899d728ec5568ab90a06165c67554358d92421a8b1c69105a21cdc331894a91770dbc45d5071884e112c2958bea98d7164c63580e5007207640074dcf89a6120a0aac361074a458c48b83bd077e41c40aa8b08853f0ef41df829f1b9d50ce10c8217057a0712a18c665156524264848028a85f140c2808a9aa85b075c15b8218a85707f435454299662488c0145427828e0ee2a12c31305a6015c17742dd931e434c0cd878d173e19546c78cad24fe0b741bb894b10ea3b444b75423864a38ea8dbc07f065615a48db80cea84340b401b828d1d821f22816c4d12059507e2a880970071507617f90a100fe09b4014541b948e44b4516541994e23d0c521470b8c1615249624227844e1c2aa0bc1bd0d09057636d893881f3049c07c815ca82b1c943938874a827285c18d89fa9e471cbc7915411834e0bcaa07c6e119b5502e3a787cca2cf1b5c3514fef81b605fc1a74c6d9fde459c63654098322076a9ffc7af15994ff606d834e84bf097c11e53fb83760c9c17e53f18e3a0a9c3d153eb83aa136a9f0c419255d4f7e94c8add27bb1b2456452998d9e4a62783ca8d08322ae225bcb29037200a20d2c8c103490e8636c8b2282531b8483f40a38b56274c4e889db17962db44ac89831af633647b58f070c3a187c25b80a282330f9c1f691c5166209bc08c83a0814704a40518fd0a7a716ac9df53cf86e22c2a9e5c6bd0d922b123e2c7c51529426635e9098a33f467c54653c785821f2a05dc3eb01760f9a9e1d1c10fc14ef61858f42a35f32a48d753b9a74a28b29d8c1b904254eae0da868889271264249861ca74f2b6c32a8acc8f8729444fb87c3149108ee143823aa74321f47fc539f9d821f324f8c56713e14e6e15f81b70435338e26f8ce2a7230064062538f83661a129c6c07d06094e2e6608b1723794e1619391a8a7030fa49e583ec961b134c6cc86831fca2c329bdd1d50fc54a663628acaa14f19ec0614b1fa59a2e7c4d290a725ce36c458f9298a14f2b7c56d90a7159935ce0b18d72a6ef13e43e6537383ae39c29b7c4050d45300e2b48e9c8bd713b44be89b90bce188c3128cc30bd6300a9b3c6c718f9459601c90bd22c92bb6038853281af15a4859807d0656035c2b4832b15da030c3fb535ba6ea27a4477935b14594d962b48d96a6c30ca4238535fa70a29aa9adc36f05d540764c784ed203941fe3c5907ea6b3112c5915357964e3b1c0df8027084d4d4e41b87f0a6a3134c2028b22a69f1c5434192cc82eb448c0ba47af8caa1eba215ca87085628aa3edc7db0fe54d2e6378038a6772934955853e89bb136426e86a2a66315ac74e5321851a0a243524293851e0a4c35252a994822a549548ac91416372c5135301889245aa979c9910cee0b8445f52ed88961a8a58ccb2317d22c6435252e188964b1223fc44508fd4b7641c8baca59f2a4c55e8aa31abe2b6a962c6a90d460a5c3c852b98dc2075c3544fcb952a1d9c549490194fa2a0432a89009caf2a3c54f92671ed52c8e35490bd0d4525762258b23001d134e26b84d30d45136e35284db0d51083e42086e912b903ae72b820f0c0220140754d4b8cb61c1a673c6bb19cd02be0578648980311e4259447d8556284a10fc6bb1f95083e72b87dd041e201410f8c01145a44ec23e4cab99562b1a3dcc8410dd21ee44ae801698ab31546a58ac4a56309b40e25295801a3b1a107ce570fba201410f8c01145a083c23e502594d229ac537866514e5083e72b87dd043e300451680eb0c0a178494a80171bb20d145258801041e1404812529b856a0ec294ac111066205bc2b590b50dce00626fdc33102de37ea93dc11707dd49e62b58d970dda1fc2586d269161a1a0a3c1c783154130561d98c149be737cc53f4d2d9a5a34da939cfd3077d49a6343826d0d0546ae3188a549d3b0ccc7154e579002201407585e10ffa46ac52e8e9d1cae29528d5d1ab24d2376c402913b226949a640293c701d5497e03182f0a4b34d4c548524993362d9a696cd2d16cd48fe258875e9bb70cbc4218ddaa20716ac881815924e548ae37491ac973b0d6c5ce52258fa61f2414682c4a43b01bc0074bfb8b562fea90dc7d91b9547c6408880f25f61c7c93251e58572086272bca5314a238dc72b4bfb97f6320a8f0c75b0d05474652e8c831459473e1958f8aa393299c5468a7b140628e41ae89a2a35b0ccc7c54dd98dce0ca46ec51ab900a30028cfcab9157e424455e4345868a2b443698a2292032a0c4808a7c998f331c520519d94a6295c38b8a58a33706e43455165851a0862217c4af085d18863108810a28f4e3c52a502d9d821f4a64cc9511931))) (q (q (ReplayFast.packedGroup 6 0x5de36e8b87169605dc4008803149229345279043148d05de02986dd10821fc42b28cdb1696277c402817693bf014c4ef8b4882ef037c0bb4b4980a6210436e8b8719b61fc42b282a504ce292c5298a130baa05dc366841910a60d6c6ad4267813a1b744208cdb001a2e1c3f987f10aca014c5a5819505ea0be40e0826704da1f2c3e987630efe18d44128d19100a277c52e82a51496294c5098a4f0d9a42ea4efca531027195452b40df949242ac52e409d8dba210466d8b871696037c04e91410dba210466d8b4b170e319406fc44b23da00dc06f409d8dba210466d809d18c90a96152942f151105de5258a5314ae284c52e85d50d9a1064664409d8dba16b45a586a30d521d8c3c290bd032202740bb87ab900a34622eace3714b905de36e88410fe215945a5910519b61fcc0048161100e05dc0278083193e4e7a2e7caad156e1c7c558439f9eea14841c2c419159905565568a8b143a0554558425b8832214a0bbc303073a0e140bb416182c20c0c1ca839702ef13dc912416185ee020c08f8824813b1d8c36e88410fe2159466d8b8700a62d2c38a87ad013a1ffc3fe8bcf0ea20e5c2e781610606193402a85e1149650bc6fa8a69142a29b40aac65508321b34429409d8e2a002459789df06b609bc1cf880514ba203c4f489eb12a226a44148a4f0be6027454f8a8901cb106491d409d8b4215e45a440538dba014c00681b51dea02748b387ab0fe203942b28b2681cb02748b386dd00a641cc00681b51dea1eac0bb87f10e721d8c3a68dcf16520cac8348687169629440aa80e5009e20a42f085931c8105de7698b2682ab14ac072c39d1a31027604e86dd00a606d448c8c6f001a2d2c5938ed323da112c06fc7852409027602981b50dba41cc594800d0fda41a4593807f0a61014e02980e5088e014c072840116de037c36e86830f56460c0ed80330eb61a1c41a843102aa21045a5809d1ffa0c1c19582f505f205dc12d88051026175452e4813a0be037a2eaca4b0b564eea12dc5d50246034412d40e58dba459c8e880e4813b037c42086dd00a605542b7800b16962dbc341875b0f5601e48c181db0066027c04e43a19c8636aa152d42f1ba5055606f884100a61b747cc8b4b03ca108c0148683139201fc5c7855b0fda14d47218ca9283a36aa06fc0530dba2d2c66d87f118ce039420084450d061d6c06f8565171e3b040ba92050ec6403a06fc0530dba336c07287f308021a1c341875b0e960bd47ac8445080a1fc46338c351f3215bc0aa86a50f0e1eb401c82a501be293a152c5bf24b5037e3b18577100e037c64f8dbc82ab014c36e8cdb01ca30d43f88c670ade1fcc20086870d061d6c3a5871505ea0be40ca8f5908620c1c5a581db02ea18d4321812301a20554402825b949a293c2f985090a7e256c4a485831496168452e4179950e168453a4155949a05e45258a4914ae284c52e89f7148e16cc1b0880f02aa27bc152822104b505e65258a4914ba27dc52392ab10260d846e389e913de2544617886719b233a42a140538dba24640bc805301ca47b4225817503b6136a0bad32118b903966319166813b0cac0ba939080a7014c019803502f21b7448c844b03b61aa2029c1790dba24647cc8b4b013a0394029875b0d062d146df80370589039635284db240d02768b387850741014e36e800f00e6009441a817912321a84635832b03b6027401b829300a6038c0728481100e1ce43894c6b80e6009441a89190dba3e645a58fa705fe427c08991a10896374401b84d30b260b1440387391b7d05e636e800f187e05e49888b2300722c6485e932105264cb43a5875b0e721d340398dcf170e45dc63587ed0a960bfc089805298d71b745c38073239e2d2c7fe830726f214f42a6939f100e31ac2ca93ba90270d8440953bb94a2292452e89f70386291a9cfc38706b14de6029855101ca183a996c7cd0f9621047605311923200cc0ed41798dba003c35286a90ec61e1c8ff80991e824c443ad8c9f02f14c4606e93109e8318242af855082f31b743418c3f239e24647cc8b4b1d82489441a81791e823ff20bcc0990ab61fb42a48427004a05e40a680e90fd147466d687ab1271449e3f8905f908229427e0d32d0a653d0677a8c3f036a0be40078f4100721e1c990939e9e8302647e085509c7f1ba45b549bf80ee003a48ec189181600d48cb48939e864eec4df40919b56178404093bf0b2a25947534081a89e27ba026c55b009a14c429984ad0852002c2008e3f013605242a7404d8ab602442f091d71656013490c80810802009421440919042297404888ef13d220842ad87f7065e24742ad87f7065e07845168a5314921e6457f8c8313ee294439985b1160e417a048c55b0fee0cbc52488210ab61fdc183832f1da6015448e8a2d109e1e5c0f085391e820bb41798a5305a6068c4fb8a5102b2389c15783a9074e2394449887d01222f7c7d780a6923b28b448e8983122e2e7c529882d14ba27dc5288a4923a21e641d483a702b238442d78bdf16153d061b78a5c9043511440c88211e8246b42ad8b6b287a423c6ce8e0d080210a40128081289a449a706c5530a9e0524a1f48219e825114a258425084620846ce8e0d037206bc9bc4e0d902e1a12410cdbb10423832a20d441232d513e4339446a8973d04a22908f1b7620848cd544794a2) (ReplayFast.packedGroup 6 0x46dc06b8f65216612b42ed44e791be25b225dce73088e1b6479c818d03fe4d5a22fc5651e65099e27c8027058905de6748daa82c3027452886dd1696014c2f180c102c22014195809d100627dc5248ea71c6e0564691416181820cac183809d0dba2d2c0b08a5104ce05dc52342678bc6014c36e8b4b10024d220bbc9ef10ce27dc9fa84e71491058606086dd16960cac18385e3013a29440b089fb1402247c4fc41619b56179453c81c314c903062f1809d00a61b745a58caf13be05dc133845f0182390c2e791cf0bca280453c816114c903066578a5d04ce200436e8b4b0bc6277c0298a4b269227a44c88951018229f454084191aea195438f86f88183099c5238caf04ce1b745a58053013a178c4ef817708be17b42f780c1239e292c2bb8bb5074a0d844f489e312a223f40b08a05083214742928cd10fb2141c13fc34b1cf20d220b0c053195e277c36e85e3176a27bc43389ed130627a44a8899106c20e945a58267013a05dc22f91cf002e292c0ac86250782137c14e815514a6086c20c81950a3a33443ea8763216e19da060c6dd1696014c04e85e3195e277c0bb826708be03041338caf013a05dc94086dd1696014c2f189df08be0b646e880a124ce17bc2f685e914ee49c45318161083227a44f183a506c21f64283895111fa33441a583490a4a03ec13f8e4a88bf29ec561923314ce27a44f1836112a223f425d857712a20e94546845f0faa1f646688bc7069209fc83644bb951a2aac281845e84cf05dc4ef8caf0bc6027402988051006099c56184bb1519099e13385cf101a27a44c889510bca2a2c5568ab11aea106432a86f980aa19dc0ca83008b9f179455b42678bca173a0bbc053195e277c36e85e3013a2d2c0bb86f9151a29d454c8a89239e27f40ac861f12fa2e7c5da82671006298237cc17700a632bc36e85e3013a2d2c53986f914f612ec67e8a66897702740298ab913be178c402880315562af428184bb1b1d1be636e8b4b00a602742f18caf13be05dc53982d9173a2db44a8897d13d235ec30f861d101a204424b82590df249c48e791031de23c3237cc6dd1696014c04e85e3195e277c0bb8a7312a227a44088259129a24844028bb7239e200c2e78bf50a0616042368d8f0df229f47f4882e97eb4cac5404bb792a227a454f92fd10062a8a5cec6dd1696014c2f18177173a2a7c5db880501c92ede53b8cfd14c52e7636e8b4b00a602742f18caf02ee29cc8e78bf5176e201420c8a7d140a2ab40ac8f750c3e01544be8b9d05fd2ede20c8a7d140a2edc9054bf58a3a140c6354b0f900a293a539cac3150e2aa48e78a0f070a056430f897f12a2147467e850314e6201455b417780a632bc4ef86dd0bc602745a5853902ee2b0c5438a99159a02dc1c28cdd129a254c5b6895912422c4c4be8cfd1ed61874539843108a620142d68ab7274e2b6c41485810df219c20bbc6dd1696014c04e85e313be05dc58789e913da2544617898314963dac7668fd6961f1b745a580530bc6277c5fa93490b5a10c4587920b19fa29d47b584192286256a587c53914d229849528b0e97eb1b742f1805313be20441ad82ff00aa200c1338c5d185905de29c8a7b15722a340bb8f0719fa3374533894d12a2201449090e313d22aac4168581101a2fd42488fe89ba3277c7fe809d0add277e04e8a511ffa156c9f18caf14ba1b745a585e32226374430f89df149137462f180530dba2d2c4be8b9f1b56356e5298d8f19d3200c52b4c5d886220a43b186a293bf05644fb481da6de134c97645e3813a1b742f1832916d632bc40e855b169120762f18329195e027436e8b4b14a229245268a5d0bd2166c6748a4e8bc716544ef881d14ba16544ef8d5b0bc6166c36e8a4f0a6214bc6e8807718ba003a6e8c0530dba2d2c0068c6f0a5e41942148027094e0b143e68dbd8ec61eaa6adc6dd169602742ca89df103a2974528859b0ab6356c53b8a7918cb17a46324d5b8b36156c5268a4f0bd233a667e8cd9900a291a664c00d1d1531ae5278c65900a36aa631c00d18bb1004632481d80a61b745a58caf106a30d41ca82f7103a0e5c91284a70a6930d641a88250ea62f3c3a8807f0a6a4134006842893bf178c4ef87fd1496165c527415582aa277c02987fd0dba473c04e8b4b149229444fb8a4b17f3293c28181590bca187c4bf8be392a22e3e819851c93bf05542f189df14ba1b745a58a490dba473c4fb86dd239e273404e8dfd00a6070c0ac8ea7148e187c4be8b9f101a200c2ea49df8dba2d2c04e8155239e20144ef8a49139a4eea4efc9df0bc52d268248a5c93bf3b5c52e45e3813a294225dc9e912a2117e5468f070a39055604e8a51149a1b745a5805302aa201404e8e430ffe29245258a5314ba293c5e18ccb0832178c14283a909763f5c43e89511fe227a481a4267951e363c5494155a55605520bbca9d0a022a320aac09d00a61b745a58155065632bc0b08bf914a105865548a9f27662a246c4927082ab027436e8b4b0ade2f8c8938ffd060e2fe455493b313fe29dc0e18a62813b014c36e8b4b108244145c38cdb0fe21fcc2b2809d0016003413381770ffe1ff43fd93f5054a058452587150ea62074826805502aa293463284310be6277c41987630d4a076c22f84df02e9277e2f98f6a88bf257c6208a53142627dc366841908bd)) (q (ReplayFast.packedGroup 6 0x46c7a9406f902e01ba29dd2150d4614ec962406f8e921b6c19084ab071e314417e806f04da06b4105800f0eba2c7496984af0ffa101c90a8f6a8e931d241c791288e930e3c19087ff1b8912ae1c7807706421c5440b8ab118a20bf40398749179e1ffc2558dc59b8a3a641f382b703fa3c3e35284db0f213a6609e92bb163137161f783e903fa424c3524ab1871e0c8417f8817071e01dc04181170ff62ac45c586db1b892ac61c783210ff60bfc8d480831b8a448c5c544ab895606ec0ca86ad14b61f7c4e9898f14a6335c33c865508322a4a54dca4f0b2e29423a3ca531ace2962255c6e11d3101de1908715234a12bc25284ab09622dbc8f380770ea21d1c1c782fd168206b400784070a5e005c2229215153650b401c8ab112ea3a6641c8b92956320fc0b3917b07d12a6e190838f05fa06545a086ad0dc2082c2b987fd107e0f9c1d18a9b153e2a9c7878cd69537296c5dd8aad156236cc55945058dbe0b0c109407780ee0d6c8d284af16de0c848b3807d05f6005c2828a9b0dbe3a6254dc7151535141619086e10a0a2e4a54dca5b240a1f7c4e98b9f0e1f203c52e4077a34a12bc5b784b1094a0c8417f82fd168201dc0d6800f080e1c3c2978445242a1a7c34e86ad0dbe1b8410587590ae6200c40087111536465401c4a9b9fae0a6a387c32105fa06b417f8077168246942578b6f0962129438a84070a5e005c2188445242a50b401c91d10eb21c3c2b288011c8629345288a4f0a1214fc61789e91bca2972387d1a5095e2dbc1908b41094a12c429782ff00ee0bf40d68407242a005ca168445007247442b981670e1d22c6458815e8e1f1d6440188010e1e296c35281fd07ca0e8c54d87df240b4a649ee51d1864203049638572a34b0c8471d8b31272946560b383e51faf0e8c52d87df15373f5c5548a63154a401454d516786420bfc7b38ca9095e14d28a1c77f004e1cf43e6849f1006450c3895163a38a0ecc1f551439e6e0fea846c10b2119388e37485691c4545062b58f6c956b2a5c2d08ab4a24f15c43255115907e2df41f4501b892a362a4ccc2a527ea367c5298a4b149227dc52389990616018c1ae8a5d05da1fec475901b14ad097612e82c6a20b01fc0144095987e153c2a88095012e4d2c90a50cd93a6252486650779b0641da881c44d181643260059218a03f407c09f50bb8e96309a85bc18d03b542ae03e85672029429e3648a7ca0db42cc7b284ad234939b60cd800120960bac0838e6c9b931b243ef4d8390520a144164bbd8dba1b840c14b85865a2ef24abc4ed0b36360a452c0eb149e295435c8a4b0f2e1da44b68a51114a294c8d5906d0ca6157c8558a4c914b292c0758a4f12da29444228a550ed21ae433b8a4d0abe37246f78e970fea29744fb8a2d060e168400980631eea254c4ab8951176622944f4882b1dfa2044791882f9f4641e2230c7ff148e20dc41787fd149e1fec6d68a571426118452585650b9240543fa82f7186911864178a5314aa1ad43b88653106e140c20c90ab149a157c5c28460905f20dc41786e30e963e6434287f31b720bd4412482f8ffa293c52a8a59214e1da43fd83251d2e295c4178a4d0cb61ae452590ab8be64322853ca5514b21da43ff8d189d1b182404d4dc9906e1ffc52a855f0fe21ab43718dc90cb6398a6e4ca590abe291c28a80eb149e140c52a8b850ed21a544cd8d191d1239745164b85906e1fd43f88a55170a294c3718a590ed21ffc5238e8d145a0c946e44e8d906e1ffc52387f10dce1b8c0c14b8594aa10c428a80eb149e20dc3fa87f10a06199c83687ff0dd21fec5238a1314ae1dc474688370fea1ffc19293f5170a153a230cb671336268472e8935145a1184686801313ed3a365168dcb17623a322ecc5f30bb142262f98cfaa0db294c20c8a550d66194c28a80eb149e140c41b87f10fea49e437689f7065228b43fd8063233a214a82fd057149938663698bb3188233c470c846082ef17cc6ab8176a09f157c9a9504d8a06293a801ca7920062872821cbbb146940ce257852ea01f10a42994fd79776293a7b5ce4313cd3d462cb8d03129e368a79cca572122294a783c7291bc93b362d98ea18e4a20321bdc2ef05d6041c12c837a9cfb004c4a34e798fae0b4416988591d42413c44047658eca339a164c2690591392e1868fb89c83097410a4df58ec61c4a6e9cf211fa2187a61dd24100c630ea5d8c2cf1761374603d816b018d36be19480c09a930ca471f92d49a47129c256864c98d72f3c03f914c84cf45dc133920498bb025c04a934b001d30b60ba93210f0e36ba5fac54d02922c8a5f7d0891051178e1ad8f7682ab178c0aa4bd188321b342768bd12121035e2ad832b236e01f406b80cb019e20e473e4bb789da1b1c88a8ef7126e24c443389bb1f36209c75742a3874a1b144188e0b204e0a8c43e8ca106be1cb46a483c0935f39cc37ed1950d5105c6323864f023605c22c3c6cb0fca2c5c8694471864211c2020cb9f16da140c7bb880d0a3a0964083849b1942216c0108891135e2db4281851d0936252420c840b0e6e2edc0338041007e252c37e8586976f2db428e849b1ea2458c4284003800600fc2c38511097e11ca5cec59b0b2e2974539c8211495277e3468a5112db2fbc52a482f908a15943fa46f9949e19de2f98bec8b9f429c7fd40d78ad2) (ReplayFast.packedGroup 6 0x165c6d1894d12b2247c95f495f82021b7452a8a490412294c08087b70dd2284c51687ff1762291a3dbc7fd209a1edc52545d7804e008c2eb8cbe91d715a410488350fea0f642f08b2b0a9e02c429885330ba240fa3dbc1010dba1ffc3db87fb23b9233e2a785531c1a0524432d1970a651ede3fe8209106a1edc7418865146a14a61928bd9071e0bfc2948c3490cb20d46d281010dba08242ad8d7f28851ede41a8da50ffa040436e820905b2510c3a4ce83149918d61048a5287b31ffc6d543a194a628b45098a4b1b9627da080c8350ffa1ffc3f881010ab615941ec8bab07410f6641a87f10202156c2b287f30ffe0f641928c2887b308245168a530ff6204c41a87f10202156c3fe85651c861fcc1ec87ff26ea0eec18387fb0f2e284c76e8a57149a291c52781a10d9a004c284874919f222f467d88cf12b618d44c6843903f641441d5878d12291d264c78bd70cea19cc17784090e2a015429a8dbb0ba20b0437d4635919e07dc5c4883287b320d43f881010ad215942ad87f3060e08243fd87ff0ffa390c31a83d9251918d67c88a630a1229921eccf9114c628544fc8f8300260f64414876312bd040641a87f10fe61ffc080856b0656340489a4101906a1fc43f987fd04121edc2af8101064a292c1ebca4f13ee2924528859717f1040641a87f10f6e157c3f987fb0ffe1ff410481010c6a1f644cc83d7155a2aac50e8a0116e62a2a1ebc7d90a062a3c1eb89768c6b18d43a4922512ee21945558a1d146e28044758b7292ef28cc53a8a8d143229844fe897717c23f7a432c865143e280c6e58a3890cb21942f285970d9a106428e8d9316da06844be8d0713e904063f9830717564fd40804999946e140c51947b7a4e21ff441a87ff04121edc5d5899914591ede93887fd054a20d43f983070ff61ffc1048cab240627d44fe8a0513e623ac32a86cd0f6d480e10487fd054a49c45298a2d1426372c525495f8d4a1a8c0e384310a7e480c4af5271906a1fc42b7809d08c148966758655003629b2816ca15059e28427c1c6cd14293d26512929d143504069ba8a490202291a67cca5514a2293421e85e919f533ae7a48a3a939f295467c8a508e931d246758a8e91d70b3c7c18a6090cb285c5088a1513e6273c50c4635a6ea0f5e5168a531426294476e8b7314950e6655085f3155d0d8e1b18aac84131b8c41a87f10c6a0e64371874b0d0a0994341883524e21fcc10481bf250200341eb92b5104918d61cc86e30e961a141328683106a15946dc882524e21fcc10483d7037e4894006925687331d2c37188350ff61f4c3e5876307321e1c3fe86830d0a31c420481950ffe49c43f987f1060e40b45c385650ad618d4152882506b62df49fa9375145a0bac47588f311fa22f443292a70a3a1484419806313f628044fc857b260d0e663a588350dc613443e587d30ff649c43f88795205a159431a8398a62b0a5c14487caa50340b494086849a0f28e46838a30a623424451952fd86c24292976c16f108e0fba96ac4b104da347c3ad8760a58f1f341ef87c8a54b108c3444be59f7a2f94609517da2fa36e294acb4d2585478e0b791e2a2fb0e448be50a382de20f4191838f07de428c1608bcf1b7249ea945c41913f932de2e48cb68dfb1bf4351527b871e484641f88248fb710c43ed4eb78a7a2c344e585929ca70ca40dd815d043609a47294e918fee1fcc2af884e9ca706ec72949df93be293a657c00d1d211f6e3b18e728f770e3c5e787bb24f60bfa1ccc7db106a1b8c3f9874b0d061a143ff8825073250e42138caf080207fc90847db906a1b8c3f9874b0d063adc5d587db205a319c1eb8c6910494a06a108265058949c685d874b227620d43718f992466496e8169421058948ce41d8db9244a209427b839680e701cc0074eb78dba1d2c3428b4b1bb63adc5c38787243342dc26d4cafa282027419a8caea11b3b1c4d79357088a2d12757c6d31d5d412e195856b1f4d3a2e41c8e2c985710044d748638da60c541558361074a218c6154d598e723562163c3e907de0a2c1634d998dc246b2201c52f1b32164a035c0ab015a00f4035423b8f921f2c27a840304761c4a26dc4db0d523a2c5a292948fb71b643ed8b4e992332444e98bd716da018c18986c30e5a412c957817b0fb24232825c0630626412c337942505e6042c6074fb59f6a2032710cbbb1549104642a841116111e263c48e20824301ec0908530819715a4195807d0195481e22484dd23ad48164c88951117e2ce41708522a3eb2db44be8d70a3e7368c5644ceb940a33ac53e4d7189da35c28f3c5651fae14c47bc8074a24717bc9d047c5951a2a2c3e29144a1b7436c8654173a24605ca7bdc5031eea14747df806100b23dea8e8c77b075620aa8cac59b1f6a37928bdc84725154596400918f0e2529c698a8a709c8347d40199164835706ac720939c8f1700e40ec82390f160a6a7c0c6091f0138be0ec8e2f0d49459e22391298a9e181c8494233804e08cc84f8358a127154c5fa854e9faf464c8f94f6b80723c2630485510276192274cc531235e3c225dcc6850d0606f45dc4b1d80fe172c2984ab18ece282240bc4dd16451d7636d91a88e932ae42f28aac8957140c525420b83aa064a100c20b2855046e35182010d5501be255811b0ff601ba08dc38f06420b0c41e8bcf1716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b342b28515070a3cf455f8abd15721b1416e936c870b156c52b8a4d199a2962146ccc928650206370808105190d3659086a6851b36f43524081809a020c04c81c70aca156c3fe8081042f02dc52e85d514ae27dc5288a2d14a6293452493e50caa1ddc3ba815915fe0dbc4f489ed13de20b44778c2f1306219c1d491b1086a39ac30f83c51e9e22042d88ca110b2068c12382d1110502de4fb8a2d0616292204dc219042e332415f81c4810315942ad93f8809b01343b180830dc21fc47aa832f212a02643fe809b14ba213c3c28ba5016e16544028081277d02de2988fc30805026e02680830dc2425404c845f1ff616e47e193870b2613743028601168a205a026c083009a026c0eb918c809b425404c86e1009a18042dc89648137020c37087f11eaa0cbc3fe90950132026c52e884f060e1a943518203016e00d42258b45219102de01c84451b7e201438a906526ea14cc02a88931459026e22f8ffb0b723f0c7c990ef0b2502662b483331ea9020e40280eb0106026404d8d991851026e199856b1ea902660418ddb01d61b840888a40810702646ed880501d6020c04d80990dc21ff45c3834d01024a4a04dc083100a1ff451693f514ba292c9ba8a4922ba026c0318e371125026e5048a0513fe3ee445d86550e3e106428092f28133026414687fd259a020c402809b070a135c29d80b70736282a05bc0b700c62a0c9de8a6e8a7729d45308fcb19a1135e53e8f1319a229a21cdcab113f233444fd40b788321b1405b438594623d148b740b780c602dc53b93bd14c502de03185011026214a04dd2cd159a4e9c54c8a0f15be02dc5228385191d0266146809b010603ac37088050736157c3008bd3260202641da803903ae0a4c990908305350e6e3fe92cd100a29645fe834d252627a44f58991137a467c27686c50f423f2c7a28ab117f63c42146c28d108a2902146cbad01d5026e3fe8a5d100a026c075828d27ce1b841cd856f1a310e6e04187fd259a1d6407586e101362b0c14693e7001a135c8c6880503ae43bc121839b002e3d1429d821b053a15bc9fa8f1115fe45747db8f608adf21145d5453b9e8a4dd43708195236a14a478888451b8914a657f836f22ba34aa1cdc8050ffa0cbc0ff820307364fd413889cb0b260344523882b243e3d1226bc0eb01360a349f388050dc21d8c26b81d72642005c10c832f1a31135e07586e1158620148778791006a11fc97592e4851b0034370921513164ae4294409b81d61b8400793eb03aa1a943c8803301361ff407586e127d607543528791051a1d8c0418805002e3bb410c8215060e0cbc0ca937514961edc52c8bfd0f5e3b2204dc4d70abe026c5e944d781d61b8400793eb12b9020e07586e11b5e4254556862d01061c2c2b74083955a020c3fe80eb1b5e1b8466d862d109e18dc2c991f70fd200347b384ad0a764f9a041c0eb1b5e1b8426b8ac3004a020c3f44637955a013c31b87e9939e003a31bcaad0c5a03ac3708daf100a003443f803527ce4854962462d865203ac84a86e119b636bc40287fd0c5a18dc42280172472003c56187e90b252b0e23c84d6955b0ca407590950dc2336c6d788050ffa002c556862d0c6e21142af87e90b26134c9704aad81d636bc52047af8ece1ebc8488b69239129e61f783e7027a414a539ca5714cb470c52c4a4194ae294c5258a5927e6294251bcf3914b1273e1948aee89af135c9b78dce9317111c35144d789ae1e44997803326a125de52c896b98222932308c4dd0c21257e41b91aa88770c24580836f087627a248bc5911425240601a81670c12469a475c8410f75238e48b8e60906b1cc41b88d6e8f771fc47ab87f48b7b29d44fd8a310b7a29e23dbca4b12021edc56f8adb27fe2b0a3dbd35b250d1a3e5209311147518d6906864a897b1b9c8278a511042040425e80eb1d161b9c8d685d714e629645248a4f13ee28b45ce91f51315176637392288baf1b9c8d680171bb112f63ff84bc8a5343dc3c880351aed12f674586e7235a413c41081010bae39cc00b87fb1ca614a49ba87fd0979175e08088210dce413c8d68447164e06540dd85d90892358400b8e41060e292c9ba85d713ee341451645d797ae175a2ecc8210dce111c59381bb235a413c0ff8fd50ffa1ffc9ba8a49097b175c5b68bd7239212f45328a6113f2262c51745d7922e511a294c76315021b9c8278a7b02022a0c6678d190bca201453c4461950e29d49e98a7a87b311b434743d7859e238a104c43d162a3232080c1010bae082475983d8820304041eb8a4b106a3692104c8eb0203040436e8a5508c21ffc2eb87fb04124fd41e74209906a082429445d787ae292a230c7ff02021b7452a83d7149618d432993750f6e1ff408086dd0412510c5278a4d087a42221ebc7b702021ba4104846107ae0e8628a83a087af175c1eb81010dd2006496083311bf615ac57b814923c5175e23081010dba1edc3fe82090ffe1fec9ba8d9b149e29442cb896b0c69118608086dd07ae14543fe86e9041220d4192838f0f76209417f859505fa2f6423085d7038200248fb92c1139d118631c917c87af3f144af81010dba11843fe85d904120f5a2ecc95f0c6a1ffc3db87fd02021b7435688351a1a292451b8e4312ee176251bc835133315ac61b45d995762a74329843d0bb21fec55e49778a2a) (q (ReplayFast.packedGroup 6 0xcac5248a13145a1b3488f4e9b94a6295c71b911314aa1acc74d8a491db621045288771199629349158eb29db7294c8898a550d663a6c52485691c6e37c4759c09f1d57284c88f8a2c9d37210c6d24d919b2229322fac5090bea02342a040418b420102746c3730b622e8a745c3a924e53a0e86388109cfb009427b84ad027d39962d090dc8187030c7fd4e61887a2d9c81d89a1075224d47ad8e7c9cb7156c6bf4e418e4e34ec81d877d16cd383e2d38e0e9c7f16545d14e23a32627c2706c5031bf710648064def8f9613443ca4dd98b8e36726e2c2c1232537064238b2120022c8401c82bb0f9536fe0d685049b7b12a427c4c5d888e112462e4d998bfa43ca6c9c84716620fa41f3816d058200a20a0cd93028200226c9c0510282002a6bcc5590892153a6bbcfd302bd35be3ef8ba120cd2d663bc8b589aa31b7c16190a90f9a211c3494d2b8bf2441a686c7151049341e0b78847170934061b78f7699f304cc41644bb8976358266dc5651ed932ce6b8854513012e662b28b98989f159417c81bd0d02464c29b4b3f8d0a2ee40de81b515b508d67fd9193100e06c411a8192928f1594744908f163a04fc25387dc8eb320043ac45f1831a06fa2a2c31500262ecc70c8e9b21bd0b2e11a827103260a2416545438dc62cfa29fc43d0a1224bc4ad85430be202344a34047985e267429f854517ee011c62740918ab648ac71f8ddb0dd22e1c0484cab8ad21fda267c4fb006a133ca034b8983362e243484c8da4fe4442263c4c71919323e2768cc50f5212e4646c27910f931de41281b91b7130e62da8c3580c22e02611c05524d51fa63f189d3173e16cc86887e8980b3d3c4154c019e623fac5854bfd96162fee1d48dc097f31dbc5f0c3a710552f661868af117422c025d8cfd302b52eae2f78fd30c3d054e2f7815280832db40208f74973b0b4c02e82ee97131f543ec8cb288233cfc3398671033610425b4cb7117712ac603d87570d0610942118ab10051082e0d7820a920b44b44828fa4962b059c3264aef80ee24e256fd0150b9201ec7bc87571fae2ac69c78070955f03749354aad8ace14c47bc807092af1c643b389568fbb13ec26686070a9d18ae2e391930c5218ac94d42098ca6082214fc315053d1aee7828e5a889f202422745d98fba03520aac6bb260903ce00685d881c736bc0aa400f81c6003a06ec0dd001d03a6074800e80db01b4007407180e2003a01dc03b001d002e00580f28013002407947c593fa28047bb8a0e8e87271456b46358a06167c20a8d528b7b172c5f581170c69135e19084d6858f200439c82c7155914a682f8a4e858f20043a087390a523aac3a0880115ee14a457782c70e721c546fe86e7235a20344f489eb13da25444de89830f8a2ac42de8f7500c62b7a2decab3155e2aac3b490c48a532bbc3738af70e821ce45cd8e91060e20048d682c70e861c5458a8687032a2974516880326ea14a42de4b158abe109c005840122d63a342a94af795de1b9c1638b710e722bdc8d6855b1a36062422f85cb17d624748cb860923ad2bde400873915592ac65018ab11db52bd602a8f7495df0b1c39c880326452bb60b6903695bf3d1c6a78a38843f296452e8a2d14aa29243b4821f14252b6e2e591e6959b27345244ac3836a064a556ca4f2746273e2f98a4c8fdb19243f6864c858f200c5b882c728460b1c4008b710e821ce49fa89cf109e4b242ad8ed30cf627224e7d3f500fe172c5f589ce914b2eec52642c78e7243a43a18b31064a20043a28b710e722ab4373867d060a045c1638845114a288c5138ac317d922964528a58955b0c9455687f29587287c2f28a1c9563280c2f28a00955b211475393a29483492c548428b87de0a2c1f449cf9482273c535839926e129067108ab2939f1da468c444fa7d243642278a7492cb29645288ee7204e257670593a09177409c7e8488395d22fb44e9887f8bda2e7c813912290a71af43ef41d3835e074a40bc50121c51fa62808d510fc51ede36a8a268a2f1f5440685170ce11ebe3658af48e1748c4917428b851647ba051cd83014501be36d806f1271035e03b815c819721146f7409f80fa0cac00c91b7013e032c6118425168230e418040cb81ae343204fc0cb065615a4694813b15da3d9404f4637a11a399426d40d78656158c85980d70c7e34a2316cc0505d515be223909289fb003422389ae89af0e341f2447f82962c6222fc821051903c607887f6888b2cac9f240f18dc650142f0880501e10e160418565208a0e12201c6e9065e411c42182c31c4600dc8bb439b8ab638fa040cd3b01022d9a1c2c7fd009a46aa146c55b1da61fdc197884e8103178421891d6809b020c3fe86e1013201342ad8565002e02046d78cdb065248e49668759109e50b4146821b032a06dc8dc838506b60bec29a840914ba100c63b8f870cf10e166bc81b7001e0bfc8dc807f0a5600a423f84fd18010a361ef8f0f03fa0bf2040c6e1010601342ad8099002e0204197828d03aa376c1dd81e1070a086c0ca81c5048a156c3fe92cd0aca49bc1cd840394b21b1463b439b94b2156c2b28a570ece0e6c55c8ccb153d0e6e3b390d3131a2c4c4c78b1b13d626e44158b2525ce20349278fd904fa042c6f54385810601342ad80810ffa376c2b2829d24de15942ad83851e8a464451a43858ffa) (ReplayFast.packedGroup 6 0x2cc2af80cb03be04a431485c70b962cac8eb81e7207e14ca094c0cb0166423c5f58211080210a4012913f26fa2cac0c48f410bc247fc11a812913cd08d6847821108022fac05980cb0852009489f937d088a2caa108c0b317d6157c8b585530c12465a0efc0b30abe08448b585530c12077c8cb8dd88463445c89f937e842308442af90408423157c76980cb0166084481f891d004a009c370844507e5084602a855f0fea0c1c76980cb0166346c7fd852f13921b84224869d088e171c8c985c9227e0cd4240937d12022cac01c862b148e201c11887130e2a4c5c7a18a2c819702cc2af80cb1da61fd44a383290b8e464c2e486ed03be40fc223869f0a6626fc17c92db0469077e2af916b0aa618240a0d19726c6403a065c55f0166032c8b585530c1218a48cb8bea819720dc8d5855f01961fdc8b384490282423c5f5842905f226fc2538e2f1ed505062af916716d61fdc1838837163a3a2405985b90c52171c8c98b2b0852050429982f705f226fc8cc83b70466291c9fa880705961c545248a5908fa297406f90a521b1032e2af80b30196485c299852f1ff6171c8c7855f163a2cac0a091930fd63a2400b9199006a00cc1db82370dda11349b081b7001a077c10890ff0f260b244898712846f464c41b84470d3e26fc1198234819720dc2af8e89016640fc20080270b8e129c2578beb018626fc06585e10c0e182422680390dc21a7434f82cd055e08dc5e0829a855f0ed43c588068197157c58e8e891656430c69a40b38abe021461b832b016642cc7b2807d0c7e18a42e39245207e475a059c08501962964059904b055e303468c42afa096157c74e8c37106e2964075880314ba03e4527821f8b42292a07cca491426295452b933321821d92059c0850abe30dc41b8a5d016629645298a4b100a03e42d08a4e81f31ca440689e91322200c79c40b38166157c042895f186d02ce04291cf0abe30dc0658a4927ea1b8441b8a470d5a2964050861514a6284c06f8a5d14960aac1578729083226dc4f489e313de1db43b7899111fa219c33883c10fae03e41a54085810a02cc10f883724f21ffc5168bbd148d087e04280b30196087c37091aa843f02cc04286ad14b229745298a49142628b4394911e8167413c52e855f010a2e6c82787f7235a02cc10f8a5318ae3aac524421f90064b32059c30714b2291c98b80b124fa1ca499240b193d223bc4e340858abe3a742088b9b0fe2087c8949167089209ec04280b30c52464c2a88097016249b2059c55f0fee459c894844917363674059807b00e218247eb80b1807206cc0ec8b5321063582042c4110abe1fdc74e821f22ce44a4224827b01621fc48278b9b00324d5c5938967036606341668d6108b23c2458c878b100e02cc319854d018e02146f3811d06b102ce2af855101661fb222ccb27036646ec634855122a21a0c1eb878b247d02c62af860117a602cc05887ed1e66272c6349268843f413c5cd821e8823157c74e8411106e211422c44c382aa33a222cc6d9043f087c991880320b910462af8e9d08221544222c5e12646200c4f344118abe1fd405984110bc2469c32784cd22d5104636c93a28807169c43a41558e3205521f9c0292326191c253852e87af0a6499b43c5a6c61132157c72921b109ee63884fa84ef2de41eb42478b422ed20fbc591145903062d08f7a8137106438f923b1326275a026c183146100f674d8e3714a6295c01e89f7009a15948238a130026336c52a86b510860eec3cb87710136293472d87f5145a346c18381a1179a10244c6899717e62c6c46b88f50396352c0fd8989048e09ec15888db11cd026e66d8a550ee24a748af89a10812248c7fd902b149d013642189f714a2013436e8bad1cea2e4c7698a13060e28b452693e500261b340d08bcd132a265c451898311ae07dc0fd827509ce2f0c735882e809b29543598a511086030450986e908063b4c3b193f6807b294c52b8e9b1c6e111401e804d066a284c04d81610183295452880c1133602046c840c194a219544c78b9f018219c465e880d149a4f9420685b112c214346b6409b9426336c52a865513ee026c06082279336020210bc5e123ad03064c78b9f0ce2203420494488137295430a8a490f2e293481d83a71cc1013601e8307088a292474d89f714ae294c3cb8e3703c21ba41948a2d009a29444208cdb070a3b4c52a8a4f0ee2417a026c36f0caa05642618aff13d227ac4f7899111de237c4d488670ce246c40cd8e27055e0f1447288e704ee2364428841107e6329c113403d888a294c74d8e37007a1ba4026809b14a21fdc2ad84591499026e42085650ff1013671b8e9b14a6111401e86e91012336c7fe80c1009a156c00b8e43042e026a01eca4913ee2734509911f007a0304516403d94aa295c0098a49223e28b440a8a4d0ab61fd44208a5102b244bc44e892f133602ac05684e1194a2d9c884803d0b19205652a8a57087a44bc9244459a0122952222ca53088a1b345094445888a1ab45298e9b1012005c359907d14aa1fdc42080c10ab6026c9f28217838e085c41444459492294c74d89f71c6e0c1c7598329145a1acc52a8cdb009a294452781590b36379440a89e913da116444f89830156187c04385e108893ace19a8a130d6a058452a4eab86660cac7554e9b94a638dc74d83310666))) (q (ReplayFast.packedGroup 6 0x22b446288e11296069c479804902fe4f02230cb9f20ce0d9c408912d11fe0b3c28c805d1296036c097846093132e7c1b38811225a12747938dff11fe2f5c1678d9505e20c4c084885b10f222b444888e1055e25c628c805d129611841d583ad1e4a4ff2230cfa52566118479247c5973e0d9c0268797102244b424e8f271bfe23fc5eb82cf0aee3ddc2d38ab510b621e443a889111c200b423f8d9505e20c4c157447f973e0d9c40885a7225a127447f82cf08fe1f1202dc05b1f4923ce1b382cf06963ca413e805a8f8b0c2c4a545b78b2a2fac55a40d3973e0d9c89688110b4e505424e88ff06ce0b3c069847f1295034e331872701a5134e37290a881a723fc75e86ff01a511fe2be8ed102fe3ca2069c0d3069d0c2e12b92010089087626e847e82230cbc715404d86160134422811109a615943fa832f0305013626981110616159410e8bd7173e2a0c89687290e2a29f402683071c56060a026c2d9167a065434286e70099134e10e8a4906160444420856517ae0b648238da5122e271c24fc5650a850c2e528830b173e44b438a849f0dc6134c0ca868489a70c2c24f8b9f06ce20442ca912d0e2a04445eb82cf1b2a0bc402a82d90a6a14c42128569016e1b8c42186fb0586006a24fcb9f06ce2d6c5278b9f225a200471b44618056036a185ca5106ce2e7c8968b5b058b4ccc123c801149d04465cf8111048e3da45284247822211841238b9f06ce202454682c50cce20048f842c5973e0d9c896871501d62f5c54786d90d0a06546ca830721d6210c40093268223118412380eb05b221141858111151e2eb436c8b9b0c6d04461858461048e03ac5eb8b9f05b2199c9cb8a950dba04443dc89fd058a0c3c50c430b88c2091c0758b9f093e4e5c5eb830b108a1fcc36e8a58893f118412380eb17ae0c2c42290eb14a50c2e1b382cf060e0cbc1988b3d05da0b140ca806306162812230c247043a2e7c40482d9067e118453a80eb17ae2e7c1b382cf093e2a0c6ff88011501127e4208e7522820c1c64089fa86171b643438b27001a30aa162c367059e0bb459e82d913123b549d44289866215ac3fa4247949e292c5cf83671eed087647f8b9f059e2bfc1d28c830e2a3e94959821d048e0c2c3338e370b6e0a241628a9101d6194c4e58a8a858b2e7c57f830b0cce38dc40082c4880b1fdc29883071bd10b165cf8c8315fe1c5447f83a51f4a0874123830b0cce38dc14492b307760b143338bd7059e0b6419f9003139a4d7a162c247067e1ba404891cb10822d52144c3bb10120cfc36e877f07f616b43898801080a459426980272286127c14487c9058a21046fe8091089516de1dd8bd7173e0d9c16785151ed2268c7bb880117ae2e7c1b3880920062aac10787c48617091c3cb8b9f190623fc1d292b301fe2bfc24e8715059e3e7c5eb880906162cf443c8195135a1cdc37a8e371dea16dc28a80eb207629022dbcb9f15fe091c3cb82cf11fe0e947cf8c83093a4acc07f8bd7061621e44d68737167a3e9437f88c502fe069c0f0802112e22e7c64188ff074a4acc07f8aff093a0b3c00d894b0c2a15f42db430ba2ae2e7c641824711e60c2c18386e913ee32ac52548f38616202428a915713ee083c5a44247973e320c47f83a5256603fc57f849d1f4a0b3c7cf8bd706ce23cc01f887910ea328446288e1111e229c52c8b01155e36541858069048e146406d802b1e4a252a557c17f034e320c07f82d9067e0784a00928500b600ac3b780db0af631d2479c2ed05e20c240bf8a5910f22c0447949cd8ca6272e2be894a8cd71b7c85440458cd601124dbc3f51e5926862d38ba293370aec423816f25da0fb465483c693270d845d1495f8a5a149c16449478dbe02d249dc7df16ba1ea2491c68324d21d7a48ec825210a01fc3ab49138cb223d616a88bc91e723140d342e996da0ba470141038206041c056481f8e4a3902291c26b103d0d8e1b183990be650c455b448d8b061ca440689e912a220a44168d830eda04bc57d893b0a46123420984728a474d9c291803f1e7d237e55985e5157d236e8bc8aae91ab09d4399873510ea21e447482b106de0ff47bf8858913f1ca40d0830f132a27b44e088f3200e19cc77284811c221f5c32c841710ea0bbc02b8858905f01f41644815a4362dca055c159062a02aa3c9cfa700a6360419a47658ab6360472d8d1a8283156c8eb855302920502366c4f70d9914fe21e88f117ae267c43d853e8e3f1b046d38fa08d9b171c09f46b9908a3e42359c0370066184a31fc8451c5918ce1948e2a8c5702340458afc8ba716344e045918a3a10241a3458d862a004c369815909da228c49a8983015a3bdc6b8854d80aa32d227ec6d30d461a9421881c709f91436031825a89fb118c46a8cf082a30ea40a8921289031b4c1538731198507d60fa8fe6818f165c8f9407180e2031a23ec35d23b111664f589ed137a260c66182a7172911166308a568823166c40685e51f750fce2b28e888783296452b8d2114a90ed62af916b0aa618249b143958db213f21a3c6d90d050bde35f89c51a990b361c7828b05f907c6695887d1e9e07c2165c6b91a590b2618081bd068e0bfa157c06900022f7214dcdbb072a36ec0de83031b7606f42e987570a5a1a2211bca131d5e292211ac0270eaa452a108cf9119b1077e0dc82148253) (q (ReplayFast.packedGroup 6 0x1bea37fc6cf198917661dd884e852b06ec19082c30dca41cc10d82130bb2490c14a80170172305a2ecc6e503760e34594423b90820b1c7ac8d59100608ea1a1c583068620b22dbcad514824b422bed177099a1f42219c43314b914661ef82198432086c0ea91b489d74f9499d44a18f5614a223fc68708022c9a219cd8714a5100e2d98e588273211c1f587d102ce04e21dac74b16fa32da1b3c2c30e962ffc5be8c770d090d3e2e3845c8697159c56f4349853614d4212839706050c7e36487e486170e8c59884f7055e0bc65c6864c855f12c4156cd3f105509363aa927a84531b945ff417b80fa44cc0db91ea81b7111c1da40d5871e4612069ce3d0fbd016e39c84330efe200438984a1231e16b202bc8d30559011619192ec80870c8460c402d857a00a2015c6830d0a10940d781b915b600a200dc75b0e9e4f42000c00111b22e7c1b3802b10222f5c16c911d1c8e006c12685b680032e7c1b3804d005620445eb81e100022b9c7034001973e44b41b38811093a015c12b88ff059e216c18588ad000100ae0228043005a015c47f8b9f06ce44b44088257093a016c06a8fa502fe00ac0f081a120de1bfc02b8b9f225a0d9c408849d04ae328416782d901a6252c7c88ee312e100ae5cf912d06ce204424e805704ae21d4167830b08fe00ac4a540d580ae2e7c89683671022127412b802d0086016c42d88fb1122013405083bb17ae0b3c06a830b063e0bb44a585191ef9016e026804515ba23fc5eb836710120b3c16c833f01ee16c407f8e0715820d2c183884702de0e8c9c04043877623fc5eb8b9f06ce0b3c40884eb008616c407f8e0706960e8c4454043973e44b41b38811093a015c12b88ff059e216c45680430036078418580019296100c015800102fe0d241a783ad01b500ae02b8b9f225a095c1b38811093a21e447088751186216c45688ff059e069c65682290092036c015812f00b5010e02b8b9f225a0d9c408849d04ae3284275802d11fe0b3c16c8615108e05bc126830b05e2252c7228b8507463e94959817f0afa3b8c4b7402d80ae011402688ff17ae2e7c1b382cf00862b74505802d225a204420183131dde38241fe8257093a216c43a817b12dd010e2ec88d9003607840218403173e0d9c40488111bfa145400d81e1225a127402b825711fe2f5c1678a0115560c4c70483fd10b621d40bdc7c5115a230c656817a80871764026801b173e44b438a8057032a251c342804282f7069c7058fee808715dc46c8b9f06ce1764408912d00ae2db471b86f50086499433782af0b5605ec50142af97ae0d9c4fe831307fa1f12021cb9f0bb244b471b86f50aee236400d81e106ce204424e805704ae23fc5eb82cf0a2a4e941768e0710b621e4185889111c2252c15780430f8b2e7c89683671022127402b8257008a23fc5eb82cf0626382442d887912de41bc45688e1033608a470580da8bb3013452d861517ae2e7c1b38811049a4e942dbce0705e30b3c02b8b9f06ce2044896849d0616252c12b861517ae0bb428c840312dd093602b8b9f225a095c1b38811093a011447f8bd7059e4bfc2ec831125660bb4703906f049a1464178440380ae2e7c896825706ce204424e847f080511860b7806925d90bc62be896e80d313d426887d11c3a32a4817405797ae0b3c1b382f11b2a011447f8b9f225a204424e810900ae199c230806910b641bc456889111b20c4c4a586ff06920d3c097803f0b6e036a126cb9f225a013447f82cf1296035437f8fa480d32f5c167836705e22e7c4088109225a365402688ff049a3e7c1a7812f007e01a42d0925f01b622ac47c88dd074a1f1246ecbd7059e0d9c5cf881111fe3e7c03485ab074613ac6ca8ca311170b6446e8e4480d32f5c167836705e223fc5cf912d049a0d3c01f8f9f025e0e8c408810909d6365416c88d919460c4c72280691116229c06d8b5b11bb29445248d0727491f1606a831e88c32f5c167836705e22e7c4088109225a365402688ff0a32010c230824d1f3e0d3c097857d01b622ac44787c488c3010c28c8109093a216c44887c480af2f5c167836705e22e7c40881091b2a013402b8519008611843e2c0690626296a230cb9f06ce2044896849d11fe0b3c4458891114e216c1268f9f069e0eb42be80da80af2f5c167836705e22e7c4088109225a12746ca804d129611841898057159639bc9844461859e2e7c8968e370dea2f5c1b382f108c2294a2dbcf7700d111865cf836710220424896849d11fe0b3c3cc869110b621e4456889111c20abc11485a108c113ae52c8045809a23fc5eb8b9f06ce0b3c89688111bfe3c9c24e87c50a2a23742bb85a7008a365417880551612216c43c889111c20abc18984eb0b6e2a9c5df8f971775011646e88ff173e0d9c3cb8dff1e4e2044896849d0b4e21e447088f30afa2314167894b005a011246ec7c50a2a2e7c1b38811225a12747938bd705b2236446e81e106223e4470389718c2a25ba46ec8d913122e7c896872906ce20447938dff11fe237246cc04d14b51f165cf804d135a1e5c54b8c6d11b2229c83387c506ce204489688ff17ae0b3c01689a312e20bc24d6c7c5173e1e5c89687291e4e0d9c6ff881111fe262401688dd934603fc79488f302fe3d8c46e49a3973e44b43948367102212747938dff11fe0b3c42d88790616) (ReplayFast.packedGroup 6 0x455238bc06300811a3e5168c83149118e61b78a488a1b3a144a144cfa07641ba235cf951f0a03021e6d01f094e133a06ac0d5079a297452381010ff6111466843cd8ffe2972166c221149d035652e87ff01a9088652c8a57145a294c4fb8a4b0d8a195428640d594ba292406a82cd14a620dc2af87f5065e0c1c06a822126ea413c3568adf0ffa293c3fd81010db20f342558a4b14b2295c51689f7142629544e280630026453c44e8d1c879b2b7c2e48434859b29743fe8a4f059a142452642cd94ba292406a822114a61ff452781010ff6096c52685f314b2295c74a8a5484ef30bc9db425b8c7e1b645cc86368443294c1928e89106e040431f82cd0c7205b43ab927a81ab1ff43fd81010cce08841f9907b1d2e0c9435682a501aa3144525919d032a015453c42218cce1ff452787fb106e0404110943b025217242b286ad0a5e1fd49ba853108120c1c1978055145a040412d85091026199c8ce88ae84b72a8c5528a1b03423ba481e4221948e292c3fe8a4f0ff62b7c0808503044227d45048a0b25160f34167924c84431ff452785030cce04043fd8445106e106412d832f175a1fcc6cd86ad0442018c13b425b8ffa293c33381010ff6111456f8c5704b6413c3768bbd0441096e3338c570a064aa411082cf1b96289438b8b2c8443140c3338a3f19d6331c3478b2d04b6263416b8061163622f4382870705aa11bc235822116051436281850c95bf20dc2b581011b2e26643ff932295b7256c5b68cdd0a3e104c5f747f99a56360c57d47658662291c16c86b9177a1fe20a0c1410ec92b0642787f08fb725fc6178e050fb6415a55bc5cf17312ad619a8fa695672e942a846298bf220ca0e9ced3172e18a43038609086a00e414981d91586074c19a428f851e5022557cae50fc52aae3a68e289517376c7c84a7988322dd478d4a4180ba2c122bec2c30dbe15f43514a1d89da33149ed846494030c8c9c649cd8ef62c2a4e3c311138d272e44b8880938f1b2c0d08b7a93730dc488789e492bb26e45cf895c91ab1db457d4217802613b4497897d1372118c66284811cce10c426282171729179e20c8bb6886b423c46a8d9c87fb0ccc65542a382b2106436284ed1ae22f9c4be80611c061cac151432981e606ec3198329002e02fc898432983761b9c1948e531a650db61b781591a4a16c42d789e913da23bc617898307fa10d46c191090bce0db457d49ad8da61c5c80e903c8b3b1674342405b8dae016a320c6410c860a2a4b0cebb2331215e42b84252349245e0128425046a44fc29a44c7898e32823aacb7d24210f666358cb6815b1d2c41e81e50dae2df41da87548157056418a80ab23fa02b2111c22304420f6246fc5e10b26390a46ad4410311230e26c91988e23481c0ea81d7201600e48bc8b2a8ddf200c523469f937626740404141895a40fc0a0469d8ad20cac417468b846e2962295c07d1b76208c295458fa32614d2295c3272445132e4df8530890700dc019935888570cd45cb43e3979e20946dd82c114f10f363628a5886ab111c740427d80fa0c9c0dd830084db10941aa41e78aa23fb40f3426993ee29247678a1283bf09a40ef424b83aa3322105c0232816099459441e380fe4ce401441c184da00340e041858d6e06143b491391051061635b8ccf030a310c4d341858d6e082c5b181371102232457d876913c2352c12589e913d626745e589bd194a1f843d1818503c6073a125c80f101a042c125848f1611082e32d87691c4a234c13e820b249d0ede3b489d9137a234c3d140b584da02d4211826f060620040138d85076d02d67fd80b524d10ede17e852b1aaa16e41db8483099600d4323864907c6461a1dbc5b90ddd0d5e2a78449234d0d563a6868a86a706b40214349a25e274a164c10b12dd0a466608a5284c7470469342619c6e203211fc7270e4a3282105d291137103d67228a5a81bb112422380dd137e01fc34e81b505221a1c34480330d3e2dc4561835504c503762248447041608fc58c86d90db60374936854b059214cc19e84250cfe2cca06ec447041608fc935835701ba14d408a858f01e903761058449088e109406e8260847f45e40a1926a841711240da91e905220c0c1a48f15060e00cc0a3814b076e0d6c1a992df0aa209842ac855d20d214d41e6823f04160cf211fc40920d2008c21883a3047e1c440ae8ef50d0a1ab421588d51186283246ac7e113ca2764620845b105620b43cd88de8d3b26fc2958291028e052c2a8429180722fa41488ac284c300a40de8303073a0d24130826f17723d7434e9165100d233693685509187112422380a100fe14c42a580dd067a47a206ed26b02260374181867f163116660da85988e3f25fc461425788322ce43388257275d14fe10493a286c7289c50d8a1d0cee288a104c3630f05017e2f9843d0ca6284c0d0891713ee004c29f871f041233ec285805f082e1034169898d119a258446a81fa9347185c516444f889e20324c4c6c90daa28824b8ce371af9257e8c9910520c523ee47d852e928f464c5f548fb9cfa10a23c4c78927b123e63948a5291e71afc56848dd82c6025c06448d9a43a49b40644287a43a0bfa12ec28704b9230e6c18d7b1ba522ae2818597170112362d085030e523ed440689e31242333c24647c5837a257c34447ab80ea037409147559d7e)))) (q (q (ReplayFast.packedGroup 6 0x293c2818a4714a6244c39a80c113ed0b36041803b013a145407582cd149d0e86041803b013a14540758a4f0b4220244f490cb1eee098412c8803148e4fd42db920b1a320dac5e38733139905c6110808300760274420851501d6293c2d08503133236b40b8809b813609fc4f482cd90060b2e8568f7682e305c4304864f027615420b8c0390c0e05c2110c0830076210404e851501d6293c4cc803304421d8c41490570bc229342af8b871d2e1ec40b842218a2a020c01d809d01d6293c4208221064a35fc15d82c70f9e1c540c842c78c8613dc7654221806600dc041803b013a21044cc82210abe0a242f0916b078a1542144d3ef100636aa110c2210076020c42089990a2a027407586b304e600cc5278191058e0a2426f8170858f00ec041809d108236b462a851501d6293c2d0827f13d23ddc250825914a61ccc20c923b12a63104524845b21da34ac2628b0a851300ec041809d108236b462a851501d6293c3f7827f13d23ddc1ad8a530a064c0c3c7427f949e168434942218a2a020c01d809d01d6293c2d08503108236b43f983070136064438a87cb053a200c52393f514924bf45da41918b42140c8658be313d1026e62a8e3714a631ec04d8ace81e700e427a8607136102c63039300810700ec0418845051200ec041884501e620240588191175a46aa0c8c0b101e614545168183148e201452788031c6e0882058c0f3010600ec3dc80b1149e140c1d040b181e6145401d80830f72211407588051cea291c1838801016238dca0d40838076020c0c88841058e1eec2af827f048d0b1e01d8191108228b407985150ad645046f880eb18aa29545298a4f0ca6140c2d08639102227a420c9204832328b4079880900762964163856b01660b2c4028a4f03220ccc7aa853e859700ec0798a2d058e02cc2b588090a2a4c4c1998f551b5603ac10442c794b202dc163880526ea294c4fb872900c6224a163c809149e140c2d08432810728b4041803b058e02cc22284a0858f00ec041856b01e638dc42091411be231545298a49223e284a041c0f30a2a00ec163827f149e03ac4028083148e28b419a8183177a3a1a163c0f30076157c4758515088a38dc68c8805059903ce01d848d149e1684292855f0a86296407982c727de178452a8a5722d610c416542c781e6149401d855f0a8602cc1e0863f016e1b9c2468a4f0b420b1c4018685148e06544d140f3807614942af85430a2a0f0431f8e2b01e61b9c059848d149e459c89484910d42158c3c491791e81158e516856313ed0f06292803b0abe150c05983c104b62ad21e0c5250076157c2a1848d149e16849918803078227a4999880c878300ec292855f0a864c8c40194050bc245ac2188345133a0f0207ec5a10a0625a44f480fc8a4b123452785a10a0614542c88525149a17cc9db895b173e25247bb80fd81fa20322c8c03b0c7e4cc413f456380c639945418a810e32436a246c03b0a2a03ac2468805148e1b642928b8727a9149636c863684b71b645cd825a891b00ec31f8515100a291c075848d108239d485784918db239c473981ff08fd1236402803b0c7e0d1e4008a7284ff28b44fb85a1149234044f48c99149906465268a530be61234509418da1721472093c5e5124220b46c18ba90b0604bc48740e39052278c490882d1b0616042c1812f0982243a063d42d007100ee28a8a510076293c4028a4701d616ac06380e31f22376c6d593bf2546371c9f289e913c620ac91588ef11fa02dc35d8a2c818f14540638a510076293c400880501d61b642d58809161a111409385e127ca0634343834724d24d3c491923f1b1a3f94415859313d64c641d193f5137a158c52c8a571bba13b458887a514260a740dd832f248e0f920c6c12727ca14540638a510076293c40080eb0db2201452385ab081206347c89335235a27a44a88525245a27da0c6ca51024e17b49f285e10a2a031c01d8a4f100203ac36c8809161a20145238919195e0e544d78c690892164c9cc803904e6296452b9333142625745884127807638cc527403b94a2179428180c70b56049c01d851d08124e8c7ac93ee8077294406381270bca140c28a85ab0db220a43b18e730d4a10c423f818d00761c542c8403b8bca360c414882d0a0616ac6f291951abe27a44f189ed098224844c18583025e00ec57d403f807e03ec06c403b8ec61a342f285030a2a2934681898b0a3a29648b0803b0816038c38088550f3a28b2093c5e50a0616ac4a68951124227a4406881101fb09642c180fd0b02124441688291b0604bc2608b0a818f29442d5827f149e140c2f280c714a629542838c7f129a25446bd8c070e661cd44908b09105a360c2c1812f15f5031e528827f149e049c2d580c7032227a4349c9510a0f368c529419190861b7440682610e2a376c3bf83fb0f924c5434981db03221c4a063c0c70a0e2962063c5e50b5627a44f689511306340c06345079e0e294a13fca510a2a16ac0758a5304fe038c283427f824e294c52885ab04fe141e5b08a5884ff20145458a46824f294c52885ab024e293c41b89ed1306278c47e89e912a220149fa8a4708323c8468c8e0b0a3a14943ec850714920d8413f41278b56140c2f28a531b4625345b68951124225f44f485830c3e2034408812704b241da41bc515102203ac40292a301c6) (q (ReplayFast.packedGroup 6 0x1b647c58a4d0ffa00ec06a8a5114ba040452c8a4f15361f6c76c40fd949600ec52e810114b2035452a80eb13bd0276525809d007603541988a5d06663a9c07e40fb949228b452393f526ea11f204eca4b00760ccc06a832b042102161998a13066229241958a2d0ad21fc417a8a5d010a02741958333042102764208a5901f23362042c32b066203ec5278315010a0272194c803062f111482f431586620bd407d856915810bd617a832b145a0cc452483330613284c0808a530ff6296452b844512050bd62b487f110322ac429840fd9012035407e81978ffa2a6a07ec10114b2202406a8a511a0626044de868b0ff6111207dc10114ba00ec52582f5142615a4527912519561fc45248307065621045168a511d4e166c34789e913c623bc49080fb01fa068452940fd832e06540808a5d1492356452b8b2901ee33f4414877501f903ee1b7862d0c2e0bcc3ec82d10b06160441480fb098203f217ac6e907f9026633388090f2e46ac36287290f2e1854524803b14962024427809913ee05641668a13281e1b84516845f15fe29345cf85ea859b13b42c689c11b15026601d8a4b0132027c509843b14590a4652a8ae905220a5452c42c792fe27a46bd861d101a20447788497237d0aa63a58fe30dae06f491942a5862e504a146c4f509ee211c28d8b31171604f40b68be912110a2e397901a85130c6c77f40818102035213fc75700f614ca11dc0791651083e1968e1e8413276c4c18baa83230b0c969417182de17242b3834f197e476c298411f87ca1efc1f440fd9906278c490882d0752360c1b787f9110222a47688583007e188416980d8816f026c40482d90076292c14485e127ca153c68d8435080212b42148ea70dce02dc14640e58b5e3a82068cd83121d02de402809081372924040ca5500b2020407282d90aca23ac08f8a4f01fa02dc62a836f14a6284c95b911f17e20684399809b1906169c068411f8aca21043f880c31e76347a07ec0590aca4114072c0b7228d020605b80590aca20240409045070a501409482088103039405b8e3715fe27a44ce899100b2315407e8d13144a02047a440fd958e020494f40e5816e38dc57f89e9158a03945118c55124d039605b80590aca0b64072820f11d503961c28a4f1012111482b81290f0502de02c80e501fa02dc52a40fd8dce2bdc01540b780b2127c52c836f00b2127c0728c0314ae196c22282d9016e1c649428cd113d227ac4f789f7148e23bc4d488672362054440289e113ce2fe4527846f08da15fc2bc8afb22b60b4442a40b386de27a4641880f0166169c11f40f9809a238a072ca5500b2127c0c18a4714b2130c50940d1994202ce695846710f9026e184865313d22644477899d200e0bac5ac8d2b1cf1020e8158a8880b3292c01dc09b010600ec28a8059064a49dc4228e9720f61ab40598e2d21d603ac1b18a4f054a03444f489eb12a230bc4ce89bd01ca17cc9db40e5954a2a844ff876908d5034628a808300b20c9401d8845016643ac0758a4f0b4238b474b809b1eee432c1ad825905fa06f4145816d005212240688aa5154234dc3b48467154620ac94486ee81a31454041803b00b23a5c1928845016643ac07582a5149e17cc13b80fc8167294c01d808300b241ec3568e9724ee0c9404d85150166293c15285a101a2111437a8d890b423ddc865835b0e52282c55284190f1e17cc28e865315b62534814916081a3168406890cb0e52415c55240d193d2254407240b380b2200404d80b3132229648488a5681671454041803b20f61ab474b8325013627a4973835b14ae4aac32a878e80b3026c40480d100b2293c4028801016627a406f92e68167026c4c88a3680b3020c04d803b023e02cc2af80d11012140c2d080f913d227ac4a888d1137a05c453e8ac9140a14741cf8fbf081601640308191212a2dac56286ad09aa119c6958bf905522c2a0c8cac914fa315c51092d7062a004c86f8cf102fa030442a88350552231c3b78eac82e316846d140f98b42026c068826110064552068c09b14b2020c07c86d90a2a202404d8329195e26bc23f81bd032a00ec825811f0abe3a441ca80b105f20bd40c88a4f0a061684068880302e2291a068c809100e08ec2a8926b0bc203442c1894113da34dc52b423b8a7a45e48ff8b1905260d620c8c55f0db220045e986011d6d047e04d811f149e20141a340f99492026c52c851501d6293c2d0808301360ca407c8803148e3034668417193ee284c4318a48823f026c04ec4a1059a111204dc0830a2a00ec04e80eb149e026c2a1913b0dc6157c250876304764fbc2f993550731026e28a8083007602740758a4f0b42140c42089991b5a026c5c983251afe064438a8e3704fe25a44f48f7706b605c417f811f109105c601382c11b260b1c1d19294823f0d6c42088031962291c0b6811f06860fbc2f087c71a69026e0b8803b010602742af851501d6293c2d08503108236b404d42cd900608865238a49139e33f20b8c221010600ec4208dad013a31540b884f5007204941d08991059a0f044018d9b1926294a1e0c03b0a2a020c04e80eb149e21040b8822109ea00e409283a113220b3486589e312a226646d68a470a06294c4fb8a1314aa244c7c480c0859b38dc4018e37074200ec0418841133202741e089e305990f064a8851501d6) (ReplayFast.packedGroup 6 0x2044fb801314ba035441c87fb14a2295c22289ad14a61b645a78ed309b63b142048527084a28745be8d0c813f02c40488a5907e6294406d8a4d01f6024452c80b101b629341f993e514a213b404089f7064a00ac50986d30026027c36c90730dfa10c42318c4112622efc4c089bb1b0612045ca409f8122296405880db149a0fcc04f8a5081b70fcc52883250056284c369808113ee156c7d48b7714a629743948411042e293c8978f1c81630244015808101d6035401d8a4b0aca030c06d812901621b647d38039066a2c7459f8b69189e3a6471789be8187035401d8a4b1012296408886d902aa1d64061415582aa2932088ca4d022205560bb8a4e8223020401580d50076292c50989f70026202452482ab159a3fec20488051c32037c9fa891b077903ae0888a4b012229640158a1301d6294c363809914ba2944524808113ee0b340a8c7fb233904460758a53012229445248a590056284c04085e713ed03ae048809914ba29445248a59010200ac50989f70db21ff404e8a4b153632ca04ec09914ba1fec2228a59149202044fb8a5100560274509409994a200ac0408acd1492296450989f70076292c04c86d9002613b427e8763013b174c11b409981322942048c02b02022c8452e803b1496014c01e8161010b336c18a40538202297401d8a4b19b61b74015805303ca39cc8c18e7f041617c477a87150202297401d8a4b005602043c9855b149a336c9f2805314a202141dd8e55148e201452787490b36038c6f24085820200ac509808103ee28b452e803b1496336c52889f714920db457f402b810227dc042802b14a202449f28a4d013a29640808daf1bb629745168a4906de05640758d2481f7297407ccccd1cc50276042809100562944526809d14ba4b745248ccd186602de3778a56813b1e5c0488a4d0056294404e809f94a61ca4208809e813b02143cb802b14a2024452693e5013a340c3ed809f813e293a04ec59b149e02749fc409f999602764008444812300ac5288085010227dc04e8a59020236bc6ed8a5d145a292401d836f02b2292c0488805149e3a9c8fd409d80560214370879708be292c01d8a5d013a4b74524409d80560214370879708be292c01d8a5d097a294c528808113ee1ffc5238197054500ae04286e1010227dc06a803b1496159466d8b991eaa425452c8a49060e28b40158a53160227bc433815101aa0dbc04089f714b2294c58089e911de46c44c887290076292c09486c5149a0fdc5fc819b177e2bec42a8f3f081a19c2015c08501aa00ec5258565212a1b845cc8cdb0102005c015809d01b602c438881df2326251c8f381d303cd027604286e101aa00ec5258b990aca4254516808113ee29247aa830700561c5457f89ef10ce05444f488ef06de336c52c81e1149a092c5fc8bbf15f6230404e85b9232614a43a28444813b199c2b2840523ce14c4168824500aa5042042c09d010a294406a8565208a20248d581110c66026c516408594aa027c6ed808512ed027e05b861527ca027c08093a2813f02dc526809f14ba03ae2cd8c65149d02de04f8595013a020421a409f813a02040758a5d01f2027c2ad815501d603e404f8a5d013a175c1cd809994a6026452c409f810227dc07c8a4902b202dc30a93e5013e293207cc0b70c2a376c0428a5927ca293469893b6816f185452a80b71bb6296404280f1a7ca2fb2042c32f013a156c0428b96816f03ac52e8615013a020407893e50ab602dc07c40f181e203ec5264155816e28b207dc09d0ab602044fb8a4902b203ac52e86151a4a0dbc07ccd49145903c604089f7149205640758a5d0a721d24692880501bd03ae30a809d020220849f293a2813f187c13b897e813b292c0758a4f0076035404e8a5114ba1ffc5e2409d949600ec06a8a5114ba0cbc7ea86e914b229540aa80fc810b1ba4373832f16ee46aa040c09d0ad203e404287eb013e28b40408a4916ee210c07886e71eaa46aa078c09f145a0204524809d0ad203c407d88030ec903ee04280f10db2294c04f8a2d0102292404e8a1308a2294407c884314b2295c22289ac81e3027c5168081149203e44218183148e200c07c80850fd6027404f8a2d01022924421856916ee46ac2288a5114b229743568a5701e2255c527409f813a027c04e869d14a601f407c80850fd61ab42b486e91eaa296452a8653216614cc2ca852b081231f452e4081877603e404287eb013a15a407d86e70dd23d545298a5914aa0204528809914ba0556410896a81f70eec07c80850fd602742b480fb0dc63e9c52c808114a217644b68a4f1a8a37da07dca1305b2021435680f914a60c2452e911f0876175452c88410629021604e8569010a1fda07cc2f514a202746d28569186e28b49b28a130fea0c1c52487f101f2297408087fd14b2293c15581550db2294c0d087ff01f50556080896d14b103e604e8569186e28b49b28a131b4a29243f8821114aa0cac3718a5902aa295c07c86ee865702742b487f1186e4d9410886ed1d360bd418acf910ddd084604e8569186e28b49b28a131b4a292410887f085eb02742b48c37145a4d945098da514921fc406a808104231b7452c86d90876294a04eca4b0076297404e810114b2035452884ed0422293c54d8ea70c3a253c2834211949600ec747409d813a292c01d8a5d01fa))) (q (q (ReplayFast.packedGroup 6 0x1c543ad880d1bca506c03d81690b2a039c527405395de09f48ea404d85860f9c5c590a9027a2c82023c6bd083900f61298b088077194c5fb887b216100ae01d802b14ba040452c80d514a200f44b68a4e807b00ac52e804d0b8600ac52e810114b20354026803b010210d404f402b80a6013401d8a55101218c401e8801007629540298081009a011c02c8595086a29340158a1314a629245f892b7149e16942d38f5b17f9011e023803b14aa014c4048631009a185401e8a530cca00ac50986b501020fcc5168801149e0214526874900bd02160a0843480b3011c01d8a5500a620243188841009a15943fa8307007a294c0158a130d6a194c04089f714924adc4018a4727ea33f466880df176a3a0c3bc89e913de04b44c88867197a0a7a023ca5100a6013401d8a55101218c401e8a530056284c04089f7008e293421a81410b2a292456681c30ddd011e00986b5087a17a4665850b180e1dec4c6897b113624b47c48cbb1f92011c2048ff1178621f40a98fd3026616547b880a480a700ec52a802b142602044fb86c100b2293421e805314a24f946088a590a1624b47e484091eb24022029c085145a00ec026805300b2293452e8a55093e026c55b86f914b10216040802b007601344fb8059149a295421e8a130d82004c0428a590dc6127c5a58a5127ca292456681590a1625ec44d892d0c3e1f0c2a68fc8810b00ec0268059149a29543cb86771822293c52885650b9e201458e8b3f016a3f5a02cc03b14aa01643718a590ed202444018d19009a00ec0488af700b202143718a59010210d452a832507e61f148dc89de8123021401d8a5500b21b8c52c876900a629740158a13009a1b0452b93330d3e339c92e8e97149102160298a5d00b21b8c52c803b009a020401584350b2a284c52a86c12646200c52b90bf044d016601d804d010200ac2ad8a550fe22e5c02c83350d722e644218a4714b220144ef4059809a00ec04080590312021c21a8d11172e0c1c1928085235e505a042ca490b2a0204015804d13ee464c8dc8a511d4e05641348faf0c3d01665cb855b1a3614cc17c868680a7202406a808102022964026803b14aa014c21a80f080a7202406a810114b200ec0268a550b86277a026c0fd007700ac509808113ee0134524805914b2021436c8a5300a6292c01d80d50bce2942029c0850db200ac509805914b21b4c0268a4900a602044fb812914a20264166815114b9021602c8053012200d404280b10156292c2ad809d14a218240658f41163a2cfc13d813b16d23f5c74c87ed0a5a49a204ec0ab149601640268615013902ae02c8a590056284c04089f70026013452480530a720244092803b14ba03543ff8a51148e030c450891b130202ac7548d71112a0d7c2d440c380b2296401d80d514a213b404089f7009a29240158a1305561b4c00989bd176631042a28cc321be11943378a528163016452c804d1492014c0158a13010227dc5cb87f71496157c01d8a5114ba1ffc9fa85e71f36294c2a2891a810b016452c802b142602044fb8013009a2b345248053145a0cd45cb87f71496157c0318a510f862054450854514a5016602680530056020408086dd14ba00ec0b0842b149501360488053010a29440158a13010227dc00980591072210c52e8a5900761b4c2768a4b0ab6036c516804d08ca118c20484310a662724118404d925e3104026815480b3014c05881010dba297476980588163014c0488033006a02c452986d921d63b4c5c984bb149600ec52e87fb0f2102c60298091010a294452c802b142602044fb80b101b6292c01d8bd116c902c60488053010a29440158a13010227dc5168815149607dc52c84ed0da603ac4e1889f148e260c08840859736157c42286dd1201014e04880350056284c040805301aa00ec5258cdb0aca296406181671d1221145cc91a7145a07dc12d86ad028a052c9898a530e520684273835b1ad609741ac4053810a2974029809f94a203e4526408580a64f945288a4d012200ac509808514a61b1c39481250056284c04089f7199610443b6876f149e116443e88051ff2291a042c03b1496014c3cb809914a2293436c8ccd14ae0214a118b68810b00ac526805314a2333418a8a5680a74f9452c80851896014a042ca590202297401581610076292c042803c8123024452c80810162027c525803b14ba035441c87fd14a2293c54d850309da3a9c30e8f5112fe294c4a886d91726325a04fc51501620eec0488a590056284c040809f145a07dc07580fb14a61ca44e1817714a204a40cb840901c5065e0158a130da6068439484e706ee0dd404089f700263b944ca8997162624d446b89eb1dee07ec40692530f3e417a071ca4d0aca3fec2978a4f0e9216542f980e3101905de04880b1013e03ac0158a13010207dc5168a5901f6294c4e18a470da627dc00984ed113e24d477b8463081210c40bb8a4d100619120bbc55b10ca154a07dc0910162027c0758a2d14b200ac50986d3010227dc00986d904b6294427680fb0ab6481c849843108c624bc620800102ab26045238111a28a2c3a07dc09114b2027c058825b14a213b404089f70db203ac0158a1303ee28b4369801327ca136c0e38ec50812108c2329359125e24dc62084b5173e235c4c08f2703f20a845ca40eb945a29640158a130da6) (ReplayFast.packedGroup 6 0x1f7c4ec89bd04310f6e1d18bbb1f8908661928a5914a61b2407a830704260a743fd8a57233a3ec20c9c4810706296407a81d50c2606540c987fb23a5054607a8481060e50b41ed8219053a0b0c1ee81508c270c946d98e6282a3294c1ad832514b2184c364862114a213b40a8893a8c43294c1ad832514b2184c9dc83570c2f29347e285f31cd10d5e805856106ad184e192860f8d922974306c7291d69138e0b18b20899320fc6dc865088db20f416190750ea22f3c5be820e887326fc58e8ac3045a3f5a11ac5f308da10e42718b51185e1322006c00d24f608d43aa40e98abe03a42b4460b8ffe291a303c8f51d09181631d87ca8c0703840a645278a4a149c014412d908e04b2300c6d71b8117c627a852b0c9917ae19d83e88bcf1b9442382c302ce2ffc8b145dd966213dc4d845db81c212422ecc4091a850a5e42381910dca0b0c26980171bde0a5c10a456ba16e1a9a036cf65084615747b290b3095a15ac8348115036a01b22ebc2ff060606ec19e45d38dae318c34145cf917a1bdc4144235884208d21a1c2c30686141215cc6db0f0e075c15c86a70f9a128434145c58dca36a22e1cb21091647fa2e0c6d70d063bd42e08b45286e1bf22e0c0370f0a42dc35245bf88461a0a077c0ef24d516f638e871b194116ee2f282c68b731dd45d345b7907a426a28cc5410a3200e22d4c98d1dc1167676888748b23164455245938d9e1eda2c8caa30e322aa22c6d3b91a0e03d22c1c3071d464ee22bfcae3064902965f480a4821f0b3c08745778d924f82159c5fd19f2370a02bc057056515d61688e6c809b1b7c02640a38bd2028a1cfc503073d014e36d8052830b1c640c24573a6e61c2a2b8c6071af115b62bb86128ad715dc2ed45698aee201a2b2c5770c1d158e2bb85dc801315dc004400b8aee002a242c5770909121e2bb84868abf4e6452740ef81de293a2add3b5149d15362e08a4e8a8b171452740e181c2293a076c0ed149d150e2e18a4e88f311e452745418c1a293a29fc605149d14ae3018a4e8a53180452745278b7e293a292c5bb149d147e2dc8a4e8a33182c527450b801a111c37e42af89520aba026c32100990f3668883cc87b70f6c28c40038b42000a283c037185913fe1b4928888c3211c23044fd804a1b32273c02515d913963ee84fe89c3157483644db8aba025226ac40120e1132e75c8324896f1b9425b42898daa0a22262c31b18b1130e36a8b56861b0c3444544bf907e45f2073c32301cd12f619094288977159c6e844b5979e4b52250c40124ad127e722841c892f3ef46848be513a6276c2d885af173e260c7938d831fa63dca248c593149d00f6276815b116622d4437801509c211947e884930ed600f2247c6bd10a610f44e889591ffe023c3bc877b1395123635b869689171f343e482bb07ed120e52e8291a0922032036d26d00d902ae148937a805700ac055415580560552240c02b26d103d601580f488fb00ac7d6446f80563f82235c02b224d117e01593de88b700ac538445980564a62228c02b12e910ee0158b46886b00ac97c44338056345a215c02b0ad90cf6015833c883b00ac514441180562a12202c02b15b10ce60158338866f00ac19b433b80560cea1fec02b15b90fde015884c87e700ac57043c5805615ca1e0c02b154d0e860158570873700ac2ba439980562a5a1cac02b14850e160158a0c86f300ac378436d80561baa1b1c02b15950d7e01586f2868f263c297840923790d0e10a832d002d0cd64df8fc109950cce86c8de514cd0cc65298cc114a90cbe364905a85370a6c913432b8056475452d43258056296a13bce3704ed0c56204911880db01b493542a18a3a147c0308c0e85373d94256824b2266427484f91a284bf00ac42583cc84470e3c0c7c29b1239023628482a1117e02344d3870704461c120b9c18f04bd02f605e81728613167426d848303b50bd603a88da85d32eec54442cd8ec6353a151c4b120650a86284848b0a8109ee5cf8de484ef37944078a3906de29ea134c9b910fa09a46bd8fcd194109a6941825da21a37b212dc3a5179233f20fdc6d103f509363ea866d255d092e03e92f6847b0b4c42c423793a62e7c43988288453139472f41a38832194c3588fbd09da311c9c589d313b206840d1819b18820ba42328c910b524882113c5af1fa2189210bc1071701007612c890713560de400e81071aea1cda108c5af0e4a349a0fcc72706d227920fbc6af1801074e4e98bd483871f8c4e98bd7173e1e640d08ca1284a39bc7a641979fa60f0a0bbc9d9133e05da0c4c5591fad05de3b48bbf087a25e20b0c01300d5055618182ff03764f120a9c7cb0c5e1f320a0c8471c2a1d52096c2c3045104a64cf81118d7e1dcc32d8b59207634ec09b890e82031c1c3848661091e12fc438402d907e2df488a83e702da00b207ec00116fd03ee161832107cd03e60148db9049903c65d784ca81d70bec29840e782de159c1a78d2916624ba400c40e3a04e21f463640db8ca62d6460040d58b2a12ca065c2c325d9030e0838f0c800f001c45b40b58fc6274487187e9161502c604f835881571f8ca0c40a59642460a04fc2930479027619091a8813706bc36d916c813300942ac85bc81231dfc3e6408593b6260c1048f21121d02061d7890f12222f7c45c8bb080bf2f2c104871e80b3)) (q (ReplayFast.packedGroup 6 0x4ee41dd83071f8e1d2c3e58fc50ec6353c528830d02de0544976402d864a3ef441889db1306274c5cf84ed057a3844793882b0bde1dbc1138f72802b005419286cf145a00b452e8e2514ae00f44e980010ddd00f63ef8324805b094c00ac79701ea120418383a300d200543fd802d1f8a295c01385cd0ece02fc82f4015802201a419286cf145a0c4c07a81e109020eec5288fbd09da27644ed89bd1882260c16d8d0918260414095815b007a22d452a886f0db6333c00a8a5708ca1d0485c42db94a20eec0d142bd892e0c92034c32514ba1b3c51680690fbe274c0008a47199e33a2034c3250d9e01a43ef42299fae01ec4a341c586fe0e047eb406994ba28b44e98b9f1e4e000409b80f503c212041dd806911a6015c1d7890b11c901a64138a5d145a274c0008a4713b226f419286cf0f2e1e8c4019332809715848b34011864a28b49dc8481060e294c364801100d22964114816f057a0e8c1f483e5107e0a7452e872906ae3ef402589d9104e3942025ca5d0e520c943648fbd1276274c4ed84e9131e2e7c0e28d8305ca0b8c16d837720f219cc650812f02661f540258e6e857b0c949dc8481045205bc0348a590022294c36480f505ce20fc969829d057a36e441287151276137c17842e7905a01a452c8a5314ba1ca45168e2514ae0b9c098921f0ddd0b9e192806914b228b45298a5d06ae1b2407a81e109020eec70082e686af0c94364885f0f310b9e415876f178e21f44728afb0e521b2402b87a909d22c241bb8eb484530c940348a590022294c3648a2d062603d40f08481060e29447de89d313b22e7c4de822905ce297441687291a161e6470885ef191e3282114c3a304510b9e0348a5904a7389473142299f7a276c4c189d9137a13b436483bb03463424609814f020a04ac1f2829d12761e9c396872b0ede08a20d1c5ef0bda209c3d3825311a63732034c48107760c94516831327720c1c00880f505864bb45288a531b9201a47a98a5d034608962f2859b00bd068e529832527720c1c008848101ea0b0c6e489d3145a01a47a98a5d03270004069cb0f148d01a6529832527720c1c008848101ea0b0c9768a511b92276c4c189d9133e274c5cf8a2d0b2a01a40a7816317be187c31285ef09be034c6248a5d0f32203470882610e2a30043c08c3d14a9034e2408325277205a42ca80f505860e8c1ea80d3179e2d3497840d394ba34bc415406994a60c949dc83070022120407a82c325da29446e489db130627644cf89d3173e28b418983bb07ca0fbc1d1883d14ba2f0c5e382091056000468587991c2229347b98763148e300413983b314aa47fc36f86a280230c9452986c9145a4ee407a848106b600440348a590dbe295432980d314a20c340b7815114ba2e0c192884702de2f042f087e70c9a27c42b084f5255630549ba906082a3211c5be839307062f3c80c84f725760f1c84b814081a729540698a550ff6295c6f08fc480d300441ad832514a61b24516831301ea0784240879706da1a340348a511f7a13b44e989d9173e31040e2838326ea291c0a885391dce382c813887d110221ac495801508ca118c4db844282a3291c1928a2d14a23ef44ed8983062612041dd93e518263f747738e0b117501a63cb832514a64ee4240806916fa0e4441f9019017e05443fd93c913e105461928a2d14964aac2bb82e70c2502fe240883f064a4ee40b780f50ac21324480864b09e200e42f082b71782160a034c32506b6183c529401194a602fc0088a5923562954516832509022df403490190ba229440d18a4a80d3295419293b9145a05445268cc113a6263c0348a510346292c3fd88892412295a034c481107e01a20a8ca55064a1fec4348a5680d30c949dc848102de158432585e117d9004652980bf14aa194c19286c9277212041dd80f5060e1e5c16180691f8e11b45be839109be129c2548df922021d8c00889b5087a29344448a4b08321194497892d131e2cec59c8de30d2d01a607a848105860c943648a2d277229740698a51061a05bc4238069182a291c0008c4481a729741ad8325145a33044e98b9f00022044523859b161d02fe5298325277203d4240830702a2034c0b7816302d20f841e483dd14a202fc590866b1bf22f3c08c40d382a2294c19293b901ea12040c98a5101a602fc5c283a301ea1204161835b064a37244e98b9f044a1bec5be87150e1d089607a848105862d346fc40bf864a00441ad86c92772120452c8fbd09da274c4ec8b9f188207142328b7d0812106452585d1017d034e192801106b61b249dc8dc913a627645cf8c4101a6296427684650812106452581c5104602fe29a80bf0a5d034e24083df06b60c943648a2d107a297400080d3148e295c8a191c48327294c19280f509020c1c0c982b703ae084c8da8357044a160a1abc033006e2c62112c48101ea0adc019803706b60c94364883f079629743c580d314ad064e1ad832514a61b242408193107e211c52e860d14b1064e0a88011064a294c3648a2d277203d424081930b1a0b0c03483a3182a00e4523814b043219344f884df09ee292c5be841914ba1194000892e843332a411242058ac215420c9c32514b20d6c52986c90fbe274c5cf8193038b375452e4193864a294c2408151277203d41c88193038a0d5c52683db0b0608141928a530d92) (ReplayFast.packedGroup 6 0xf24008937514a6292c52b865528690f267e2807b14a6292c52b8a470a0619543648c47065e15dc41687df032a15ec02a89d30606263c47f835b192a308468c42e196da263c0088a531496295c51684190caa1b2428185210cea0b8484342b9802242ec15c42a9a1760aa21e1c307002246a415c43bf8d92294a1cfc5290a9d0e5e1e1910b077d061e0c381ce8727104c57e43898a7e00e21abc7fb06ae295a1aec5a318690d5e3ff8a648627296452b9091149509fe5e785c9202a14bc08b90650ca210043d686a2847b3574551418f85a208f209fd02b153901ee7e287ff00f60b9a086c6c9157102be33d827e80f70c94057813f021a063c2e48f6f00f628b2086c0af0ffe4fd409f818f1f8a159c2e490430a6201ee3ff818f26ea20ec008805500f62f3c65b835b1b42043435690830f9502be19287fb027e17243ff93f5031e185c44484091ede015418984250ace36ac9a385e10ae213ec057855086274dd4008845f145a10d4086835d2636389454042e394ae296414ed06b14a504fe14e87ff05c620ec2e4818f229a156427e83130e96209408e8523027e08c47f184f522050c4e2ac85c90a5e20ec47d8401119d0b8e9fa88a51f890a763fd8fc5062e063c8a687ff27ea15649a389e70ae217840f3418f831e0e249fa83970ba20a7491382e321560a72178c3a514dd0a763fd829d031e0e2417842e386263f12156c3571f890a760c7838927ea0e5c1ad832505c60e4c41d875109ee29249bd89dd10ce0ef414e82ac8727063c1cb85d1072645342ac852f10360f321c9c18f071207fc7e2439196be19e21c1d0571052179454e418f831e150c2e4837f8ffe0b9a1b6c3a306250d5e75289e6831f1fec0c7420d8ec6417a103ccfd1e2d07fe0ff8a8114ee355c54141ff83fe2a8c5528cd314c507fe2f98bbb19fa4d346ab8a6e831f081c1ab8fc503fe063c41d831683ff081c1ab931f0ffe4fd47e28317196e2f3c3a8875300fe257c17f85350606100419e81ff041a1aa468c8bbb238d0d5e10387ff1f8a4fd4189cb9117762a72186cd9b19ae294a103d227061a45342ac83d90a5e081c46784010852129c78493c92331081e2ac852f229a01fc1ec8f791fae1d5c5dc8425037a10cc17e84e5040e3c2421c8960861b1ffc178cfc505cf2f1452842e581e200a2171c32b05724274855830718520e245a042db9b92294a15cc57f15ca1042129c16f0ace0d3a113c13721e1086601a88c284271a24688830283bf01fc0ae86db16de10942118029137e07540ef420f8b42322c1cf420582da0f4c75841af8a4a149c59882c10e7e4b641f741a5883e0b0c33586df108e1f344c584a908a1064e1d98d7282b7112435141518dbe0b0c683918108c22c841eb8609040904ae0a88d06822720f41e492bb077220946de83c681eb158404740ed835e075410940e18ac2402c02588cc805f00bc2ff40bf8ede2352047d00b283d02062e485670a5e10943aa40699052338c30e40598ce219e432c8255275d00561618bcf107a005202bc2511bd6015c65e841711ce19640d28678809313b401e8fbd12761dbc4ea89d30b6216bc5cf8deb04a2203a01ecfbd16ba1bfa00ac393041d004607a8011002a29643728481058601a430a804900b21d8c3e6803d14aa0204760403d80d2120402c8325007a297451683130776214c3b8822503dd020602480f50022005452c86e509020b0c02c87630f9a13342b9405980920c94034803d01ea004400a8a5909024ee41838081193e0162040c82b064a4ee42408163009201a430a803d14ba005452c8011145a0c4c1dd80f5011e00e413980bf14aa214c4e989db173e00044c18e11010217bc41440bf80721b9459082b90916079427c408f80d203d4008801514b21b940478a55187e4fda047c32500d200f452e8a2d10a6353c04740598c2a0c9452e86e5058628b41f2882927ca179402c8c3f14aa214c047c19313a501661ad8615064a297451685e127ca179402c8a5510a6274c5cf80011022291c2ca9049238a109444440598dca420401c8097029a15442ab80ed01c2157422392470052109c8cd404980d20c9401e80f50022005452c86e5277212043ad816900b227a45e5885314aa02fc5268c3f210200e404b80491056353c1d185190c05012600a8a5900220c9401e8a5d00d212049dc805913d22f2c4298a5501ea1b9405f8a4d187e1ce452b875b02d203dc38a82c3060e023c1f283a3182a012205fc481064a4ee4008801514b201a43ad816901ea0b0c1838ccb1786023c69e40598e2a185452e8059090501263bb8775145a4dd4523941b1722241490f89e3105a1c0c09888bd15f601247ce408f860e120407a83252772005452c80110dca00f403486150eb61d343b180bf0e72295c3b88a550eee1dd40b480f70e2a2974516831307760d6c1e5811d02260e044078a4713d227b46178bcb13061f7c7058fd11102225c0478c3f0ae64dcc62e8039019215240a6408f864a01a430a8a2d062629349f2862308a6023a05fc2c30232083c8bb8381257501a6192803d14ba03d4008801514b21b9424082c3145a4ee41838a51061a05bc42392ed025a0e8c8e2821926ea291c416882b0bc21d8c32589f109a6158438a87392556506c4828a5713d21c0c45f403d81ea004400a8a590dca12041618325145a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b403d808500de05c40e98fc50ff620fc2e487ff145a055c5f5855900aa14bc9ba84090446289450a89f3131202646a68655131e2f5c338878d194e1c540cd882484471fec36581a105de23c458988130ce9055e5168015015a01ec042806f02e2074c7e287fb0ffe055c50d8a25205a142432a894b13a626243f24157802a01ec042806f02e2074c2e4883f0d96068413a87d50fb2088c0ab4275802a01ec042806f02e2074c0d086cb00f6021441f85c90ffe1fec13a8a6d0caa07a44e9898f17ae19d433984090e2a14d4412805506b633ca13ac1a11f8a01ec04281710f2e1fec1dd82cf03d21ebc4e989d913a228245eb8bb312b238d45a18ec304ea2a8c2fa8b51122902b63fd80ad06c611bc7e28399072a140c00a841d0c16068467a85a8815b02b47e24223931e2f5c1898674833b305401c816707d1055e4e981e8815b00545098a5314ae00443658a2d05a2292a044c2cf00c6140c64487e50b46167c4e989db17ae3af445182ef1d26067445990170112057c62d40858ff60214056807b02ae088c41e83d482af3f1419280ad00f602141c7801500de1ffc13f9297060e29442f28a1314ae294c52389f703d2195436589d313b616e45c8898f13060f4c0ab8e7b0e42124c33840ad864a00540568a128227176451140ad815a044c042413d8ba631a46a1411380f601bc41e838f0e9620942ca87fb1f8a294452b8a4b0daa140c6a78d530ee210246a18a54815b3f1400a8a1314a2294c52586cb23150216192801500f601bc08987fb1f8a1ffc04280ad14a204f4516412b94da285417b8a6a82271ffc7e287fb002a294c0958113051245c2095c0850ffe294c00a917100221ffc9ba812b1f8a1fec144d3750022005403d83bb1012179488e8a570fc62854977865513a6276c365926319ae2f5c4c18288825701ec03787ff0ff61e5c00a83bb1572287c51c8abd14ce07a4365812a810b3f1452880151f22004403d83bb149617943f18d83010a2e42144c49306f509fe03d838f107a4a5c71d83e2827b44749308d4e825719540d089d313b2263c5eb8d15176619cc1e98d950aba1c841b28a0310f2004c474901282272ae450f8abd153a28e4436831107b100561ea8015051201ec1ea80150e961b9483a82c3063d00563ff83d5022604ac00b827f002a04f4526427f80f620f41c78b8b01f641641468167179e0f1c82a412b80f620f409541138ffe005452683d5022604f600883251f8a294c9ba87fb0a120b8452b411380f620f41c78b8b01f641643ff813d179e044a095c16f0256064200ac07b07aa0b0c13f80150e961b9483a8289063f01ec41e874b09a23b02144c07b107a1b941b3427f80f620f41c7832101f62e2c3ff9059027a2f3c41282fd036e36e4089419b80f60d6c5be82eb0912066c2ce4015802a09fc3fd93ed063d005613f83d5002a0a242e48559229a14bc46782191815005603d816f002a0cb42b084bf08ba1d52144c27f07aa1fec19293cb1b363f1400887e513a6263c5b68a4b07be1c5414443df96da01ec281894b14a64dd42db859519c909fe03d83d5107a09fc2be8763063f3f146a78a5085c319544a589d3063d09fe1ea86df00f620f417085c90ab209fc8ef84f70ea90b86529832507aa0f7c1708fc4880330541f542e180220c7c17089d287bf01ec41e877f0e7619aa127c559049d0f5603783248543292c15089f68793284c52b82f714a90d2e191816900f2033a171c4230ab50b561a08e24855b13b40d140858b2e021214eca69192a2982144ca4b14a628b44fb80631ad101be3fd806f0559093e03d883f0b9214bc273842505c5074e7a5849e81331954087829d115d01be1a587fb00de3f143ff80991496140c127828900224dd40e98a571df629520e9cad107aa074a144c07b071e44aa127ca4714b22bac52b8a590a06284c36882d514a903e64698281051101be7e287ff0ff6026403782d91b3e004452c87e313a627645b68bd7137a292c4f38503079217dc2fc894b148e409c440887d14ae1d9c75e8e250cc616f442c8b9d0d9e18d43d1824f1cf501be7e2809914b228b4255834b0ff63f143ff809900de164c3ef89d9137a292c4f385f701f2291c5098a570ece4fc471286351cf503e62c9807b01ee4eb407c875708124ce2037c06f00f50f6e2c987e486971fec529809914b2359c4e98a4b131e3ce2189c6730e2a19bc6708824815f140c70b40a988be1f944e9898f0626294a003c013098a02a40af808b000d02662e4807b107e185c2ac852f015e109404c82e38eae1d52057c5c90c2e156429784090ff602bc00882e2853b1c5460e41e78ae215640f340af8b92185c2ac852f081201ec3fd922724f61c5415191a51c7202bc14e8a56815f315c5648ad7144e19543388b1703d1020603d80810ace02bc1a54223844601ea1ecc5090f5d0f563a18ad0849b2904177866904990dfe3bf918280f73f1403d837e87a71954391819f0ce50f3620a840b0c0e3282168c1a10a0619543f287af13a60b44169898f16da1e3433a83c9181d0b563b889d313b227144cf82d505ae1dcc5b38437075a18a21e4c5030b4644da1abca3522d2415a15cc52b0f290aa62778f2e80f70c943fd807b0ffe477203dc7ff27ea0d5c03d82b91fc60aa40ca8a490fc6274c5eb8a2d1946291a03dcfc500f6) (q (ReplayFast.packedGroup 6 0x2c3c534403d84fe28b401f806f18be1f844e98b9f1e4e263c13b80ad0a2a2f643948af904e6203c16483771612012401e81c3017e17bc24b427f80de09dc01f8a2d0c2a091c0068c5f0fc2274c5cf8f27131e1e5c0568515259a4b9c13083770592494c24c893d19aa3c4a13bc03f016e01bc13b8ab90b36179469c427795f209d62cd8a50816f294c01f879708be01bc51687e113a6000430a80ad0a2a0b7405b424d8e5e16946934227a49e17e4469907883eb2eec11380d0807f07d401f806f161e28b400ad3f50fc6274c5e58001002908d62ac824c83eb294c11a803f00de29640fa86df058607ec13a87e283eb296403781f50d921f8413ac9d3173e2c3ca0d423594a608d47c8803f145a01bc4c480ad0fc6274c5cf8139101a16545eb82750722335c20487d7229109d6587915884e7342c79a8a1e846b00fc51680ad0a2a26243f089d3173e01bc09c880d0fc2274c5cf8799131e18544f282c9082e091c66a4139848e38da01fca530fc601bc01f8a2d13a627445cf813914b208d413b880305cd093e8a28a50846b18545cf80ad0a2a08d42ac824d1c6e2bfc54086c905b9093636f91670efe16b483f8d6523fe402c8bc8550846b1b2430a868d015a145416e82238282293209cc06f145a00fc52c82c30dbe04e44e98b9f03f6084e6f28a5083f71c5471b80910efe450c73f86a280d3276c4c189d3173e37942cd871500d104e6364861513a62e7c3cc8e0f13a20004056851505ba296405682c3108e07d4406880f0b4a0d6c58481fb0ae2156409c85e10bee17e42a88afb18a609cc01c413985861b7c414882d0ec60e8c8c08d6502724ac40eb834283f71a340a08aa31006298a0fac6df0e2a38dc3bf918083e7274428485f3219a458201fc03f14a507c64ac8509033e089c5dd41d190163caa01fca2d015a00fc037898903a107a669581f083a31a3428a87e11a4e274c2cd800105ba074450a88031449074669385a70fc2274c2d28b9f0f3221e447488cb15fe07a201fca2d015a14540f9806f13121ccc39a868d0fc2274c5e58b9f17ae25240008e0f1612328445381d106de3ee469583a715f617dc41484c11426068467982eb007e1f642c441d18e6a1ccc3f089d3173e383c43c88e9119627645d98bd703a2285a0f8cf4f17c207c20f9ca2d0d1a02b428a83bb131201bc50987350fc2274c5cf8e0f0e6621e447488cb03d327645d98bd703a3068414182b103e6074471a857483a7042408582f280f705b403d4171802605c20e0caf90e522bc44e98b9f101e042c8e690050b4a07047868ca117f234ac43e41c195e227645d989bd13a6263c3618255054e19e43d4845703f5067e0a08f4f20ad066e085867324fe4e4a0b8c9db11462c2443a88b3111e35dc035414192b214245dd90571b322d4414289b282571c5c4e940ad864a292c0088a53145a01bc36487e313a62db45eb8b9f0f3202b43eb812a815b02b43f1412b8faa196432b84030499044e5b38ca520760a0421f410f8d223fac5cf87991e6200044a485f31c1e2eec6508c011c9e21441fc8546815b274c5c487df13a62e7c3cc898f1ade106c6508ee320c20b4c60788991849021604287de811b3e8c416408b8fc627444ac8d99016902263f180858082274a040c5290aa101ee1c0840080df003452e40159c96297a006c3d500f600341c7808501161d2c93d8db9058206f40228212801b01ec042808b1f8a1ffc3fd8615002a0eec00685c9010202241da875500de0ff412787150eae10741ca8405148e0e141e080f7088a004c28482350be60c3c167808d0cc2198c41983ad075618ac43e88b103e90226042808b001a02042e48015122d00361ea83250ffe4dd4008800d002a022c3a5813d1f8a1fec525850307910036042807b011205bc04587ff26ea00443a58fc50ff60054006875508ba158405783c901331b5c184408980f6021441f808b0ffe4dd4008874b1f8a1fec00a833b022620943aa8099021e022453085030255022603d8085107e022c3a580150676044c412835b0ffe4dd40088fc50ff602245128a11143227cc28180630159044e045874b00f6021441f87ff203236e425f82c102ce18f41f383c70771022603d8085107e022c3ff937500221d2c7e287fb0c2a0eec41287550132043c5168a571496140c17b8a070daa0222087c08500f6022c3a5875509ee20fc41286d726d61f4c80583dd028102b608789630cb6044a04cc4f7074210ec22e816707ba4e0c2b6408b864a0214045806f015a026452940ad80f60e3c00a85c9196e32fc5e7875100fe257c0e08302813301ec042808b00de428c00a8e3914261ffc5238085011601bc03d87fb21463f1404c85951b72091425581e913a2244c52b81e913a62db43d782d705410266042808b00f63f1493d84ab00de2f3c07b8715002a26243fd81e913a627444c7891301321ebc52b40998fae0b5c3398671033e303c525408b864a01ec04280ad0b920054037817101322884502819b011615642978409119e33bc218893281170214056806f0336005403d817103a6022c3f2419b802a2622045c015015a01ec042806f02e2074c04c8a3b0ffe29a416787fb1f8a2a7c28485f3140a2b1c51089d313a22f5c4a48ebd1cba25647618ca70cc639240458c7910b2160443a849502af12642614099802a) (ReplayFast.packedGroup 6 0x274c4ec8b9f1882383c1768a9102521bd4163825319bd0bb65b687171ee90b1e50c89fd0d7a2e8c69383751c9a41ba129c3b302ce211c27b814da38a17aa08ac60902ce211c2b080971362192c0a684f7022a0e9a118c60902ce211c2ac834f0c9637148b1418f846201ba0afc15f05da063c45a423183e60b4c05d812a83bb211c2b0816f01e60aec4c383b106b62ffc22e86ad1c7d04ae3cb812b149502ee00a8847041e15640e282310176172c8c9875b058207741ef863d25861d8c41583a3058d0776423816f25da261c1f580392016077205dc559038a211c0c585310072305415d80bb058d08c62ac88470dca094c16183c903163de4298807b089a08c2176cbd513b6228c4e98bd700c630ec68282ed082a09545848879116623140af8c5b034d07ce0f9832485bb0e6416e8f0b07090f262ac91930582172c3ad805d0fa61f2c2688def079218f485e8299002e0fb49a0821506750f268c983c9271e16fc3e984d124da189c605855487cf172c59443df86760fba1eac7e11a4e2e8c4ec836b133e474440f43c7850608ac097c6bd025d0bd65358a63205633b44294267973e219c13390d885a70c9458781f2859b075c8f242c786760f9a0f9c1f3145909ee2b0912918ba0202139c6bd1e9104a650c8a930d7e04a2133d0d5099d07ce1e3806e81b320a441591d11ebd01a65508ca51545019600d85c51559017639c8272802b0c945288069002a1e5c1ea81f30bca099c16882d305621f8c455859713a6276c104806500ba25244c18511123e3c8406c88a90ff1099e2f2868d0b361f8c1638c9d13a633dc0208a3283e701bc107801507aa01a417086d70d1a1e5c0f98c3f0a0e09ec166826684f7179417a8daa83e7166c3f1820913a608dc5cf827b190607cc51a42f58dae079425b8c3f10064204242803906aa0bd41668d6487ab01bc0348b0f0fc6274c5cf83df07a90fde11f90cf194104ae2d085030fc604ac5c0406994a201bc1dd80150d1a1e5c03482c7846e1f8a034cb0f00d108de2cd89db13062f2c2f288291b06082479089b3046e0b1a034c0690fc60f8c8b843f580b6259c77c4069858600543f1820f0dae01a458783f38fc628b41f1c9d307bf000452340e5856200045304015864a294400a8f91148e1f8c401806f27de295c52a89d3173e03944ec899f0cb61dc481d86bd0d2a28b49568e11130a0a043be41298fc204a44ec43dd94ae04445094015802a28b21eaca3114720b4451792a304b64efa00ac06f07aa0054528880327de179458743d587aa28b2108c1f904222c221eac06f041e1b941e382c307a90f662a2854d00510f563f18a5100d22c3a1e4c55d139247821e3c0fd148d0ed61ac8fc317d5083e0568324801b003410743ab801a170a074c00d01d101b6006806c875300342b443a7801a158a1cbc00d0b210e3e006902484bf003412f437b801a17521bbc00d09c105e6006817881bf003406f4367801a2d2208cc00d02310d96006878286c700349674357801a2c7a1a3c00d1fc90c7e00691a0862700349c44311801a4bea187c00d1ced0c2600693e885ef003496f42f3801a2cba173c00d0ebd0b8600683f685bb00341f942d3801a2a1a168c00d14890b3e0068a0e8563003454c4283801a2b52115c00d1551074e00685de839f00343b041a1801a28aa097c7e113a2256481541278a7a1542087c7e11052349c4e9857917b501a62f28068815b294c01e8277007a2954056810f001a1ac43f089d9133e274c5cf898f0ca6049c5228a3914620a848848e8d01b5049e0378797024e1ac43f089d317ae2e7c708837714f62e8c01881a103a5049e35887e113a62e7c329898f054227644cf8bcb01b6049c53d83a91c95049e35887e113a62e7c329898f054227644cf80db22122922056c06f050628b435887e113a60004329898f173e0a844ed898313a227644cf894917ae043c05685151e622d647f58a511c22036c43a88790042216c65085ef1fa6223c46488e1127e20b469d822b026604bc1678539024e0ac452382d10a26200c0e78e371b6a3c7c8de42d18a1e166c239858485631f644e382b11ef9049e08786b10fc2274c329800113a229441dd894b024e2c3c9ba41278b36049a167cdc314990ac60d0858b1f4250941fa885080631ac43f089d9133e446c4e98f310ca6263c5cf82a113ba219c0188fd3075243ec583839680631ac43298b592236036c018837311d221dc5d1410f8506043c037824705121bba150c735101e095433942898d621f844ec899f13a60a141b589a0850b2e7c35786b10ca62d647988c011cf64042141c03d14a9094e423819104a64712087c06f1c6e02b4087855905061ac469387e10b2a0d1c4e9410f80de38dc01e8d9b0c2a02b428a82830d62349c3f089d313b227444c78b9f133e256459b927f101e095416486b116b20d5c08782dd15450a0e037803d015a145451e8acf05060a144e94283807a0a0a142c61527960b72141d3cb0fc109fe2ac839e84ef00348d54273908e1e043e487cb09ea5032087c6530a12252c169810e83870dcc4d040b7a78e00a201fc7d905ae366421f885d15f6381449f885508ea0ffa01ec03f145a09dc037803d08b21f844e98001038500f6516803f00de00f405b81e117b21b0c394804914a100f613b803f0f2e28b40c1803d0387))) (q (ReplayFast.packedGroup 6 0xd64004800b00a201c204ccf2b05be0262088c8b30fc2276c4518d77105220b40538133017d039629480150a3e079c5f5402d805a01ba060cde501c900b60088a2d0fc600b4060801513a627644ed8b9f137a260c2c9807b14a23b9c79389f7142613b473381110bde2e52016c0c1002a0f6c05080150776274c4ec8b9f137a164c03d8a51142613b415e802d1cce04dc08840e5a1962a32060c011145a03043f180e500f504467938e1101ef3b9c57d8ff7161103964e98b9f1e4e276c4c189d9137a00045288a4713ee3b9c36784ed03c20eec87e8b95055a389467440c18fc60eec4ec89bd00f61b3c05081e1018103568e6824d1615030652884ed057a068c01640ad8ac2071406040a3814601ba052c6b71f7a0acc8e88176814700445168a5501460cfc056866700f60eec06a8af313a62e7c70786b7049a3c9c4ec899f176626f44a48bd7030a1da45b191cd105204dc5848ca110f221d44868afb114e10b446283b7039a0a040528ed1091a069c3eb865d05d60bbc23981d081ab2c3c05140c18ab205bc196930f045100be01780b39e4e3c8c8338b08805f04dc4868973005e0eba051c0a31459029635b876916c620a42fc83af21fa072c77e84550d35028e03d8a5507c62bca04dc5fd110902664db84728113292c0518a4c80f7296400ac011002901d653193cd0566123a032c285006b0dac810402b973e3fd470580da8037166c5464015864a00ac19f801500360b4c0378a4b00ca168401a8c9d145900d619280af006a1f8c2f989d112b2438c0fa4065814204b2015c015003602cc34682d30f2e019404d9375015e1f8c01a89d313a217cc0a08b9f0056173c865806e80cb0b4c00a80a10f2e0c943f189d3005602240374035815e0f041158a3513fe2a242d08cfe8057039451940158036083c059868d05a600543cb802b00ca0cdc01a807501ee1b5c3ad85bf013100d600c803480cb00ac10780b303ca006c34682d3002a1e5c25b80f70b96019403ac32526f6274c4e88b9f145a01bc111898507ee07a40f88a76806b00d40b28074806b079436b8b210ace42d40b5875b165200a49c7826504161814556402b8166083c0f2801b002a211c015816700f600d42f383b3029900d6192820f002a0b4c059801b005601ec052833b00de08340b38033006a211c0f286d7016e172c060871513ca0d6c1f783e90f82052c8bd40c18dae16fc77a844b0ad502de3ad80b6814b0c9400d87e300de274c5cf80150166211c169905f0ec619ac38a941a80f7059c42381e50ace01d40c88121096d01d601986d7003248642b386d7165201d40a484ba80570054423820f0166079400d86d705a60294015807b238a17043ad85cb02da261c1ef80390f8213748bd407b8056083c059801b002a0b4c052833b01660054107807b0fc60c9203dc8470dae274c5cf806f1b821c543ad880f02da0d6c1f48c3107dd00ae10780b3003600541698b21108e079436b82c3096e19ac3e885cb02da1c5427a80390ada01ec0eb87bd26ea0d341a184d50862065429a8055018200ac03740c193a627445eb895918e6381451a40a596421b5c35180a509b215b2052c56702de211c8bf8e2300ea13d4052934080370c94107801501660b4c060801b145a1e5c3f189d3022201ba04dc39505ba291a00dc6d7187e07942ac9167003600cc30480f50aa2005c19c8147027645e404d83f500ea05cc0d99193128e00a41d4811d076901d636b8ef507ce1ef200dc6d70ab2459c61f8b2100722c649a5908107ea0ea400d80d50eb61d3c03a894681ab1b5c149932121021a9498a8ef50f9a06fc135863b0769006e36b8c3f00724c84590801b02a6136a060c325002a0b4c059820f02320eec333879701aa0b4451985a10a061f8c5c08c9b13a627440838b6d173e010428e8fbf101a46fc12c83cd0182198c83740d5841e04a430481670066046442386d7187e049460a85e7022a319c1fa8487067606741ad8381238a13dc691812b0eb60352095cc9b0562068416785030daa3222092c20f0f2e046403780fd0fc6049453041298232211c36b8c3f00722c8c9a58175210212847634119908e1b5c61f81e502522c8401c8b190d4a0aec840931500360cec08c41298ab2211c36b81670c12192c2a8919307ce051c9a040b381660c92092c2ed13a504461768a4a8177126c1b8906e816728b452a80bb03e60b4c03786bd0fc22f2c4018a4917e202cc52b40bb83e60b4c0888a3d017604bc51a40bb85a228f41dd833f002a1af43f089d3173e02ec1d98231022a049205dc2d1147a083c00a86bd0fc2274c5cf83bb067e02ec0ee8125946627d42818f77219618d461c91be822307cc1698015024a04a41e3820f0bce0442094c2d3024a0f1c094812a825b1e5c0448a4a82530b4c09283c703e60054107812902230eec19f87970fc6274c4ec89d1173e267c4ac8e0f100604445508acf03e226141fb411184e6044455185f3047904a6423812d10060b0c8e2815f0b9605b41d8812882bf04b43ad802903720a5a094c2c30dca04b44238039096e13d470e917a824b0eec0f982d3002a18541078667031e04942f383b30c1208c408a8129059e0a0c0d082b12482018c35e850313a6276c6448c3b17ae228c2d1840b1e02057c62d4129841e179c0b3884707760cfc33387970fc6) (q (ReplayFast.packedGroup 6 0x48c29a90e105c50426000875b177104164158e7b03f2295a07fc01327f229543b881ee8027004c07f9098820723cc51340ff8002004c00e8295011d03f61b48ca120de026627f8c04811f1af436a8a228027291c3f080990166000404c80130fc2276462089d3173e14e4523801d0cce1e5c14a808f0c2a292c7f985a11eee432c28183691aa6021424d906f16120f548668929128a288c2fb82a881f31e5c076c0a101b3021452540998fc2291c29c80990c2a27644cf8a5503de1dc46eb80d881d7091c99e409994aa291c12387e123a2274c5cf8a511fea0262070c001166200a40de82fd000102667058ba915f6084452b40138fc2291c00e8013011e0264069c7e10167401452c40998002156458e8fd7004e0e2c0de88470eb60b04952827123122ccc21c81e320162ca4296818b22ea1f9a047cbcb077601ee528801f807a01ea009c01d007e007c0098a54803f1564294851f1ef214c42a782190899004e00e803f0a2a1f8452383bb0cce007c04789f70026220c528401380262afa047c9d9137a4974035c8570001007e000803f0a2a0eec3338797052a27dc5288013807a1f848e889db114627646208bb313a62e7c7fa8e0b17522bec43e888d118224944728a1300263f3c03581c9011e007c1b483f10c362e8a047c03d0352404a01fc00106461574417403b8ed24392018c3a521f5007600e806e8057263c4a5895912261ac4329899f08820b5c6cc8c8d23a2044c1c9803e803b294c52a802b003a194c35887e113a627644c78b9f133e0a845ac8a47149a026c6008ff3149500ae52a802b0512291a015ca55000200ac28f931f003a194c35887e113a627644ed898f173e23fc4cf88a305423fac5ac8a47149a026c600888106d62324408810901fe04144fb843d098a1a6401d81871c2500ae5238a550d62023a00ec03100de00749fa802b158a29f40708a68805701bc00e93f50062291c01580d314fd00ae037801d148e4fd401886b1149602cc524401d94a6295400e80310cca291c5258a590c2a1ac43f089d31e620a2404c8e370a5227444ec8c410cca00ac00b89f701ca1ac43298419188e284c0cc865f0a1a40e2072c001108e38dc19082c3051a06bc58a80ac818700f47bb80c31ee900ae0008529108e05bc1918561035e192a00ec3bb14a629543f189d9133e274c5cf898f0062194c35882a100560072070ca8f27962d8c3f0899313a6277487d85b304cd034e54893cb01670d843f0899313a6277487d85b3173e219c3578cfd19a23a2c26383bc815b1c5471b87810f9d026635887e113a6263c3298b9f05422744693880f237a0dac16484131942145c303401d807a1f844ec899f13a62e7c5b6838f14d62984533830914d21e5c7f58cb917522e8c6c7801d041221f2018c06f006247043f08099015a274c4c791c1016500c6018806e81a300040db81ad23260b92051c0010586039c19085590a3603ec60d84f70b8e0a8c075816703164b0c85e91b2806302642ac803101460342018c00103c20e3c5358a690f2e00c43588a5f0fc2039c16189d3173e034c29785952326349c130838b0e2a4b8a069c0010d621f844e9898f05860c843298409237a19d438a8e37032a46cc7c981c7231237d491b40d181324f2c3f089d3131e02ce2ac851f0a5e1024123935c8133026403740ad8146291a053cb9f0d5e00aa04cc099148d028e529828914a902669e5808e80e3366c0388a52811f023c529402b80562942047c7e113a62e7c35789d9133e29440158a54811b000403e92270a8a153425e4081807a2ae403dc59b0b7501c60008b9f131e44bc5678abd054200aa01ec2d900030c94516806f00f61b3c03d803d000212043f0807113a62e7c94281ee80e300f41b7800109021f845d189d313ba169c5cf88671e4e3a2c031cbf901a9014684c87e0807b0004524402f97f22922008cabd0e322afa000c32500de0044000402d875a404200ac7e313b6228c4ec8bb313a62e7c3688009002600540818811020a0424262402392b22a945058e210a1217cc2fa90e301a100565df80130016005458489d9176602fc57d80f9105500563f189db114617f40464001945a000403d80150d9e1f8412689d313a229345cf89590a123c9c707905f1b322c2405f401581fa034a000c011145a000403d80150d9e1f8412683f313a627644018b9f137a4ccc52b880f0ece333c1138e248003000451640098e620a9c40782551c690006051802d0012039403d85390001002e39784e902ae349a000c02d0c2a1b3c3f189d3173e0eec52580b30fc6274c5cf9067116635dc4b9800113b6228c4fb8063014e04440178135178e17fa004c07b014600f401683bb0046002c36787e1049a274c8028b9f145e002451985030b42432c7bb8217237d002e011800b00f500262b88009182a02b2005c015014600b401e80510016060c2c987e1049a47344e98b9f1c1e3c9c42d88ad004224fc4a48b6d1496140c2d08f771702147469b80988017158436d804b00e24dcc005876324da2aca038c6db1f660382028c02d0ac2028c01e80150ae208a4047805100124c4a028c2b5065a1b6c0eb93b0804728b400a802d014600f42b0839f088e02049368449011e002c0c180d280170cb436d82b701d900262b0816f0ae208a40e28019182a023c011822f0066) (ReplayFast.packedGroup 6 0x2a40df8091005a117c28a87e113a6263c5cf83bb006206e4092404988be38dc5638ad700922af2016c091005a01445bf80c79c6e263c5cf880f1b62031c1b08a7d14ea195464a40c794d2195414e40c583d20dc41fb405181220ea402840af8002165428a865513ae066c204861508a1014601680911c6e01440d390a706c22792028c515005a024471b87e11a4e274c4c78b9f101e36c40578a6900a2195430a819a815f024471b87e113a62e7c0d9880e80a3297c5348a671a3236ac81a85af0eee4a0a016c0af07761e5c0488e3700261a34063898912e21f844e989d1131e2e7c018880f06d60da402881a90b4216940168a89033e328204cc001108e0c8c022816f05760b042f883e90072051c29f80c5087601e4124405181220eec06389890fc2274c5cf898f0062004c05789710f2e02640d4859b030e01420d4c091018e0eec4c487e113a62e7c4c7803112e2024471b87e113a62e7c407898f0352294c20c935c838b211c2858dcf09ee129432681671b8102664b8898901f2165404c827b0a520f4204cce370fc2274c5cf880f06d20dac4c792650622195464a819b24fe16e470580991941031e00080130dbe0c8405780911c6e07143f189e513a60d6c5cf8261018e071e3649264838b000400986df064202bc0488e370fc2274c5cf880f06b60714063c84701964ba407d801702ce4aec06341c59c6e0d9c69340af815e06fe04883a882a3000436f8077064215740a8807d012a237426e8564815f02bc4c480911c6e1f944e9898f173e14541dd89e5006206e60488e37036706a469341afa52e0002057cc870002024471b880f06b64a5c05741ad8a6a10249ae41a9812238dc52b8a5306d21f844e9898f021619540cd927f1c1616e46508f4f020900c671b8261101e042c5368a690caa49fc01840af8002005c00983210dbe0b0c10d81950fc6274c4c78091077e02ba0d3c6c914d102be52b90d314a5024604880ae832300042ac922717d6097c29740918122091c0c88220834729847068a688323064404882470fc6274c5cf82cb1495064600980910f2e091c37a868d27ea06444c487e113ba219c5248d19178e34ac4d9827901be0ef20c8c0010efe1b7c11a8c3f07f635944c582e122ee26fc10181fd0601024604880af848e117c0ab87e08123000412386f500261a343cb8091015e1c5439e8d1f166206440d189890fca274c4e88b9f219606820d1c0011e0604ca057c09100261e5c12386f50d1a0644057819d13121f944e88141034237ec54f41a182822a220cec77f0dbe0b0c8c091430f9a39fc2d64191802606344c480910f2e091c37a87e113a2004c3468222831b000436f82c322864692048c013048e02440c6871500e6262410f8d2680e7000468f877f0dbe420461f8d65131600e403988da831b091c0098091031a262452585a10a061f844e98b6d171d061e01e89d3173e16842d385a514c22a3c0c38a18831f08dc546401b8b42006a0c6c77f0dbe0b0c61f918122864dda048c00100261e5c1dd82470122347c39f807700fe26244a381908123004c04889891ac6091c0098091031e26243cb83bb10220d6c0c880010efe211c2ac818d23260b040f692a10c4e0cd4223854e83231f84009868d046e29420c7c013048e16542cd8a51031b0004048877f0ab215c45f5852f1f261c4c14786ab241e40fc4df84a71f0208e20c3c6af02e1024636f82c3046a30fc048914309f1016620c80588307296457c8a52803b0004191856102de408c00e41778bc21ef20bac0df0995054e0a98a6082031d9c6678e25068204020b9c26125ce291c932830f1d920b54592416598ae349a0afcbcb003e299c8028abe82af02cc5234153a00a2a520a6cf99000104ee293853f0bb504d642381670a7e11aa099c7e3025f2e84060412d8666379453d412b82724362044c08914a104a601e8f770b42203412c850314be43b45c0885b0042224449f800300cd04963f08ba125cd048e537899315050486281818c823b021454a40ff94de298479180c2816f48d40004051810a27f2023c00106460dda018c03d14d20a84786401380de295402380130062291a009c013149100c63f183a513a627740188b9f10ce43645da8467005a474486a849d1615011e52a801327ea091c1e74013802601ba00ec00102de0c8c2b080cc8027291c00e801301660142009c013003a011a02ec9d313a22e7c5268a4b0136205c0718a58808f091c84c93430fc227644cf8a4d14aa011c52b401d8026291c00e86670f2e03fc08e805d015e1f8c4e98b6d173e00b482f8a4b0b423fcc8658f770a3a0da424d906f0eea03f202ec001003a417c3b180b702da0e3403f85cb21c214d421181150f5601741d440b78002211c3ad8121084a2cc405b8029022a0b0495083a8824300043ad93ab0d1206f48c980290a6a13dc4df84b308f60ea208ec3bb0fc604665e5807a81ff000400e8295011e00740098a470fc2274c4e88b9f01fe293408c8a4b1fe6205c12385010fd2026c52b810503f21ddc05a41198002211c28f824702221d6c08993ab036a10947188b3516620b04138822d023213d401c853f22e5046642381ed0572191a089c11102121d6c089811580021094211867f27ad044e000851f0d1214d40f189bf09ee11e40f541118002147c0b6838d00fe)))) (q (q (ReplayFast.packedGroup 6 0xa549e587df13a62e7c050807101af291c1dd80d5015317b412380a881ab0d9c02f407180020a54523800b060e023405589d313b2267c9e5824700e1034e000855d234a42cc2568f64815338dc7fa8261101e3b242d783691c16004a016c00102ba01dc07f400b801601ba009cca11cf63012008c1010001002e0008013005a004405487e313a62e7c06a81530b422034005871502ba164c091872f250e1bd47bb825912924014069812881ab004405487e313b226f44e98b9f0016035498580d7101a203c30a810b048e36c429d87671c4a333c367924f21ca04dc25c88d30116221a06ac001005a004c38a815d01521f8c4ee886700160352054c00b0152037c4f240d78016321c22740a9800200b400880130dae32bc005871527ea00046a1815d0dae20ac3b186fd2306128484581da80a30b8492d4011801600b4009801100a202a406b80ff0b261f8469389d30b2a2e7c096819103fd03fe000815d16de09f41a384af002e00a40ef826f0bad02a600080510022002c016801301ae03fc2c987e11a4e274c2ca8b9f025a203c1ad80a9020301f48708aac8153002c06b8051002600b407f85930fc2274c5cf930b1a4e1654008812d032202a207fc0010db606ec5b4807f1de5035e0008051001600b4009871502ba164c3f089dd10ce03569fa817481a71f844ee88670016401452f8a1517f20aac4768d2b01a902a6802815e80a3004c01681610023321c008824700a2002c985880f238636c2008c001048e0144005802d00261c54986815d0b261f844e98b9f250e202c054801104b62922054c001002600b4028824700161c540ae85930fc2274c5cf92870b2a202c986820713ba219c98f819128060e5c04d85fb01521c6400ac015144902a60828ad71506289c39382f1053d01460008013005a1b5c0a6805b03ca00a403f85450a6a108c3f189d3173e01440da90e121ea3bd2028c55b24d6373c24884dd17ea05249ac400b8242002c3f189d3173e034c38a880d0152034c0908715005a203c1ad81010b261f840698715101a091c40780ff00a20da406b401d82de14a42b0801d0c923eac2484101a256000207fc12114b101460698715001604841dd8a6f14da1f8c4f286cf1a8e274c4ec810b173e26f4028409d80021b6c04e40d38002002c09083bb005a004c0ae85930fc2274c5b68b9f0202054c2d08f771a4e096407f8001005a004c0ae859301a504060008121001600b4009815d0b261f844e98b9f02762034407810b048e0eec4ec89bd00a20da452c80d781ae295a045c5010115035e08589d3134a0402028c03d14de29845368ecd0ece4394786400b800200b4009812101ae164c3f281570002014430a8121005a004c06b85930a2a147c088931f0fc2274c5cf81150e2a349c407800b095e051a005c001024200b400980d70b26045438a8d270fc2274c5cf880f00a2147c98f86150a2a14bc2ac815f06d2002a0afca6f142a27e400a8a62822b0004028851f263e00b4009812101ae164c3f089d3173e044430a8515177204f408a813b2756349c4078425028f00a4122800b8592164c50989f70016296209ec0010a6a14c433f8b348277048416241158002147c4df8115254a3de40f182f905f611e432081ea820b1cbc3928ad680a300040288121005a004c06b85930fc204841dd815e80a30004090802d0026035c2c987e113b226f44e98b9f0a2a0eec1628d27101e16541ad810b0276041433d867d0a6a280403f8b7114a2279c2f785af0c3217b4028836904a2330c5374051807a276c4518050820b000401e813b024200b400980d70b261f841628d2713a62e7c407810b06b616544ed88a30a2a0eec09e81b521c21a1c500807f095e2da41738a51020a279a09ec001027a12bc211868127ad04f600080d70a6a114428589be8277000401e8121005a004c06b85930fc20b1469389d3173e203c085835b0b2a276c45185150776091c09d813d036a4eac8708a01084a01fc52889e7005204162f785af0c3217b4122805190ea3284786888f10fa04143bb8050827b000408a853508a200044df81e308f20d5209dc00101ae1a1434185bf177206f40da8425137e156c2a28ad324d614c40a383c4826b1b5450c4121802600b40c3805b02420ea4000813b0eb605b4423838d0dae05342938caf033e066400c8099026a17c401c82bb07d60e8c5c6846a8243004c01686d7030e1e5c1dd868d0fc6274c5b6813d003604cc0c78715024104f60c387e313a62e7c1488187002600b43f1805b07761c5409e413b8dae1a0c98e813a833f066436b85290a16071409d84910ab61d6a09ec08901d3000436b8683263a32bc0cc8c3f0dfa142c09e8ec1075603a42a0849082771b5c341814d108e180429f81670276348c014419980021b5c04e4187802600b4089816180b60ea2089c00103ca2cc436b814d005201fc87080d70226151429a82ff0a62108c191855b078a49ac0a3c54b0df9016e36b814d00b63cdc1bf400793121f944e9898f13b6228c4e8895926ba284c4fb8a53149a10342c385f50332001a048c9890a6214bc02a840913ae28842628a0480a300f45048161144900b60488e37005a117c09287e11a4e042c4e989d9173e26f40288db1018e4c2c3b38ccf0a2a0d5c8728cc50f4215e492940a98b42054a028c02d0122) (q (ReplayFast.packedGroup 6 0xfc215805b00de38dc01284b1094a0b0c36f8df90142034c90e80a9010e494404680c1006a27a40868c2f1fb62932054c00101920f8497b408d8c221242012c0370586001436f87cd094e12a402f8d5100160c1c069803f008e10ac02d8027048200940cc808d0127058c04980a3800201bc71b800b060e101c2188363014609840e3926506921f7a051c9e9185e13aa049c001243a024c064408d8dbe00e40eb8edf069a0e8c8f6913d11be20b201bc001000a066401f806f00160c1c023842b00b638dc06986df166200dc17981cf097a074c0db939b00aa0d0c05c81d7023e0ee440e83a30296050c248800d05d100de0008b3105861f3427c80372576090c60b8169257a00a202dc00105861b7c0ce8d1f00f205a426b80c920fe509a023c001007e0014005830701a60b0c36f8077008e1f343b18b2100b60004046841f08a2417c2a6408d800201f4049926b20be157a02dc0011662327c6b94047800201f402384bd09f205a495d84d6808f000425484a708a100fe000800b060e011c71c8019007e211c0b78561014500fe000800b008e38e4002808d0dae053401f805b15a61d341d480e8811b002c0238a5100de38e40508a470776262404687df13a603540388b9f01510236000800b060e0ddc71c40478002001400583070dbe06641618047011a211c00b828d059a086c3e887d320161dfc59082f3096a2c52046c00b008e01bc0028199060e034c16186df002e07ec91e82cd011a0e6c5258c3f007203942b7917881cb0e6c23e85530a32111c8ff800d028a308a046c0e50002063403b82c30dbe469402f808d00721a848bc841f075211e420340e58002063403b82c30dbe469404686a10aae0ea428c408d8002017c4c587cd137e12a497a853480bf1e1427987cc808f0014005830700be011c36f808d012f025c62e8b210d450236005830701a6023403740d3800207546df408d8002066416186df03f60234005830701a62c8401c898b22ee41fc0eb921d0a0a0bfc0db83cb04823b7a069c0d3088e262c626855681a7000490e926b0abe03044f48bcb05b5023636f8c3e808f05440464035800a1a343cb81a30fbe274c4e88b9f006a01045448a8f034207c435783f68057010400f8a8c800b002c183804715ca4fd40028c2901a602dc1988a4714aa293452992ab1496274c4ec89d10ca600aa069c001065605ec57240058002002c1958ae5060e034c2b080050dca06ec49c8f9904760c14594831f02d605dc41640058016034c572832b00de035c74f8797000a0cc45238a4b13a62e7c020812a800b002c0698ae5065601bc06b81e114fe29f4358800481af05ec00040d380de034c06b800b15ca0c1c05b40d781be295452983670d624ca2069c00b065601945724005807a1f7c4ec899f13a623fc5cf8b6d131e297c53e8a750ca62ce438686af1fe62d6406d82571cf600140bf882d02620d4203aca05063229f2032c29b0001011e03780010f2e002c023807500ca034c71c80a101ce023c041c7df13a2256404280831521034e000806500ea011c423800b060e38e40b78019014f0264976830b07d9026600080e705760b04053852701324cfc21d40a78a560e22032c00100ea0a540538a5514a61ac417a87df13a627645cf899f00c9033641680850be62a22055c0011662146c97492bb053245d2053c001008e0a5405380ab00160b0c03a8847060e4f2c00b87df051a274c4ec898f173e267c407835b25d203ec0b392bb07722fa414c91b3040a06546cd80ad8ce64a7a055c0010586211c00b828d01ca14fc05640a7800201d4023800b060e039c68380cb07462cc429284f7171a10ea03ac001008e211c005830700ea38e42b0816f0032028e066809701e60aec1f783ed16620e8c157845c80eb0004023800b060e0a5403a80a32796068c3ef89d313b22e7c4cf803514aa0a1452940a38002017c16188470ab22c7406880a323664aec5f48167069e469202fc0010ac205bc68380cb00be052c1dc8b3109ee266c22e407580020a54023800b060e14a402f8075002e03940008047002e0a3414a93cb0586211c00583070fbe274c5cf880d101e16541ad864d01f6059c1d192bb077220ac5f48299236608140ca8d9b24b2311c9474075908e156428f827f0316302c297405f8002177406540478776011c03a80d30f2e011c03a80a70cce002c71c808f0fbe274c5cf8a5113b6260c05083bb148e382c7fa8a5523a22ea47e8825d060e02ac123805e8157000403e8301037a0f64000813d05fe0e3408440a7811e1f7c52a89d9133e274c52380a714a501d6000804703c20a54055807514a102ae0558a4680eb00f452a8ba90776002c050807523a2382c43e88f70639034e04787df13a22564038813f157501c65e5801e80bf274c5cf8ff51c16017c2f485ed2766035a02fc05f105216ac92c40478776002c0388e390142023c3ef8a51044a01c40058e39011e1f7c4e98b9f008e291c7fa80d30cce02841dd87971c1603542f682471dae203406b872514ad035e40680fd1021034e038808f0fbe27644cf89d3148e034c55d80a71571034e038800b1c72023c3ef89d3173e011c05080d680e300045238797052a02ac0508071279602140698a4a8157000405589d313b2267c5288b9f1fea382c52a8a53175207da038ca510002) (ReplayFast.packedGroup 6 0x2043cddf0001020e5b7800080ff305c000407d80fe000203cc07d000101ce181800080e30bfc0004067807a019a035c387000101761be800080b306f4000405183760002025c321000100fe193800080570004125835b005500ee03780050076012c006879701420164047805100d62b943f189d3007e2c3a028c0010076001402580590d5a053400680510e2a1d345878f8f060e09d46be4059800a00ec0068797014200c402c805d01b201ae00086d71f3201f40f2909f02a90176000803b00b21b5c7cc8031000a012c00680510e2a1d347c7830704ea349a02cc031000a00ec3cb805901da016c40189cf27dd016e000856100fa3d94114842512a901660008031000a00ec3cb80ed00da015e40191528097000419380b6807701bc025800d0076262457287e113a62e7c0028031043e356a025c00d0076262457287e113a62e7c025800500ae16546ad4057a63e0002029c0010a3e4c7a025c0310076262400287df13a62e7c13a8d5a8093294c0578a56807701bc018803b077e00040bd80f8807f0104525403b877e00c401f8005100600ea01fc001064e2d041ad83bf04ea4ca201dc7df13a62e7c824826080570efc75a400d80de0004191800506fa003417f805527f6495401580310b261f7c4e98b6d006f3dd4525402b8002003419180051f1e0df417f8599243a10849fd9255077602843cb874d1a86023c018802b02de211c4c383e9076603cc041402b8fbe274c5e5802a801b0034037401996da2e7c061400d8002003422f800524aa292c1dd80a1006204742d0850308be001419f87471aa6274c20a8b6d173e030c39890ca801b01bc0008005001a1e5c191925506fa028400c8989007600da006c06f000200141be832324aa292c01f80451c6e003402a82fe808b200c002403f800200141be82c30326028492a8323019600dc9e58b2101a604340e386ad027220344f489ed185e260c01f86c924ce350472b403f8002262c04b921d01dd00de3ef89d3179600da01dc16f108e01144c383e907460ecc07980cd013100de3cb83bb005600c6587800480271684994400b825e1f7a002c00b00262b94000800b060e00c43ae801300de001452c845f14a61ca406f8eb48063004c00290e8804b1adc8fc401d94320c6c4fe40138016004c71c80250062004c002800b060e0284523806f0b26296401d8a4b1f7a274c4e8803f173e00745268817006d007600080190ac200741a5852501c100fe059806e807701bc1dd8a510fbe274c43f80d4804b004c0058e39000a004c62b8031148e01bc012805d0fbd00de04d80e2804b0004002801306be0064005806f148e0c1c012803702de315c2b0804b11b200ec05987de807700042b0801d073e149c22481b11c5e03d201bc031000a0eec3a389d3173e26940378119048e05ca018c013001638e4005830700260064018800102de43e2018c06f000a004c2c987df13a62e7c4b28a46802700140f080310026027401ac03d14b2292c037845f14a61d1c39489d513a63ad42da85b3131e0162009c001007a00c4009861503c20eec002800b0a2a014c0378a53148e296439486c30fbe274c4ec89d51d6a263c4de836b06d2409c802925300ae1ea2018c1e107760014018909900de295452587df13a627645cf89bd2746291c7f991d114b21da401d8f2310562c246f5840f0f4d00c600981e1000a002c1838a5504ee1af4035934300621f7c22d89d9133e4d140528a4c806300040dd830100fe15647eb80272349004e01a809d000a07841dd845f00de294452987df13a6263c5cf80130232091a009c0051a16117c01889e71fea1abc70585ed0026012201ac00514a201bc84c87df27461794075402584ee0016000800b060e00140128ae50eba002c0128005006e00fc572832b00de035c74f83bf006a1f7c4e98247018d00fe0058ae506561b7c2b08dab0bc2025201bc02527ea00141708c290002002c572832b060e1d745a680010dbe262c6b2921d006e0bdc97b40378dbe00dc3e887c9057e01cc0e7403782b613e2012c001000a002c183803f004a38e401b80e702de016c36b814d20e601c43c28b2100f213dc3a68aab1a8610ec2108149243a4e4203cc00102de364c01483d700f24e42038c6d7108e01c427b874d0f9101c600086d7029a2b4a02dc001007e002c0128e39006e039c0b78847003201bc0508307131200d40534037800200940058e39003201bc0028307007e0eec528803708560d2c02d87df0d5a26240a690730eb600a46a18c710842487414380cf09c64b1a02dc08900dd00de000800b060e00dc36b814d20e6044c0f28b3100520a1c0b485bf06da047a01bc3bb13121f7c4e98071173e091c1bd880f06b606ba012c001007e001400583070dbe0b0c0128847006e005c14687d10fa62c8405580770962059c1d0845c806f000442382c30dbe039c68380cb166213dc6fc8f8d1642052c21d4025800a0664005830701a600fc037802514a629441e28037149616ac02d8261101a1c540ce405b9c3627a201bc00103320cd401b87631a9e011c2a680f0808f46940004037800201dc0d291a4804b00fc6db80050332011c0058307007e10ac02d80d3006e009421784a5012600dc0028199008e002c183803f0856016c01284a5085e028c0008037000a0664023800b060e))) (q (q (ReplayFast.packedGroup 6 0x1e00380050776292c00c8b0e800f0eec00680451c6e0044009861500561f7c75a89d3131e2e7c1308595005e001c02a81ac800f38dc0018eb50fbe274c5cf8261021638e40038a56805f1f7c4e9898f009100ae0068847002238dc002805d0006156411885711c7200e43f08d27130e274c4ed8595029e263c4518beb0122015450484c51449004e0068045002238dc1dd8005067e1f7c75a89d31796263c5cf826102162c3c6f285a50026020455e801b87a6026a008c00500ba000c36f80cb008e02a4161807700be013460a8847002202c2006c031008a38dc006800300760a94015802f0fca098c4f289d313b216942d38371133e328400d81e9159d00be0068003054a00bc53e403b808a003400183bb1c72294c017c7e513a6263c5cf8d9b1c6e0034002833f04c63ad4150927f004b042c04d401b9a56036a009c01f143d003600d8d9b1c6e004c00681e100060cac9658d2713a6263c5b68b9f101e294c525810b0a2e100c1508cd700ca418200dc2770dea004c00680030f2e00c496589d316da2e7c52585a10a063ddc4068259003211a4876849b065e41ba00cc7df13a62e7c2d0880d0a061684002833f0fbe4ca46a989d304b2126c00c400d805e006c00681e1008a366c28a800306564b2c69389d313b227444c78b9f133e203c0858a5324fe0a8433980a502fa060445e80250c2a066c2848068804b000c1958d9b14a6000c1e28024805f01146cd80050086065400d800d0fbe274c4ec898f133e02b200dc00d0006004c0228d9b003600ac1958d27004a166c2ac8a508057366c0018ac7251e01d408740259a4e1f842ca89d3062a14ba00dcd9b002614e4006851503c2000c965832b13a6349c5298b9f101e042c4c78673054249fc052885b0a2606044a54013801a00140218195008a0c32008cddd00fd00360228e368007000c037400b807a2862001c00b000600ec1948004801700ec0088593000a002c006803b00222b940128d2700a62abc4e98b9f101e006c30a89d9137a00ac791810b13ba219c01783711612284c86b82ab0eda004c05f402f867e285c04d8f8510063c42015c10b14ea2864145837112dd0096006800b00a600445728aaf0036292c39889d316da2e7c0159275005e022a009cfe9032d0046008803b007e033422f80130036009401587df0a023ad44e989d116da2e7c4ac88171dd63c8c6cc8067001a2922015c0031499009600580531495004e008803f019a23e400d4011807600440068013155e006c5098ae513b226f402d805721ce3c647c240118026016c012800b001a001403c856700562b946938595002214dc212808c8057002c2b380790026016c012800d00562b942ca93c30a6e274c2048b9f101e0d6c06c81950722294a009c06300b60094009406380c6002c06b800300760d94189800d0076016c3ef89d3173e3c8c0128eb516da3bac4e889590a0237cc40b8d9900cf2fe49e7406583020292031c05b004a000c006803b15062b4455287df1d6a274c4ec835b06e20dcc4cf80d317f6036c564405b8076426202bc00313a62db45cf800d00764e8c5258a4d24ea17f4280802f01690096002801b0e3233a200dc03b14b1000e01d801b00061ab4051859280070014005801b0006016c006802515ca349c10f8b0e804b000c00d80139a1e034a001c0130016006c38a800500b600ec00680ab15ca1f8c4e989490142164c587811d0e621cbc38c821f00062e8a009c03b0026015c012810280af0284002800d0076002c00d8b0f00b60474397871900262b943f089d31292087c5d182590007292c2818002804334ac0314013800a00ec005801b161e016c05080d306b6426408e87191006004c549401b803600ec22f8c850062019410f401b8062019401d845f0076028447c811c8017019c0188021001a006c00580c10d5a27a41e18860803700ec02b80670e2a02ac2c9800d00ae019c38a80ab15ca1f844e98949173e0084018801b1746096452580ed0a063c8c38c800280cf00c4010801b0076028422f811d13aa294a015c00d00762b940b24021801a00ec0108ae50062164c3f089d3173e084c006803b00422b9401585930fc2276c4c1803100da0e0c127879b14b100ae018800d00422b9401d8c570fc2274c5cf8213000a00ec064402180ae00ec002803f019a0324015400381422e04083802110ea24fc447800300cd015e00280af00ad0326401919c815f0324057800d15ca0394064808e81cb1f844e98b9f001a00ec5248a5114b2292c1b3820921ce2fe487680f6819302bc072803b000a034c1ad90991d6a4ca4187871910063b22057c0e5001a00ec064807900da3dbc572834506f215142ca8d270e2a02ba072c03b04ed0196006803b00f201947b78ae50b2a060a01ec03d0381038e01e81708003309c00040e183be000206fc5d7000101b6036800081bb0cd400040d9a242000205ec0bd0001035660f800081a74fec00040cf81e20002026c04d000103363ae800081970d4c00040c984fa0002063c0dd0001030e87080008087010c00040b9937e000205bc233000102ce58e8000815f2ee4000407780ee0002055c15d000102a62388000814f4e7c00040a5807a4eba051d3850001026e01e8f0c813341a40004097873a000204ac4330001024e01e91be811b427c0004089a142) (ReplayFast.packedGroup 5 0x8fc818400d806201141dd800d002a002e00f824d0fc227644de89d3173e001419f800b1bfe34dc3b3810b0055007e00d8a9480171f844e98b9f0006001419f8ad714122a4c1268f770016432a00ac00d077600c43cb801b149500261268dff1a6e0024012400d800e004428a8005013a0eec018804500061f844e889d9137a274c5cf8bcb067e007c01a800d004e008c12680151aae37fc69b876713fe286c08590e501c500560018a09002a2a8a013c00500ba000c2b8802f0ab230540138059090a01cc1aa80b925b6076405b900b024d00d6002809d00ba1b5c0f2814d005201f4039800f0b822944340858e801f017436b814d03ca00a403e80c3013a1bf4285809f018e003c05340338006001436b800103ca053419e808d005201f4038402ba1ca026a005c00b012500860e190e700410046008804514aa295c0c28a58802716847bb90cb017611a2008c0110f2e001458787e113a62e7c5b680070cce16847bb90cb04b2006c87684690936004c837401d9eee0d6c57a80de802300440228a4d000a4fbc2f98b0e802300440038003000a292c000833d00560074017c55901660622015c02700b2022200eca4914a2295400187e113b62774433898313a62e7c5e589f717e22ea40ac910904d1000602886e5000209b43ad807d012d006e3f089d3173e2db4002833f0b42140c7bb80851a4e11a461c80198936024a008c04514aa0014003808707761f844ec899f067e0f72006c7e1000a0eec5e5807b161d002e281835c800f01bc0018007001a1f7c4e98b9f0022011413080310b420074547800b1529004600681e1000e00d2006c031002200c40228007062e0114003800d000a006400380030062011471b832b1a4e166c2d38595024a29241b8802103222afa00cc05d0096032c023804300e202e420f8447080e080408d8477094630543c880cf07ca00cc2ac80bc8023001c52c8a53000638e401e8a12800f001c0228e3700221f7c75a89d3173e098408580310b4a05e42d083711526004e0f48ca08023011471b80070f2e00343468003000a0cfc00982a50fc2349c4e989d1131e2e7c407810b006216940088019142e29f400d8a80802300440228e37000e000c00982a51a4e00c42d287e113a62e7c407810b06b6263c2ca85590a5e102404a8a49032a0dc433c8ca103d22b1a009c0451c6e001c3cb800d0d1a000c0188011002e004c3ef89d313a23ad45cf82610b4e1694524801986e232840f481411545004e36f855922ce02cc06e80d103aa359463781ab042a402c8c987b30f6a191a008c031008a38dc00387df1d6a274c5cf82611bca169c55e80c514f5)) (q (ReplayFast.packedGroup 4 0x1f8c4e98b6d173e007401840058012000c0008e390f2e001419f83bb0fc6274c5b68b9f0062168428180411eea432c28e8f7700c20062004c009000204d40034009801a000400580070d5a000c002859303ca003c046807100120cf2006c0011312001a000c00b00060014000808700a202ac041937b095e274c04b8b6d00aa003401b8b0e801b0014028800b0156020c25780970006005c07040018002117c0034001801a002c00386ad00a22ca400280ab0e9a025c08b80010006013c04c806b0e2a021c8ea80d5029a3ecc23f80b1161e0874351902f026500361df80068017001c00586bd0505002e00680110016000c01880130a061684195937b1702274c02a8b9f0bc6037a009cc09000d004600390990016001c0028001011d003e03e8108801b002c0038005010e023a005d3cb000d0026002808700ba000c36b81e510060534014800f00fa170403986810a6614d42e583c4800f01bc00480070016000c195400b800a000c0438e38801301140188009001a007c005400d8012003401880450fc2001c4e98b9f16da199c3cb8011038600540098a928023006c53a4009801a00c40228007002200cc0168009003f070c3f089d3173e008400a8ad680131f844ec8bb313a62e7c0018005067e2a044fd8a1700122a0a00ac1e907ee) (ReplayFast.packedGroup 0 0x192806f000e00042c980050012000c0008e39001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h44 h58 h59 h61 h63 h64 h91 h100 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z4023,Z981,Z981⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨(R Z468 u66 66),Z3385,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u6 Z644 6),Z3593,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2067 57),Z2712⟩,⟨⟨(R u1 Z800 1),Z3761,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,(R Z2297 u61 61),Z2835⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3198,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,Z1725,(R Z2459 u64 64)⟩,⟨⟨Z527,Z3436,Z527,Z527⟩,⟨Z1170,Z4126,Z1170,Z1170⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R u70 Z679 70),Z3620,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R (R Z2141 u44 44) u58 58),Z2759⟩,⟨⟨Z860,Z3791,Z860,Z860⟩,Z1532,Z2335,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3307,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4059,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,Z2478⟩,⟨⟨Z569,Z3489,Z569,Z569⟩,⟨Z1204,Z4144,Z1204,Z1204⟩,(R u7 Z1974 7),(R u36 Z2657 36)⟩,⟨⟨(R u71 Z723 71),Z3683,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R (R Z2193 u44 44) u59 59),Z2784⟩,⟨⟨(R Z894 u66 66),Z3831,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1611 u64 64),Z2360,Z2901⟩⟩,⟨⟨⟨Z434,Z3333,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u36 Z1823 36) u44 44),(R u57 Z2505 57)⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R u36 Z2016 36),Z2682⟩,⟨⟨Z769,Z3722,Z769,Z769⟩,Z1485,Z2256,Z2804⟩,⟨⟨Z951,Z3868,Z951,Z951⟩,Z1629,Z2382,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z4027,Z988,Z988⟩,Z1693,Z2415⟩,⟨⟨Z475,Z3408,Z475,Z475⟩,⟨(R u71 Z1142 71),Z4113,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3602,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u57 Z2076 57),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3769,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,(R Z2302 u61 61),Z2844⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1742 u66 66) u100 100),Z2464⟩,⟨⟨(R Z551 u44 44),Z3443,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1178,Z4130,Z1178,Z1178⟩,(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3644,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2156,Z2764⟩,⟨⟨(R Z870 u2 2),Z3806,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u63 Z1544 63),Z2340,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3311 u127 127),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2483⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨(R Z1213 u72 72),Z4149,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1979,(R u36 Z2661 36)⟩,⟨⟨(R u71 Z730 71),Z3697,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),Z2201,Z2788⟩,⟨⟨Z902,Z3839,Z902,Z902⟩,Z1616,Z2367,Z2906⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3341,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1858,Z2545⟩,⟨⟨Z618,Z3550,Z618,Z618⟩,Z1286,(R u36 Z2023 36),Z2691⟩,⟨⟨Z777,Z3737,Z777,Z777⟩,Z1490,Z2265,(R u63 Z2811 63)⟩,⟨⟨Z964,Z3876,Z964,Z964⟩,Z1636,(R u63 Z2388 63),Z3095⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3181 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨Z998,Z4032,Z998,Z998⟩,Z1699,(R Z2433 u127 127)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3417,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u57 Z2083 57),(R u125 Z2735 125)⟩,⟨⟨(R u65 Z830 65),Z3778,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R u125 Z2316 125),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,Z1746,Z2470⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,⟨(R Z1187 u8 8),Z4135,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u70 Z1951 70),Z2649⟩,⟨⟨(R u7 Z701 7),Z3654,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R (R Z2166 u105 105) u122 122),Z2768⟩,⟨⟨Z876,Z3823,Z876,Z876⟩,Z1562,Z2345,Z2891⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1802 36),Z2487⟩,⟨⟨Z580,Z3510,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4154,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1994 71),Z2665⟩,⟨⟨Z745,Z3710,Z745,Z745⟩,(R Z1454 u61 61),(R (R Z2219 u105 105) u123 123),Z2793⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3858,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1620,Z2372,Z2910⟩⟩,⟨⟨⟨Z451,Z3372,Z451,Z451⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1294 u58 58),Z2039,(R Z2698 u100 100)⟩,⟨⟨(R Z786 u72 72),Z3749,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1496,(R Z2273 u100 100),(R u63 Z2817 63)⟩,⟨⟨Z969,Z3881,Z969,Z969⟩,(R u1 Z1644 1),Z2393,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u125 Z3187 125),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,(R u36 Z1707 36),Z2439⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3616,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,Z2124,Z2755⟩,⟨⟨Z849,Z3784,Z849,Z849⟩,Z1528,Z2331,Z2860⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3303,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,(R u36 Z1751 36),Z2474⟩,⟨⟨Z564,Z3473,Z564,Z564⟩,⟨Z1196,Z4140,Z1196,Z1196⟩,(R u7 Z1967 7),(R u36 Z2653 36)⟩,⟨⟨(R u71 Z714 71),Z3661,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),Z2170,Z2780⟩,⟨⟨Z884,Z3827,Z884,Z884⟩,(R (R Z1586 u91 91) u127 127),Z2356,Z2897⟩⟩,⟨⟨⟨Z425,Z3321,Z425,Z425⟩,⟨(R u6 Z1077 6),(R (R Z4073 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1818 36),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,(R u71 Z2002 71),Z2675⟩,⟨⟨Z758,Z3716,Z758,Z758⟩,(R Z1475 u89 89),Z2250,Z2800⟩,⟨⟨Z937,Z3862,Z937,Z937⟩,Z1625,Z2378,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z459,Z3378,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4093,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3583,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1309,(R (R Z2059 u72 72) u100 100),Z2703⟩,⟨⟨(R Z791 u72 72),Z3757,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1502,Z2278,(R u63 Z2823 63)⟩,⟨⟨Z976,Z4018,Z976,Z976⟩,(R u1 Z1653 1),(R u63 Z2398 63),(R Z3104 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z4024,Z982,Z982⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R Z469 u66 66),Z3386,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1129 7),Z4098,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3595,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2070 57),Z2713⟩,⟨⟨(R u1 Z802 1),Z3762,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R Z2299 u61 61),Z2836⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3200,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1727,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3437,Z528,Z528⟩,⟨Z1172,Z4127,Z1172,Z1172⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z682,Z3627,Z682,Z682⟩,Z1413,(R Z2142 u58 58),Z2760⟩,⟨⟨Z863,Z3801,Z863,Z863⟩,Z1534,Z2336,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3308,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1772 u3 3),Z2479⟩,⟨⟨Z572,Z3491,Z572,Z572⟩,⟨Z1207,Z4145,Z1207,Z1207⟩,(R u7 Z1976 7),Z2658⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R (R Z2194 u44 44) u59 59),Z2785⟩,⟨⟨(R Z895 u66 66),Z3833,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1612 u64 64),Z2361,Z2902⟩⟩,⟨⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u36 Z1824 36) u44 44),(R u57 Z2506 57)⟩,⟨⟨Z612,Z3534,Z612,Z612⟩,Z1280,(R u36 Z2017 36),Z2684⟩,⟨⟨Z771,Z3724,Z771,Z771⟩,Z1486,Z2259,Z2806⟩,⟨⟨Z956,Z3873,Z956,Z956⟩,Z1632,Z2383,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4028,Z990,Z990⟩,(R u36 Z1695 36),Z2419⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3606,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u57 Z2078 57),(R Z2725 u61 61)⟩,⟨⟨Z814,Z3771,Z814,Z814⟩,Z1518,(R u125 Z2305 125),Z2845⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),Z4046,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1743 u66 66) u100 100),Z2465⟩,⟨⟨(R Z552 u44 44),Z3445,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1181,Z4132,Z1181,Z1181⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2158,Z2765⟩,⟨⟨Z872,Z3810,Z872,Z872⟩,(R u63 Z1549 63),Z2341,Z2887⟩⟩,⟨⟨⟨Z391,(R Z3312 u127 127),Z391,Z391⟩,⟨(R u6 Z1065 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1794 u67 67) u100 100),Z2484⟩,⟨⟨Z577,Z3505,Z577,Z577⟩,⟨(R Z1214 u72 72),Z4150,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u71 Z1988 71),Z2662⟩,⟨⟨(R u71 Z732 71),Z3703,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),Z2205,Z2790⟩,⟨⟨Z905,Z3840,Z905,Z905⟩,Z1617,Z2368,Z2907⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3351,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2548⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,(R Z1291 u58 58),Z2025,(R Z2694 u100 100)⟩,⟨⟨Z778,Z3739,Z778,Z778⟩,Z1491,Z2268,Z2813⟩,⟨⟨Z965,Z3877,Z965,Z965⟩,Z1637,Z2389,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R Z3182 u61 61) u64 64),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z999,(R (R Z4033 u27 27) u91 91),Z999,Z999⟩,Z1701,(R Z2434 u127 127)⟩,⟨⟨Z501,Z3422,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2607⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2086,(R Z2749 u113 113)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3780,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R Z2324 u105 105),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4052,Z1035,Z1035⟩,(R u36 Z1747 36),Z2471⟩,⟨⟨Z559,Z3470,Z559,Z559⟩,⟨(R Z1189 u8 8),Z4136,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1952,(R u36 Z2650 36)⟩,⟨⟨(R u7 Z703 7),Z3656,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2770⟩,⟨⟨Z878,Z3824,Z878,Z878⟩,Z1563,Z2346,Z2894⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3318,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u36 Z1805 36),(R u57 Z2490 57)⟩,⟨⟨Z590,Z3512,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4155,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1997 71),(R u36 Z2666 36)⟩,⟨⟨Z746,Z3712,Z746,Z746⟩,(R u125 Z1458 125),(R (R Z2220 u105 105) u123 123),Z2794⟩,⟨⟨Z925,Z3859,Z925,Z925⟩,Z1621,Z2374,Z2911⟩⟩,⟨⟨⟨Z453,Z3373,Z453,Z453⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R Z1875 u5 5),(R Z2563 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1295 u58 58),Z2040,(R Z2699 u100 100)⟩,⟨⟨(R Z787 u72 72),Z3752,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1497,(R Z2274 u100 100),Z2819⟩,⟨⟨Z973,Z4015,Z973,Z973⟩,(R u1 Z1647 1),(R u63 Z2394 63),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u125 Z3188 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1710,Z2450⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3432,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,(R u6 Z1924 6),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3617,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,Z2126,Z2756⟩,⟨⟨Z854,Z3786,Z854,Z854⟩,Z1529,Z2332,Z2862⟩⟩,⟨⟨⟨Z368,Z3304,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u36 Z1752 36),Z2475⟩,⟨⟨Z565,Z3477,Z565,Z565⟩,⟨Z1198,Z4141,Z1198,Z1198⟩,(R u7 Z1968 7),Z2654⟩,⟨⟨(R u71 Z717 71),Z3663,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),Z2183,Z2781⟩,⟨⟨Z886,Z3828,Z886,Z886⟩,Z1587,Z2357,Z2898⟩⟩,⟨⟨⟨Z427,Z3323,Z427,Z427⟩,⟨Z1079,(R (R Z4074 u27 27) u91 91),Z1079,Z1079⟩,(R (R u36 Z1820 36) u44 44),(R u57 Z2499 57)⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1270,Z4160,Z1270,Z1270⟩,(R u71 Z2003 71),Z2677⟩,⟨⟨(R Z760 u8 8),Z3718,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,Z2252,Z2801⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3863,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1626,Z2379,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z460,Z3380,Z460,Z460⟩,⟨(R u7 Z1122 7),Z4094,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2579⟩,⟨⟨(R u6 Z638 6),Z3585,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R (R Z2060 u72 72) u100 100),Z2704⟩,⟨⟨Z792,Z3758,Z792,Z792⟩,Z1505,Z2280,(R u63 Z2824 63)⟩,⟨⟨Z977,Z4019,Z977,Z977⟩,(R u1 Z1656 1),(R u63 Z2399 63),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,Z4025,Z983,Z983⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R Z472 u66 66),Z3388,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3596,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3763,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R Z2300 u61 61),Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1736,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3439,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1174,Z4128,Z1174,Z1174⟩,(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,Z1414,(R (R Z2143 u44 44) u58 58),Z2761⟩,⟨⟨(R Z866 u2 2),Z3803,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u63 Z1538 63),Z2337,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3309,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1784,Z2480⟩,⟨⟨Z574,Z3495,Z574,Z574⟩,⟨(R Z1210 u72 72),Z4147,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u7 Z1977 7),(R u36 Z2659 36)⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R (R Z2195 u44 44) u59 59),Z2786⟩,⟨⟨(R Z896 u66 66),Z3835,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1613 u64 64),Z2362,Z2903⟩⟩,⟨⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u36 Z1825 36) u44 44),Z2511⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,Z1281,Z2019,Z2686⟩,⟨⟨Z772,Z3733,Z772,Z772⟩,Z1487,Z2261,Z2807⟩,⟨⟨Z962,Z3874,Z962,Z962⟩,Z1634,(R u63 Z2385 63),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z4029,Z992,Z992⟩,(R u36 Z1696 36),Z2421⟩,⟨⟨Z481,Z3413,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4115,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z656,Z3608,Z656,Z656⟩,Z1388,(R u57 Z2080 57),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R u125 Z2310 125),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,(R (R Z4048 u27 27) u91 91),Z1031,Z1031⟩,(R Z1744 u66 66),Z2467⟩,⟨⟨(R Z553 u44 44),Z3446,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1184 u8 8),Z4133,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R u7 Z695 7),Z3652,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,Z2161,Z2766⟩,⟨⟨Z873,Z3816,Z873,Z873⟩,(R u63 Z1550 63),Z2342,Z2888⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3313 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1795 u67 67) u100 100),Z2485⟩,⟨⟨Z578,Z3508,Z578,Z578⟩,⟨(R Z1215 u72 72),Z4151,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u71 Z1991 71),(R u36 Z2663 36)⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,(R Z1452 u61 61),Z2214,Z2791⟩,⟨⟨Z911,Z3841,Z911,Z911⟩,Z1618,Z2369,Z2908⟩⟩,⟨⟨⟨Z448,Z3352,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1866,Z2551⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,(R Z1292 u58 58),(R u36 Z2028 36),(R Z2696 u100 100)⟩,⟨⟨Z781,Z3742,Z781,Z781⟩,Z1492,(R Z2270 u100 100),(R u63 Z2814 63)⟩,⟨⟨Z966,Z3878,Z966,Z966⟩,Z1638,(R u63 Z2390 63),Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3184 u58 58) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,(R u36 Z1704 36),Z2435⟩,⟨⟨Z504,Z3424,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4119,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3614,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,Z2117,Z2753⟩,⟨⟨Z845,Z3782,Z845,Z845⟩,Z1525,Z2329,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3301,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4053,Z1037,Z1037⟩,(R u36 Z1748 36),Z2472⟩,⟨⟨Z562,Z3471,Z562,Z562⟩,⟨Z1191,Z4137,Z1191,Z1191⟩,Z1958,Z2651⟩,⟨⟨(R u7 Z704 7),Z3658,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),(R (R Z2168 u105 105) u122 122),Z2771⟩,⟨⟨Z880,Z3825,Z880,Z880⟩,(R (R Z1582 u91 91) u127 127),Z2348,Z2895⟩⟩,⟨⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u6 Z1074 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1806 36),(R u57 Z2493 57)⟩,⟨⟨Z596,Z3514,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4156,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1999 71),(R u36 Z2667 36)⟩,⟨⟨Z751,Z3713,Z751,Z751⟩,(R u125 Z1469 125),(R Z2221 u123 123),Z2796⟩,⟨⟨Z928,Z3860,Z928,Z928⟩,Z1623,Z2376,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z454,Z3375,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4091,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1876 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3570,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1306,Z2045,Z2700⟩,⟨⟨(R Z789 u72 72),Z3754,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1499,(R Z2275 u100 100),(R u63 Z2820 63)⟩,⟨⟨Z974,Z4016,Z974,Z974⟩,(R u1 Z1649 1),Z2395,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u125 Z3193 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R Z1718 u2 2),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3433,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨(R u70 Z676 70),Z3618,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1396 u27 27),(R (R Z2138 u44 44) u58 58),Z2757⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,Z1530,Z2333,Z2863⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3305,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u36 Z1754 36),Z2476⟩,⟨⟨Z566,Z3481,Z566,Z566⟩,⟨Z1200,Z4142,Z1200,Z1200⟩,(R u7 Z1971 7),(R u36 Z2655 36)⟩,⟨⟨(R u71 Z720 71),Z3666,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),Z2188,Z2782⟩,⟨⟨Z889,Z3829,Z889,Z889⟩,(R Z1609 u64 64),Z2358,Z2899⟩⟩,⟨⟨⟨Z431,Z3328,Z431,Z431⟩,⟨(R u70 Z1086 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R u36 Z1821 36) u44 44),(R u57 Z2502 57)⟩,⟨⟨Z607,Z3521,Z607,Z607⟩,⟨Z1274,Z4162,Z1274,Z1274⟩,(R u71 Z2004 71),Z2678⟩,⟨⟨(R Z761 u8 8),Z3719,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1482,Z2253,Z2802⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3864,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1627,Z2380,Z3052⟩⟩,⟨⟨⟨Z463,Z3382,Z463,Z463⟩,⟨(R u7 Z1124 7),Z4095,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2580⟩,⟨⟨(R u6 Z641 6),Z3589,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2062 u72 72) u100 100),Z2706⟩,⟨⟨(R u1 Z795 1),Z3759,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2283,Z2829⟩,⟨⟨Z978,Z4021,Z978,Z978⟩,(R u1 Z1659 1),(R u63 Z2401 63),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u125 Z3155 125) u127 127),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z986,Z4026,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1904 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3598,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u57 Z2074 57),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3767,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R Z2301 u61 61),Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z3231 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1741 u66 66) u100 100),Z2463⟩,⟨⟨(R Z550 u44 44),Z3441,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1176,Z4129,Z1176,Z1176⟩,(R u70 Z1944 70),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3635,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2154,Z2762⟩,⟨⟨(R Z868 u2 2),Z3805,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u63 Z1543 63),Z2339,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3310,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2482⟩,⟨⟨Z575,Z3500,Z575,Z575⟩,⟨(R Z1212 u72 72),Z4148,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u7 Z1978 7),Z2660⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,(R Z2196 u59 59),Z2787⟩,⟨⟨Z898,Z3837,Z898,Z898⟩,Z1614,Z2366,Z2904⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3339,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1857,Z2541⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,Z1283,(R u36 Z2022 36),Z2688⟩,⟨⟨Z775,Z3735,Z775,Z775⟩,Z1488,Z2262,(R u63 Z2808 63)⟩,⟨⟨Z963,Z3875,Z963,Z963⟩,Z1635,Z2387,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z995,Z4030,Z995,Z995⟩,Z1698,(R Z2432 u127 127)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3415,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),Z2595⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u57 Z2081 57),(R u125 Z2728 125)⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R u125 Z2312 125),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,(R (R Z1745 u66 66) u100 100),Z2469⟩,⟨⟨Z554,Z3456,Z554,Z554⟩,⟨(R Z1186 u8 8),Z4134,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨(R u7 Z700 7),Z3653,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R (R Z2164 u105 105) u122 122),Z2767⟩,⟨⟨Z875,Z3817,Z875,Z875⟩,(R Z1555 u27 27),Z2343,Z2890⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3314 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),(R (R Z4068 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1800 36),Z2486⟩,⟨⟨Z579,Z3509,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4153,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1993 71),(R u36 Z2664 36)⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,(R Z1453 u61 61),(R (R Z2217 u105 105) u123 123),Z2792⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3854,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1619,Z2371,Z2909⟩⟩,⟨⟨⟨Z450,Z3353,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,Z2560⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,(R Z1293 u58 58),(R Z2035 u8 8),(R Z2697 u100 100)⟩,⟨⟨Z784,Z3746,Z784,Z784⟩,Z1494,(R Z2271 u100 100),(R u63 Z2815 63)⟩,⟨⟨Z967,Z3879,Z967,Z967⟩,Z1639,(R u63 Z2392 63),Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u125 Z3186 125),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1001,Z4035,Z1001,Z1001⟩,(R u36 Z1705 36),Z2437⟩,⟨⟨Z507,Z3425,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3615,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2122,Z2754⟩,⟨⟨Z847,Z3783,Z847,Z847⟩,Z1526,Z2330,Z2859⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3302,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R u36 Z1749 36),Z2473⟩,⟨⟨Z563,Z3472,Z563,Z563⟩,⟨Z1194,Z4138,Z1194,Z1194⟩,(R u7 Z1965 7),Z2652⟩,⟨⟨(R u7 Z706 7),Z3660,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),(R Z2169 u122 122),Z2776⟩,⟨⟨Z882,Z3826,Z882,Z882⟩,(R (R Z1583 u91 91) u127 127),Z2351,Z2896⟩⟩,⟨⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u6 Z1076 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1812 36),(R u57 Z2496 57)⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2000 71),Z2674⟩,⟨⟨Z752,Z3715,Z752,Z752⟩,(R u125 Z1470 125),(R (R Z2222 u105 105) u123 123),Z2797⟩,⟨⟨Z931,Z3861,Z931,Z931⟩,Z1624,Z2377,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z457,Z3376,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1879,(R Z2566 u58 58)⟩,⟨⟨Z633,Z3581,Z633,Z633⟩,Z1307,Z2051,Z2701⟩,⟨⟨(R Z790 u72 72),Z3756,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1500,Z2276,(R u63 Z2821 63)⟩,⟨⟨Z975,(R (R Z4017 u27 27) u91 91),Z975,Z975⟩,(R u1 Z1650 1),(R u63 Z2396 63),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u125 Z3194 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z4040,Z1009,Z1009⟩,Z1724,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3434,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1168,Z4125,Z1168,Z1168⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u27 27),(R (R Z2140 u44 44) u58 58),Z2758⟩,⟨⟨Z858,Z3789,Z858,Z858⟩,Z1531,Z2334,Z2869⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3306,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,Z2477⟩,⟨⟨Z568,Z3483,Z568,Z568⟩,⟨Z1202,Z4143,Z1202,Z1202⟩,(R u7 Z1973 7),Z2656⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R (R Z2191 u44 44) u59 59),Z2783⟩,⟨⟨(R Z892 u66 66),Z3830,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1610 u64 64),Z2359,Z2900⟩⟩,⟨⟨⟨Z433,Z3331,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1822 36),(R u57 Z2503 57)⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨Z1275,Z4163,Z1275,Z1275⟩,Z2011,Z2680⟩,⟨⟨(R Z763 u8 8),Z3721,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1483,Z2255,Z2803⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3866,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1628,Z2381,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z466,Z3384,Z466,Z466⟩,⟨(R u7 Z1126 7),Z4096,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2583⟩,⟨⟨(R u6 Z642 6),Z3591,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2063 u72 72) u100 100),Z2707⟩,⟨⟨(R u1 Z798 1),Z3760,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,Z2287,Z2833⟩,⟨⟨Z979,Z4022,Z979,Z979⟩,Z1661,Z2404,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)

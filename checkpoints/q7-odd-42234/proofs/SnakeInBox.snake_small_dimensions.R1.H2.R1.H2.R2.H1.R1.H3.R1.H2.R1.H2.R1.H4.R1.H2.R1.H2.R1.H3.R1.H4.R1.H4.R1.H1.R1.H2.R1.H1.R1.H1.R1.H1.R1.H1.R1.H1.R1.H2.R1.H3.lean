import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033475168) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 56630151028807) (lf 130857454854342)) (node (node (lf 1433745) (lf 14227767313) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 13893198023) (lf 15906676941)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 51683154018330) (lf 2089185)) (node (node (lf 10805829787) (lf 123159932829786) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 140202833862875) (lf 3178809))) (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 468418346611146760) (lf 15638257893)) (node (node (lf 1450129) (lf 16912449553) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 1008921229322190992) (lf 17114718443)) (node (node (lf 7969822190145161576584) (lf 116560715481146) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 68725718605909) (lf 3227907)) (node (node (lf 106113677910169) (lf 138553766936676) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 53332690051105) (lf 3178833))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 46730922074131) (lf 128653061865496) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 50583239688212) (lf 1958121)) (node (node (lf 837756402579759250) (lf 15436611686) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 121510733455565) (lf 3260687)) (node (lf 6644129827) (lf 5033746499) (lf 7181459523) (lf 3252619))) (node (node (node (lf 1679505) (lf 16912539772) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 14832738501) (lf 68726792478797)) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 270246767524872212) (lf 119311441764505) (lf 8389361724)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 53332690034767) (lf 3277089)) (node (lf 99517145063587) (lf 55531042054213) (lf 129757943210180) (lf 12080685108)))) (node (node (node (node (lf 548899) (lf 15436128358) (lf 548899) (lf 548899)) (lf 56628540203047) (lf 98531217785703672605851654) (lf 130857387475110)) (node (node (lf 1695879) (lf 14630469649) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 16040714439) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 14227767350) (lf 13745439023113) (lf 13745439023113)) (lf 31339772715033) (lf 14832853147) (lf 2072801)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 140202833862863) (lf 3309885))) (node (node (node (lf 565253) (lf 11275395112) (lf 565253) (lf 565253)) (lf 3837174995301750325256) (lf 12175256455500821782594) (lf 15638257833)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 1745043) (lf 16040911055)) (node (node (lf 50031738740763) (lf 125356808634426) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 53332555767885) (lf 3178761)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 1144019871287689374) (lf 436900847076114464) (lf 3342685))) (node (node (node (lf 79791760533807327459983364) (lf 14630838362) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 7315497035) (lf 495455339819909162)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 14832803989) (lf 1908945)) (node (node (lf 1946378261) (lf 17047224446) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 139103053766813) (lf 3195157)) (node (lf 93469629776035) (lf 13624713411) (lf 59930162520133) (lf 1105925))) (node (node (node (lf 1679533) (lf 11274616849) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 1695823) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 14832607389) (lf 128657088397396) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 53332690001951) (lf 3309861)) (node (lf 125906229436579) (lf 97926681115943859833552900) (lf 1062977070777794724) (lf 12483338298)))) (node (node (node (node (lf 1597573) (lf 16644087928) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 127008023044291) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 15301640209) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 53331750412365) (lf 61030076833871)) (node (node (lf 252215324504653832) (lf 15301640246) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279119913) (lf 14698504347) (lf 2040001)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 140202699579599) (lf 3195205))) (node (node (node (lf 1613957) (lf 1105974) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 225194276496244755) (lf 12886147096) (lf 225194276496244755) (lf 225194276496244755)) (lf 12953460911) (lf 1794243) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399019) (lf 68725987057693) (lf 3195149)) (node (node (lf 8265006124671624741008) (lf 139653681234026) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953575609) (lf 8302034753247350751392) (lf 3178861))) (node (node (node (lf 368657) (lf 15301927012) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 6241755205) (lf 130857723322570)) (node (node (lf 83418980840616371454885892) (lf 11274879016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661834789) (lf 52232641372183) (lf 811059)) (node (node (lf 4093911069) (lf 15033172040) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 139103053717709) (lf 3227927)) (node (lf 55528894275619) (lf 1613893) (lf 486445941139456068) (lf 1187845))) (node (node (node (lf 647185) (lf 442385) (lf 647185) (lf 647185)) (lf 15906218155) (lf 5302214727) (lf 15906726093)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 34638307680279) (lf 1117015867454570648) (lf 69826371108926)) (node (node (lf 4228128799) (lf 119861129461846) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 69825364451415) (lf 3162411)) (node (lf 125906229502117) (lf 954875284410613892) (lf 61029808136231) (lf 1089608)))) (node (node (node (node (lf 1335443) (lf 17046741118) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 44535120453641) (lf 66527500738633)) (node (node (lf 401425) (lf 15704342545) (lf 401425) (lf 401425)) (lf 16040468655) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 16912449590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11511308765289750265880) (lf 53332555817037) (lf 3162371)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405471) (lf 9371954918371161194654) (lf 3227975))) (node (node (node (lf 319495) (lf 1572999) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 120410416439491) (lf 61030211084387)) (node (node (lf 1237139) (lf 119856968712216) (lf 1237139) (lf 1237139)) (lf 12953460905) (lf 6174711876) (lf 140203773485231)) (node (node (lf 102815008776339) (lf 14362869846) (lf 102815008776339) (lf 102815008776339)) (lf 270248416591036442) (lf 123709890978005) (lf 3326221)) (node (lf 2885984291) (lf 7121298999747529801888) (lf 6778806307) (lf 3162479))) (node (node (node (lf 630829) (lf 15704580202) (lf 630829) (lf 630829)) (lf 1417261) (lf 13758980293) (lf 1941613)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 270246767524986916) (lf 51682885550102) (lf 2072701)) (node (node (lf 10805813403) (lf 16643981384) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 9298167940976811278492) (lf 3244315)) (node (lf 55528894341157) (lf 55530505150531) (lf 486445941139210276) (lf 10201636888))) (node (node (node (lf 647199) (lf 1572881) (lf 647199) (lf 647199)) (lf 15906218149) (lf 7449731143) (lf 130307900350637)) (node (node (lf 84023517438318590189256710) (lf 126455917625396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253966913945622) (lf 51683221266506) (lf 17114833121)) (node (node (lf 6375596059) (lf 128657222615126) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 69825364418639) (lf 3309867)) (node (lf 8412526040113757855876) (lf 1630279) (lf 495453140528185382) (lf 14362386518))))) (node (node (node (node (node (lf 286727) (lf 15301640197) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 56630687899719) (lf 130857454854310)) (node (node (lf 1695889) (lf 14228267092) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 14966972619) (lf 15906676909)) (node (node (lf 963857191810515078) (lf 12482723894) (lf 963857191810515078) (lf 963857191810515078)) (lf 31339772813353) (lf 122610379350219) (lf 2089153)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 123710025195679) (lf 3227961))) (node (node (node (lf 73733) (lf 10200743943) (lf 73733) (lf 73733)) (lf 2066251531580122365960) (lf 1663051) (lf 136904835916005)) (node (node (lf 1712273) (lf 16912621692) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 1761493) (lf 16040943823)) (node (node (lf 7969822190145161560200) (lf 117660227125306) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 51133398294557) (lf 3260675)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 53332555735073) (lf 3211601))) (node (node (node (lf 1630343) (lf 14362001415) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 46732801122323) (lf 136349643374616) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14564368581) (lf 1941737)) (node (node (lf 981871590655615122) (lf 15705047146) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 139103053766869) (lf 3293455)) (node (lf 11208532131) (lf 6644392003) (lf 7181459491) (lf 3187075))) (node (node (node (lf 1417349) (lf 17046683655) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 15906480325) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 123709622509721) (lf 68726725247036)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 69825498701915) (lf 3293473)) (node (lf 125905424130211) (lf 55531042086981) (lf 129757943210148) (lf 442373)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 1908841)) (node (node (lf 1433759) (lf 14630920282) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 16040845519) (lf 139104127590573)) (node (node (lf 18143619768329) (lf 14362001462) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136297) (lf 121510733373595) (lf 2072769)) (node (node (lf 14966579355) (lf 138553095848026) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 140202699612375) (lf 3277119))) (node (node (node (lf 1122437) (lf 12080021511) (lf 1122437) (lf 1122437)) (lf 3837174995301750308872) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 1369121227842879504) (lf 1794263) (lf 16040911023)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764072) (lf 68725987057749) (lf 3211529)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 1144019871287591070) (lf 53332622835744) (lf 3318163))) (node (node (node (lf 684626317392527492) (lf 15033171975) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082649251) (lf 5436448837) (lf 486447590205374506)) (node (node (lf 46732801187861) (lf 11274731560) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 121510330671253) (lf 1908913)) (node (node (lf 4093878299) (lf 14227767368) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 123709890928845) (lf 3227925)) (node (lf 1351717) (lf 1614019) (lf 59930162520101) (lf 1089543))) (node (node (node (lf 918828892453732484) (lf 11275477032) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 5436465223) (lf 13429788191944845393964)) (node (node (lf 30238247673875) (lf 12886376500) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 136904298930329) (lf 8523726942)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 69825498701903) (lf 3211559)) (node (lf 99517413531813) (lf 125907840311491) (lf 1892455) (lf 1572869)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 1187857) (lf 15302008932) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 53331750412361) (lf 61030076833839)) (node (node (lf 252219172996694024) (lf 15435874358) (lf 252219172996694024) (lf 252219172996694024)) (lf 66524279119897) (lf 999920078253801626) (lf 16711950529)) (node (node (lf 8191210140627843104918) (lf 128657893703776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 120410282221763) (lf 16712016041)) (node (node (lf 10134659219) (lf 10201137176) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 1794195) (lf 131407411994831)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487963) (lf 68725718556749) (lf 3244301)) (node (node (lf 8265006124671490523280) (lf 138555109113976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953575601) (lf 6913040483) (lf 3195245))) (node (node (node (lf 630801) (lf 15435874311) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 7315497029) (lf 130857723322538)) (node (node (lf 83418980840616371656237060) (lf 116559507521576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 33538661834773) (lf 6308945990) (lf 802866)) (node (node (lf 4093878293) (lf 15301640264) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 139103053717661) (lf 3277079)) (node (lf 29140078370853) (lf 46734143692867) (lf 486445941139456036) (lf 1089553))) (node (node (node (lf 385031) (lf 1187894) (lf 385031) (lf 385031)) (lf 11879686309) (lf 6375989323) (lf 15906726061)) (node (node (lf 47832446984211) (lf 119858847760436) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 1794139) (lf 140203773386943)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 52232909938719) (lf 3195179)) (node (lf 6641602578041397330052) (lf 1026932878448541828) (lf 495453140528414790) (lf 14227767301)))) (node (node (node (node (lf 1597587) (lf 139271) (lf 1597587) (lf 1597587)) (lf 1035923583082487942) (lf 468418346611163204) (lf 66527500738601)) (node (node (lf 663569) (lf 15704662122) (lf 663569) (lf 663569)) (lf 11745452199) (lf 14027448525) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 17046683702) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 68725987057755) (lf 3187075)) (node (node (lf 10625473221738958618640) (lf 126459138850916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3342663))) (node (node (node (lf 581639) (lf 589831) (lf 581639) (lf 581639)) (lf 1400875) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (lf 7084346957107568115856) (lf 6174711828) (lf 140203773452495)) (node (node (lf 120407194820755) (lf 14631305306) (lf 120407194820755) (lf 120407194820755)) (lf 279255615845777434) (lf 123709890977997) (lf 3162383)) (node (lf 3422855203) (lf 4765294659) (lf 7181492323) (lf 3211631))) (node (node (node (lf 9887797121271134814212) (lf 16643981319) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 15906480331) (lf 68726792478821)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (lf 270246767524986900) (lf 51682885550102) (lf 68726792364093)) (node (node (lf 10537361557) (lf 16912449608) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3277083)) (node (lf 88253503491431971867082756) (lf 55531042021443) (lf 130307766132933) (lf 11274616837))) (node (node (node (lf 647215) (lf 1573009) (lf 647215) (lf 647215)) (lf 15906349229) (lf 7449862223) (lf 139104127639757)) (node (node (lf 84023517546408279781031942) (lf 128654940913716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 252231819058266134) (lf 51683221266458) (lf 17114833089)) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 69825364418591) (lf 3178801)) (node (lf 1368103) (lf 47833655337027) (lf 495452590436827174) (lf 14630469637))))) (node (node (node (node (node (lf 286739) (lf 15301910628) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 1302663) (lf 14362001425) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 16040714443) (lf 16980484301)) (node (node (lf 1253401) (lf 1572918) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 122610379350171) (lf 2072825)) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 123710025162959) (lf 3178813))) (node (node (node (lf 172037) (lf 10201653272) (lf 172037) (lf 172037)) (lf 3837174995301750325284) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 1204243) (lf 17046683665) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 1794261) (lf 16040943791)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 68725718605901) (lf 3326211)) (node (node (lf 123708011454623) (lf 128658296356966) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 53332622934096) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 1679437) (lf 61030076801067)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14564368533) (lf 1941713)) (node (node (lf 981886983818403986) (lf 16644571256) (lf 981886983818403986) (lf 981886983818403986)) (lf 104466222637210) (lf 121510733455517) (lf 3326223)) (node (lf 11476967587) (lf 441393450110713923) (lf 106993846205060452603936802) (lf 3219847))) (node (node (node (lf 1417373) (lf 17046757502) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 15906611405) (lf 68726792429645)) (node (node (lf 7822122132367603810436) (lf 139649252048936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524820) (lf 136904298930389) (lf 139104060407996)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 53332690034719) (lf 3195173)) (node (lf 99517413499043) (lf 97926090784102505085681668) (lf 127558718357668) (lf 1089590)))) (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 118211393151171) (lf 66527500755045)) (node (node (lf 1695903) (lf 15033171985) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 18143619751945) (lf 14630469686) (lf 18143619751945) (lf 18143619751945)) (lf 66524279136281) (lf 14967070923) (lf 16980385985)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 140202699612367) (lf 3309887))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (lf 128105521160357) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 1812127763) (lf 10200989720) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 1761475) (lf 17114718415)) (node (node (lf 10404224882845128286226) (lf 128655343566906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998273120665752) (lf 53332555767837) (lf 3227913)) (node (node (lf 8264866511433774596240) (lf 136355146301546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019321196232862) (lf 53332488618016) (lf 3342687))) (node (node (node (lf 756683911430455428) (lf 15033491552) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204361715875) (lf 6241787981) (lf 495454789460115498)) (node (node (lf 83417800140907063963435012) (lf 102265856147496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 990910679573102740) (lf 15638077617)) (node (node (lf 6241361947) (lf 14362001480) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 139103322218709) (lf 3277077)) (node (lf 29139809902627) (lf 13624729795) (lf 55531981545509) (lf 1106053))) (node (node (node (lf 253969) (lf 12080021521) (lf 253969) (lf 253969)) (lf 11611234469) (lf 6376005711) (lf 15906726117)) (node (node (lf 30238650343447) (lf 12080185396) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930791) (lf 1117015867454570708) (lf 8523726910)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 69825498701855) (lf 3227943)) (node (lf 125905692598437) (lf 125908377182403) (lf 61029808365607) (lf 1572997)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 963883583311200390) (lf 66527500754985)) (node (node (lf 139273) (lf 15435874321) (lf 139273) (lf 139273)) (lf 11879702695) (lf 53331750395977) (lf 69826438324303)) (node (node (lf 252219172996677640) (lf 15704342582) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524279021593) (lf 1810525) (lf 1843393)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 9371954918371161194702) (lf 3342661))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 129206375243971) (lf 1117020816129425576)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 1744981) (lf 131407411994799)) (node (node (lf 102814874558611) (lf 1572936) (lf 102814874558611) (lf 102814874558611)) (lf 279256166205636650) (lf 68725718556701) (lf 3260685)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 106115557105825) (lf 7181475939) (lf 3309933))) (node (node (node (lf 630789) (lf 15436144742) (lf 630789) (lf 630789)) (lf 1053937981860438178) (lf 7315628109) (lf 129758144315562)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 6308945942) (lf 2039929)) (node (node (lf 6241361941) (lf 15435874376) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3162395)) (node (lf 55528357437477) (lf 55530236715075) (lf 468429893160960036) (lf 1187973))) (node (node (node (lf 647175) (lf 12482723857) (lf 647175) (lf 647175)) (lf 12685025453) (lf 7449731147) (lf 139104127639781)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 52233044189259) (lf 140203706269886)) (node (node (lf 2080595991) (lf 125358687682646) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 69825364451407) (lf 3244331)) (node (lf 8412490009117514285188) (lf 1026937276495052932) (lf 495453140528414758) (lf 14228168788)))) (node (node (node (node (lf 1597603) (lf 1187847) (lf 1597603) (lf 1597603)) (lf 1035923583015338118) (lf 468414498119122952) (lf 57731139051561)) (node (node (lf 1187977) (lf 16643981329) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 15101206735) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576596) (lf 12886425658) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 53332555816989) (lf 3195139)) (node (node (lf 10625756950164884652048) (lf 128658162139236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200686117039) (lf 9371954918370892693662) (lf 3162443))) (node (node (node (lf 1122439) (lf 1105992) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 5704810516) (lf 140203773452463)) (node (node (lf 120409073901723) (lf 15033958496) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 139103322218715) (lf 3211535)) (node (lf 6644080675) (lf 5033730115) (lf 6913024067) (lf 3285391))) (node (node (node (lf 1286289) (lf 16644104312) (lf 1286289) (lf 1286289)) (lf 4094009387) (lf 14027432133) (lf 59930565189709)) (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 252230719546621972) (lf 123709622509781) (lf 8389492828)) (node (node (lf 12684861595) (lf 17046683720) (lf 12684861595) (lf 12684861595)) (lf 11658617006051033448476) (lf 1826911) (lf 3178785)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 130307766132901) (lf 11275378728))) (node (node (node (lf 9961593105864873607174) (lf 589841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 14027448523) (lf 139104127639725)) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 279253966913847318) (lf 423388948615217178) (lf 2089209)) (node (node (lf 6375596055) (lf 138552827412566) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697964) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 30239321546787) (lf 56629748359235) (lf 128108608413863) (lf 14630821978))))) (node (node (node (node (node (lf 548883) (lf 15435874309) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 56630687948871) (lf 127558852591782)) (node (node (lf 1433735) (lf 14362484822) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 14966972615) (lf 16980484269)) (node (node (lf 18143619768341) (lf 589878) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 14832853195) (lf 16980582593)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 123710025162911) (lf 3277117))) (node (node (node (lf 303109) (lf 11274616839) (lf 303109) (lf 303109)) (lf 3837174991453258285064) (lf 58829979607107) (lf 16712016103)) (node (node (lf 1543675923) (lf 17046839422) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 1745091) (lf 17114718439)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 68725718605853) (lf 3350935)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287689390) (lf 53332622934048) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 14630469639) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 6241755211) (lf 495455339820105770)) (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 14832804037) (lf 1941681)) (node (node (lf 1286173) (lf 16913006716) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 139103053766861) (lf 3178773)) (node (lf 11476983971) (lf 13356277955) (lf 1876069) (lf 57349))) (node (node (node (lf 1679517) (lf 10201735192) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 7822230220957683957892) (lf 12080037940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101167217803412) (lf 123709622493337) (lf 2089087)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 69825498701911) (lf 3227941)) (node (lf 125905692565667) (lf 97926681079912863791333380) (lf 129757741613220) (lf 12482723845)))) (node (node (node (node (lf 1335429) (lf 16643981317) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 127007486173379) (lf 57731273498697)) (node (node (lf 1695919) (lf 15033573472) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 1712209) (lf 69826438324327)) (node (node (lf 252219172996694036) (lf 15033172022) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339638497305) (lf 14967070875) (lf 2040033)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1351813) (lf 442375) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 120410416455883) (lf 15638241449)) (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 1761427) (lf 17114718383)) (node (node (lf 10404368998033204142098) (lf 136351925076026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 68725987057741) (lf 3178765)) (node (node (lf 8265006124671624773776) (lf 138554169589866) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953575613) (lf 15101272225) (lf 3309923))) (node (node (node (lf 237585) (lf 15301640199) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 7315529805) (lf 130307900137643)) (node (node (lf 83418980732527781374738436) (lf 12886278184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 1761367) (lf 1071986469257216176)) (node (node (lf 2214830101) (lf 14630469704) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 123709890928797) (lf 3211543)) (node (lf 55528088969251) (lf 1630403) (lf 59930162274341) (lf 139269))) (node (node (node (lf 385041) (lf 12080783412) (lf 385041) (lf 385041)) (lf 12684992683) (lf 7449747535) (lf 16980484331)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 1117012018962530456) (lf 8523595838)) (node (node (lf 2214846487) (lf 139652204838996) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 52232909938767) (lf 3309863)) (node (lf 125906229469349) (lf 125908377247941) (lf 56631493189671) (lf 589829)))) (node (node (node (node (lf 1597575) (lf 17046683653) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 1035945575395639430) (lf 57731273269289)) (node (node (lf 270353) (lf 15436226662) (lf 270353) (lf 270353)) (lf 12819243183) (lf 12396576851988690042896) (lf 69826438324271)) (node (node (lf 88520954912905) (lf 16643981366) (lf 88520954912905) (lf 88520954912905)) (lf 11511025036863824265240) (lf 53332555817045) (lf 1144052860462039232)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3211591))) (node (node (node (lf 188423) (lf 1572871) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 129207314784459) (lf 1925227)) (node (node (lf 1220755) (lf 117657945423896) (lf 1220755) (lf 1220755)) (lf 12953460909) (lf 51132995510293) (lf 140203773485263)) (node (node (lf 120409073885339) (lf 14228652116) (lf 120409073885339) (lf 120409073885339)) (lf 279256166205636634) (lf 105180088500219139439820828) (lf 3293453)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 12953559201) (lf 6778806339) (lf 3342701))) (node (node (node (lf 630813) (lf 15704342535) (lf 630813) (lf 630813)) (lf 1053944579064430763) (lf 14027432139) (lf 130857655943338)) (node (node (lf 117108257235091) (lf 119858042454056) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 5839044630) (lf 136904768684216)) (node (node (lf 6241624093) (lf 15704342600) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 9298167940976811344028) (lf 3195163)) (node (lf 55528894308389) (lf 46734412128323) (lf 486444291670442020) (lf 10200743941))) (node (node (node (lf 385055) (lf 12483436602) (lf 385055) (lf 385055)) (lf 12684992677) (lf 6375989319) (lf 130307900350669)) (node (node (lf 84022336846697872777953286) (lf 125356405981236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 279253966913945638) (lf 52233044189211) (lf 2089213)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 139101174472885) (lf 69825364451359) (lf 3260715)) (node (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 468430992672604198) (lf 14362001413)))) (node (node (node (node (lf 873787397950718084) (lf 1105937) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 468418346611163144) (lf 66527500509225)) (node (node (lf 1319057) (lf 16644186232) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 15101206733) (lf 16040943847)) (node (node (lf 7969822186296669536392) (lf 12482838586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 51133398294605) (lf 3219847)) (node (node (lf 123705863954589) (lf 136354743648356) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 1843297) (lf 3195211))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 129207314768067) (lf 59930565173323)) (node (node (lf 29138736029715) (lf 126454038577176) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 50583239688212) (lf 1958125)) (node (node (lf 120409073868947) (lf 15302393956) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 123709890977949) (lf 3244303)) (node (lf 2886000675) (lf 6644342851) (lf 6913024035) (lf 3309935))) (node (node (node (lf 1417361) (lf 16912449543) (lf 1417361) (lf 1417361)) (lf 7315234859) (lf 15906513101) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 270245118056103956) (lf 136903762043093) (lf 8389492796)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 11658900734477227884572) (lf 53332690034775) (lf 3211553)) (node (lf 95119098552483) (lf 55530505183301) (lf 128108474179749) (lf 12080021509))) (node (node (node (lf 1302673) (lf 1187912) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 14027448519) (lf 16980484325)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 279253416822489110) (lf 50583642390554) (lf 17114800353)) (node (node (lf 6375858207) (lf 139652339056726) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401697948) (lf 123710025195727) (lf 3309873)) (node (lf 56627600613411) (lf 47834058006599) (lf 131407143297191) (lf 15033171973))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c0ae89d496370c0418388ef06c20ee2523c683148d2c661838908962f174c2ec85b707c92c561628389066d0ea64e58904874f0ea404583a69627100c26c4b118e6a1ef43b0872f0f861cec37786eb05260e4403e8a3d08f2066c587c0f109b12b962988ae50dc12c361c8857b0ddd2c2e20a847f09121b3a584c29f04a92c1e2a9855100d52c1617382e302ca03924fbc9f700621792581c5b314d92c061f0894e95ff18b449f4afd83c6178a51fc041147d2bee02082a1042d2be641c809095ef0afc15e890295eb0c0c4824af38b6616d44d24af18f861cea573c3c908852a26540889300c21454573888f0a722a244414ae795e2228c4498ae701261f4428a85670dc21b742d285a7154629040a882690cb6199451d829300b61a7439787b98f861ee2578c89300c2150c441851515132a2425c40f780fa03dc3a087bd0ea52bbe15f82d895db196c36e4aeb869a1b8a574c69f0c011a1605180a10d3e1a12573cae7110d2b1e1c18ac695cf12ac0304ae582a2169a571c5bb0d1e2aca570c68d0ca52b7e19383b895bb046c4334adb8146028432c865b0d9e1a7c44d4ad98422180a030ca8500c2017438d855895af07bc31285e495ab0f4425c4ad38b6a174a17ac2f50bf11cfe39f807c95a3100c26b4acf8c421782566c55f155d2b2e03e87410f7a1d840cd4ac987121bba563c0e905f12b161a686e095870d4c3704a958b662a52560c5bb0be52afe15e82d8957b0cac070832c9577075c4fd4ab983de08e255bc0c905b92ad62d98ab3840a17d2558c67f0bc52abe07884d4955b100c43f4aab8d1a1b3a554c61913f92a9e388887a954b1a3c2f94aa38ace1baa550c4030bed2a7e34785f4953b03c44394a9b87be174254cc5150dc92a5e32d86de952b08142fb4a938b6a19741f185d095230b143694a8f8c3221fa546c68d0c012a2e38588a294f30c0453c471d8f8a1c724e7c9cf00f92a261f0887e950f03c426b4a858e1621ea53cc2fb057a29e2541c64d0c8e11242144a81914e1c0c43d4a7f857a21ca53ec0c505b529ee06484bc94f321bc18d887a94ef1cbc02d4a75860e21ca539c0c9097529c630c8a6c8e371c5443d47198e361c62537c40309a529b61f085d08f3b01f434e87430f561efa1fbc7c30f390dfe1e4845907ed0df61bf806506f9117e22f845d0bc129ae35582150c0529862098a6094cb11841f84a63808a04524ebc54913ad28861bb82e493e71aac4f949bf94be28845068a63141a28844df8a650fbd26fe1808a090fae1f2401089be94cb0c1c3f14a638fb60c2c3f14a618d521802510ca210fbe29543f14a5b8cb21782510ca5b0c162834014802314c21fbc502841d100e0fe436086290fb628840fd860894c3298c5304a5b94c2296c5068a090fae1f240108a63144a1fcc07084e70ffe1fbc50288070fc612a425382e705ca007c53281c3102e1a9c3014a6987122902533c80b0cb6200a532ca410fd60e241b087e6940b00a401186131409298e50487d70fee138c27087ff0fe628ac52e4a6194b628243eb80e90fa21f240108a250fe6038408f89bf0099297e51287f294bb204c38587ea94b728243eb831d0fd528d630586270c5a285651a8806941328545044a5980fa0e4c3a087bd0f15295e0f7862f0bc5282e20185f2941328243f18a0b101e0c4c52ac027004a2922504ca090fc5294e0f7862f0cda178a51dc46d147528263fb87eb14121c0c40b4a2b805200945154a5186c20b8a504ca090fbd28d650e880294131fac51a8023004a282c407830d022a065452886ef07060bd41c487e706c22824513c31b144d29462b184ab0ff51d163d6872780fa1c9c3a24a4f86a60cda526c55f09f5292e34c86ea94930af416e4a478d0201aa342c66d0d9d19f6342867c948b16cc2f94a438b6617da520c5670ddd28fe1508090947b15ac2d58a3b88de1baa51cc30d022928de0128023022928d638a87fe8bf71a3c2fd47558f861d52519c6ef08f61bb2518c07d025e1cf43abc7c50ead28be26984790dd528b6345806a945714ac2604a2994221f7a513c2b90771289601480250979288e2b186ee94131f6c5048a21804e008c1134a1d8b66287250fc2b90461287601480270ba9286e28d86e094330ae411b4a17880217ca3b6c7c10ed9285607887e294270afc508c027004a0b72507c40709a611ec2f94a0d901e282e38887ea9413187c3f747998f821e62503c5bb0da52816201841c8adf15bc20384d2940701f439d871b0ef60aaa500c0290046107423584208eef1ef43bb49ff857e0d4c16c49fd87c217524fdc5b30ba527e62f285e308c61a0c03549f78bca178c23183f093df12244f749f584a2195a4f9c6a9012127c634f865693df0a9404849ed84960d2a4f5c4d5117603c448749e981ea03cc4f3c2070412271e4e3800a93cb02f425d49e38396179a4f0c3a30b261bd24efc0f105f127761f084b893b7081417b49d98cde19424ebc54700d52756329865704f6116c03549d38cde1b924e8c6a10ca5273e39e871f80b61c7c39847198e32002a343c00b00b61c643e1872e8cfb1a1c035467b8cfa19ec03549cd86c20d124e5c3890dd927261f08950938f01f438e87c50e79271639e807c93870f2432849c18422181a4dfc4a70952038400f89bd83c20b9a4ddc1ef0bc926e6482830711d5) (ReplayFast.packedGroup 6 0x1f043c147678f821d9a3a8c7c10ea11d2e3e0874a8e5b1f0439647718f8a1eca3b2c7c50f3d1d263e287728e871f143b247418f8a1d2239cc7c30ee117163d785c480fb1d0c03e47358e8201f202dc73900b51cce399805a8e4b1cd402d400b8e4a002a391c72300151c86390800a961716d43694b038c1e2c0a4f4c03713d1279e01c89e695e3010c58545fb8b7617ea55dc611157529561838a5481f300dc07c42ab81320aaa0cdc0970335067604b819c819f009406740d1804a03420edc02703b5077601381dc81f700dc07d420d80720832105c0390415083e01c820e881700ec2054409807610221f3c02907cd0f9601483e48093008c02440478046011a069c02501a5126604d8498892f026c24b40cd804a03320fbc26d03ed2b9e18d8b2c8d0b18843424a658062299220ac0430829105e021841687eb00c41fa404d807a0132250c0a30941039601680e481cf00b407342bb81420aea0d8c09f036106ce04f81b2809700f402541ad813e06b24f7c04313dd086e020821a842f010410b4103807e040a1f8c03107e107e601781f8835f027c0d742198082086210ec04104390fce01883f283eb00bc0fa41f3805e07ca4f9c45915cd0dfe018837e8e7b05a42ad873180d20e021dbc4130c110426084839b12de0e0c38a896314821bbc4af856316ad065618289de8213252c0848967076e0654484884111021fcc41f88830d4e1a7c4f9870b0e2a25bc4b4816d12da258c37686eb071e15ac2b1807d12c21cf409e87c5139a1cc44778b5f16c62bc2084c1090c262c921dbc1950212182c42088830fea1c444b5894b0c26259c381871512de258c3758aa30aba158c4af896114c2180c3008b1b0426084420883b70122007c09e8b4c9637210444186eb1546158c4af896114c2180c1098091162304f41a241958d1a0424305890911061fd415c871112d606541a6836106ca0edc1b188ef163601ac15e894b0c32259452386cf08ba2d4a0cac70312de1c2c4b6871112d6242438a896305721a34084860b11021fcc41f8883129618644b2819506020c6c47782bd16b62d745908b1112d12c865b1869500fa1cf43e2873115e22d7a588c66d0ca21b3c23e845709410656084871112d6252c30c89650e2a258c309870312de1c2c4b68909057222043f9883f07722cb40ca88ef057a0c1c5b18b5b147a2d7403e873d0e861f143d587310f7e2d7c34e8af18cc6198402d4ac18cee194422c85e08f2302fc087473b8ce219cc035472f84920d0a2f8caf100f9168e218865087d309c412a410d88062b02084c9090e2225ac4a582b90e061c2c38a896f12da258c1f48301064e0c6c45a88ef0b462d8c15e8b5b043e22043f9883f02121bb4375838f0ad601f439e87c50e621d945b28b210dc20d6402d844f08a616b4210810b021a0bec16e81b703b9042615e8b5b021217c42b5846f08f2169420f86db021a0b6a2f8c2bd16ba1a3432c8b6311021fcc41f807d0e7a1d0c3e287ab0e621efc5b28b2112ca1b8431783590d9e016c24784530cc2169420d869d0dd217c417b45a396b622043f9883f16be1cbc3e1873b0b461bb4375838f0ad601f22d1c7f311022d7c39787c30e761b7415e8b5b107e1a340848b5d0b4601f434c847912ce107c314810b1672180a1f4c9090e2225ac385896d12961c544b1870312de0ae444087f3107e0fa44af8aa30ace2b94588879111de0af4183810916be06545908b67958a0ee23c8c70312de2424385896d12961c544b183e912be29041c78881107e159c5728b1115462d6c3f98361144e2cb40ca8965147a16ac5b2807d092a1b7c3a1805b0f5609943df89fb0ba616d434e43e992121c444b5870312de1c544b1870b12da2d6c15c88810fe620fc1f486ed0dd60e3c2b5807d0e7a1f14398879111de0af41838b6316be2c84370835900b60d3422783b916b306542d64b218a5e1b6c02d8b1f84ce0b623c8c84111060d845138b2d163e27341a18965053e06045ac865b164202421f4c9090e2225ac381896f0e2a258c385896d12962d6c15c88810fe620fc3468b1f11de0af41838b5d16c604240ca83b9069a1b7c37082db05b214bc2d1826700b61cbc39a87c30f7a1cec3b0807d033611e4086841e82132d8c15e830716ba1a345ad821f11021fcc41f8a3d00fa1cf439d87c50f861cc43c8872916be19645b289650c5e1b3c24785ab0b5a1ba429786db07d20be416d8109008d0fa620f842107760fa25b2c6650cce016a5b1c53116c30d6c3704b5f8dbe1b741ad83590a5e016a5aec29305220bda5adc391165315b43774b1f8572210444187f506c2289c596896516b2196432d896906862ca41248251049e06840488b1f0ca12d664b186dd0a362d5e255896096ab03141ad82da96a72cbc2f44b5182aa0b6a5a7c1c506852d3608081928e6f016c3d58736969715c42694b498a3625825a3c5b312c91c7638e800a8f271f043c94b45850a0a0c17b4b43869a0d0a5a0c34d017a0b6a0fbc1c503ed2cfe0e38342967b146c36e4b3b8d1a1bd259cc1fb05f52cde10385bf0be92cd634786ea9667158c3754b3184a20d0a594c34516520ee2597c1cb05b12cb60f78a509657162c37a4b29830205640d64b27832a16aa592c71112d52c8e1a686de96431a8c4b44b1f886210ec035801f06ca04d41a24b1d8696)) (q (ReplayFast.packedGroup 6 0x16aa3a9c6410481008e01280231412044207dc38b07120e3415f856b0ace168439a89c5146e1d6c3a9871f04be0ce409780fb0f21000e0018a11894a2202001c2bf1422304c561852f06a61b7c5b1838b071a13cc15f8c1b006e000c01a8bab182a044c39b83390b421de4375863d0481306e2798c17958614bc5b1838b071a0afc1a98aef175630540e6871f0e6e0ce44e287790ad6090459086ea9827305c15f8567183628446094c1b807600dc26c4c13958614bc5b18c1298332bbc5d581cd0d0d304e2b3838b071a304c5d5871e982f2b0c2978b6307160e3425587f710862eac38f89c50ad6304a60ac2bf17560b6c39280a90eb604ba609c75f138a28ec0cd85aa982305c42d34c0f857e0d4c36f83350dda196431e823b0d1a194c4c94c0d8c8a0902517c579145d302e23c84d2981315e45254c0786220afc1a98ac30dbe2f1c5778be705b611540e680c314ee1ccc39086d30eaa1ce42e0812f04820ce2602c52b15852fbe2b58bee87af17c41eb89c4980716d447d4c0187c210725ffc5f1138a2f2425d80c701820f5e53b83d70e392ff62dc85b70e392fde2b384d497eb1a3c4c940fb815a03ea5f8c1c704a52dfe5d58be7039a2fe45fb838d07161ba4396477b8e162522396cbf103362dfa111c2bf05ba03240618bab17ce284437686ef0ada15ac3968bf50be22714394875d0ef629dc3ab8bc9033604bc2d6833b092a06fc02482ab04451cb6143828d0522088c19d8225025e187c3ac872d00912fee14382910449171614689ce877f1b4c25e83bf0b892fe6377856b0ada1bb45f381cd004e0afc5fc81d3039a075c01382bf0a522f2439b89c50da61a5c34d828d0b8a0efc19a82d709792fe65f98bf909720efc3694bf98e461c843ad873f025e0a3419d4bf797ce1bac376856d0ad60e2c5fac5f10e7e271453b8bc907ae1c845f9c0c309750f5e1eb84b88ea30be45ae875101f12fc63ae875f0be22f245f7ca3b0b492fb61f085d897d70f842604be9848e194a5f3c2bf06a2032c16d4be5802e004c0204be3808a08a25f0c647089219325efc66d17ad2f7633685e697b719e42f34bd9808a10825ebc6210bc52efe0eb85b315761a6c5df4bd583ae2bba424c65907a2118c2ec861b10912f4e0eb85d894630a345184bd18e1624da5e7c7a1092d2f362de85bf138d2f2e1e884bc979314b4294871e978f0c445d5c2bf17552f1628b8a72978714a45d74bc18a2e27725dfc5d5138a114c38f4bbd8cd6016c3db4bbb912a214c4e74bb98e1625125dbc61f12a52ed62e086d29767080c0ff89c6976314645d7c4950b492eb62f285e104f207ca22fc45f09412eae1a781d305b12ea621583f714ed2e9e5648912974b145c25d4ba387120be2244c48908292e863108600973f11fc2504b9d871a0e2c4e74b9b82561a1a5ccc74b0e652e5e1c48918972b11e43ce4b938f7e1a725c8c09b012e16aa445c88b002e004c00a87aa971f0b144734b8d857e1b4a5c0cb8102592e2e56488e68ea31d4439f4b89959224423cdcac9121d11c60cd87250ec1002e01d84710812002c3cd4b878a522e161f184b8970723cc2af88f097031d5c4e24b7f8b4e28f429489ce96fb233c18888ea96f72dec185831111cd2dee464830711952dde5bb8b79130215c44b94b798ac6159c4b84b77933225fc2af898c96eb0b1417b4b1d84a22c725b9c0e306ea0b925b8cb7111960c544564b71861a0c2c4544b6f922a196c4884b6d8316050a5b5c315008a08aa5b4c9990a3626325b2c9a30c3623925afca4700d62d5e1f785e696a708543044b4d922e24bc56489b49673094439d8652965b1cec3284a9f8b762a7a592c9930a36261a54aca9512392c6e1c48904952b2b24482486190c221964d8865b134521864d8885913452176579865b0ba121662da85d090ab268c47289ab152a246a2ccc02f005a0b9a2cac599011a1652428c6c10d861942426c18f0205013604e804c9093204444f806a908b22e4078890c9083146c4b9482990521b7436f835311ea146c479483d8f56146c3fe48398086010430448358bce20b60e2882c90630b9c172827703e920a641486dc84e319441388656905b09b40f94829924e146c49248258c1a287200fc7f9003d20863fa8838903f1fb441a48158fca20c2406c81510591ff640088288fbb204441247d5903220823e6c80d103d1f263f887c88f8b1f843e247c38fb21f0a3e0c8090f811ef640287bc8f671f743d947af8fd21eba3d5c7fd0f5502463ea80908f3f1f543cf478f8fa61e3a01ec02b007900ce3e580328f0700843c141f7805e07da026c02b0099012e015804a809302540244047812a011a024c0350091011e01a804681231f340484017802e024200ac0150121004e0098090803f211400f48399082007a41ac839003d20c6418801e905b218400f4829909a007a412c85d003d2086432801e903f216400f47c9907a007a3e2c82d003d1f0e412801e8f83215400f47bd90a2007a3d9c829003d1ebe41a801e8f57212400f479f9042007a3c7c81f003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f47838f92007a044c089003d00fe01f801e80b71e3c02d400b8f1e002a03ec7ab00f91d8e3d587628e6b1ef439a47258f7a1c92391c7bd0e451c863e087208ee7) (ReplayFast.packedGroup 6 0x324e30d81d70ba532463008c8f8c0e1aac10b4c8d8b6e16e438c4c8b83ae0b72644c2050f652b4e065868787c60f6c3434185830a06ba33cc1d915a519de33c867700d5321e10285bd05f603cc3904c8581c20b92641c405080e271a640c37906f601aa63fc289037e08fa1f4c34506920a741f44c7d83de178a63dc5d318f31b4416c4ba983de19e433b82e305ce05940354449911e005400987fc87871b4c27d84ff078618fc2ba8449175131de1ac86670dbd31d62dc82c10da531ce01d871f18d931c636982f905ee16f407580ed13cd31be18e8a5098db11dc0bf89c498d70be414782fa8bbb17742ef846698d3005400b803e98cf06ac0914c658aea292a5eac31117a9318e34f860298c32c6c38a8b8a98bf00b401884cc98bb0fbc5674c5b81360254210887c98b3032416d4c578372096c1204c55837a0772629c3350c7a1bb2628cc4f13891d163a2857c989f2ff43694c4d879a312e2408414945b1a245164c4987ba106a2a6c02d00621fd42a684cc850700ec01b84d680931ca4024422b8456089c14182aa8daf189c36b4c478a6231161ab86e098872b945d78a7697172da448088f51716158c2b388f3095623c2618c287052208a2617c2670dbd308e1aa86de9843198c36f4223858a0be43a880a7015a088c25d4c1791d61c2c47f41ff8b7e07fc2fa4c07879211641f94b6980062da46034c158e2225225b4cac3133230144b784a516d1303e2e08720980f000c57ac77b136d0fee1fd84d28f6b0a14114400380061ea43a9c711127907060e087528f53000c3d48711119d1ea63d480030f6a1c4460289368f6b1ea400187b516362bd46114a11894612945bb482992822cd44a1440b808a2f6420f83d308151ed638880028f5301cc00140fb8e22251a039c7110e0a251a001c0730006238407d8303122d171633685e081f7265407d8c0512d503ee4ca88e1142230bc4c4400380e6000c42587ff111a236418885c509e603ec4b18c0f071a0e2c60345c58f6a20a207dc4b5062213cc3d4400396f601cc00180fb185e235a07dc8270fb621a427980fb0dde28cc2b68b6306a62b0c36f852f0b89000e0398c05182a000c6178c2112c1000e6188c05000530560398c430ac6284460b87fb11123052508c4b500062842621c4b50dde000c6178c16956318845584b4d935a16d44cf4073877e01cc5648b4d123130fe022841c987b187c0228c32987710fc40f4b4d80e62d343774bff8e1624d25fcc20516e901ce5fc807286a30afc1a84bf98ac612943964b4d871228c6385890480e701cc1dfc3bf132d14b615f82db066e0cd4061817914610efe385893c80e701cc5a68c41187e2f445e28c43131214b429483be969b158c396c98b0b431c2c49d4073969a01cc62085a10e5a2f425e4c6750dc91cb62968529187a0efe064830f0dde0e2c1c686eb057e2f1c50982dd1722075c0e68bff0e6e292c34a83be8b4316845e8435186a22d422d0c52d187a1bbc1c5838d06222f1c5098b910e5901ce2b3807309562352111c33b066e09741468bc9138901ce1118bd1061e16840648073012a0452039c4f300e5088e5e884f3044622843858878844730f42b582bf06222f1c5098bc904460e244178c36969b0cbc5fc8ac9169a232c4848871188a30ea5fcc2bf0ada15ac2b38bf910d2209c47088d311962dec1c489cb17e629cc3a84bf997f22f445bf84f3187a0afc6238223844600dc01c82ff105d088e1888a130445311e1c48b1b0e162462622cbd118871bbc1c5838d187a2dfc5f78bfe97f32fe45e84a7d857e0d4453e4bf989e62dfc039cc43187a0324187856b0ada0afc5ff807317f20b72621c38b0ad615b461e8bff81920c3c15f8bc714260b740e68bff006e00d40884c4191c61c2c4674c3f97a22e4461e8c3b8dde0e2c1c68311178e30fc509872d98761cb25e8cbd112d92dfe04d80970b59088e1888b7f044530fe1888be6987b2ee44d94c3b90be1c2c41b4c3986aa1b7c12f8334986f0e341c589c4986b124c1ff841e986728ec23c841e97470b145d14c2d8dde0e2c1c686e10dba16945f78355089e273a60cc45709412eae4378013002e00543e24b498a562d22414c98106a60afc56184f7866e13dc37747b586a62bbc0e682bf05b62eac5ea8981111a1ffc425832f10522b0c22a85270e6e1de43da8c2d18322ed43344c179112211c3fd8c16986330144b08c2f8a362b0a0bac175015a04ba308c5b30c221752616c0a906721b4c1458752985714dc39287a68f530d4c44687ff057e2b0c36f8b5108aa14dc3d48bab00b530a600a87b28b8b0afc57783350dda099c2e24c27802a1f72611c6ef0daa159c5068c23184b128c4424c2396c60afc611803705f220ba508c4f3142230544078a5594aa1f8a611c56b0ada2b0c2978bab0e3e271437682bf06a60a3419a4b999732033a610c8810fe613cc4b58311182b0afc1a98ac316c60cdc377852f0ada30525d7c52f175d03ee41387db10d20e2c1c682bf06a630845618b630dbe2bbc16d852f04ce02fc07d872514ee1cdc375875b0e721ed4590812f0cd20ce40e882409843209c3ed886906a62b0c5b186df15de14bc1338790983f029c26a47918e3e1e444e24c1d8712242260dc68f134d304e1c48916946f1d7c4e2819b1413124c2d547918ad62fbc51d852f08e2))) (q (q (ReplayFast.packedGroup 6 0x5400b80130f85331615e84ea99030b9c05b8b04801b00346404c69801a31a2516c00d145919de0068676975300345d44be5801a2f925afc00d16bd2ce60068b38963b003458e4087801a021a596c00d165902160068084807f003401f4089801a0222020c00d0081010e00680429073003441c4b07801a2c1a523c00d148d1cee006873a960b0034582467d801a19f24ebc00d13ad27e600689f880d7003403549d5801a275233dc00d0cf50fce23183f2997b15c43754cbb84da094a657c15f028532961838abe993f0cec0df820c941f1a7c3024405941e101421683c49933135c23b84d49913074416082dc821f03c40874bd98d6a32a2426c04517b21f6420e461d8c3a2132633c40318bf157c2694c0587c230fa170c5770ddd03161ad80c505c12f7629084b8909b075c64586d113f920f634786ec90330f542db85d4901315c426a480594761262400c729008d1fe62b886ee8feb157c26a47f18a5612e23f6c6b70b1a1bd23f4c17102e61bba3f2c6c10de9003600687ec8fc30b2436947d988d612623e9c5ad08da125a3e5c36d05d11ea629086e08447148425d41dd94661d42031c76703b900c623b85f2805f0a941d5402d8af20ffc26940218b6e1c82008c0c9191500366638223005a00bc00687e106c20ba2007c2550d560a6c301400d84461f9438188190022003c00680630f660084018880481631a542f84031806200bc05888090b3318842f240b1816200c4008800f001a00bc1028a9f17ba1f32058c031005e182c2f2402180421662015c4750a0100860eb861b060e0af419787d3004231dc16e82d906b6172453b87550e1a00ac05f812d01611c361c882f902fa1bba2e4c66517a60f0e22886dc80570c1c0eb82bd05b20d6c16e832f0eaa00ac1e1852d815204b21e1c30718ee0af416c835b0dba17243e98011001e008400688210786024625287aa80571f6418381d7057a186c16c835b069a0b7463b87d30f9600b40158011001e008400686db1926327c5e985b50b7216dc41084510f9a1c6438f80a705f231ac1c18791138a0d0c1a2880108d2093c0d584e70122061c08d40638022003c00685990f52018c4008cc5107902c615e87cb00421b4c63a85b70e3203ac05f80b080c71ea438188190b321f941118011001e0034296806309ba139c3fc87c3094a326455740638fca1c0c40c85990f52088c296870d100a145436a8011001e00343fa85210f56018c25584ee80c7088c0318031005a00ac007800d005e0c9c0d584e30232040c426818d011604f41a5851304aa193c2f3470d860e1fc410f82bd0fa61f2c016802b0042186463b870d0fea14cc29a83e1194a1c7c602872b0fb2011c0d584e3084204643fc8a3b01d22c3463589c48e1b1fc430c8307057a00ac008800f001a00bc26e84e70ff21f0c07882fb05f207ec15c82330c521f042d9840316261ba42f9452d8fe21454008800f001a1fa43e182b90e1a20142968c0581921c1a386c307057a018c015800f005e18bc386866d046619640fd86df05ee0d341c1834305360952408c39101da0be23f4c32718091ea62cc870310321f943d4871510011ea618382bd0fa61f2c01086e10dba2d8c5ad8bef06b2196438688050cca32ba386c031005e18bc2f445998022003c006854d8e16203227bc5630dde13ec1c1812506890a261af87250f0d088e3f287030fd20a2427b85990fb22064008800f001a1f744068cbd0f8a0c1c2a682230e1a2002111c3890fa61f2c0108a4116521bb451982228a9b003c0068011197a1f14183881907120b14016802b1042153440087a9064e0be4074811f09c229043fc454d801a0044007882109ce15322ccc011001e00343ee880d10320e24162830d102220842cc88010a9a13744ef87f890232064006800f002220343ee830d197a1f141c482c5006200bc06482f71022201433f8bd70bd21f043178c8890231fc4383c3e10979166640c859f14222b2227bc00d001e00441448707101913ae2d986d285131fa438187e5051213ac3f084f71976204227bc7e50e0613ac3f088190b320e2416287d30f961bb45648a3305f20bdc5ae817d00fa1de41628389187200b4008800f001a00bc17382e906360d343d986df066a07f4629824089d7167c40c84eb09ed14b662f882089ef0d4c1c482c50fa61f2c01086df158630e43768ac9146613dc1a884550a5a30aa602c02d0056319a275c02d00560c0418283070fb220442758c6685131fa4008800f001a20041448c050f89331e3888810998b0044007800d0a56129441042898e0620643f487e507120b143e987cb005a008401782e705d20c041a686e1188e30e419a8b5b14660bdc2978a77051217c2602c59f180930462b48c10998703d426a4c0590020044007800d180a2b0c41084a510793306392878706b932fe2f985f90b7a27a265dc02d005e32ea65ec02d005e0ddc174459986020c1c2cc87e099770c7c1734cb986c20d0a594c38d165132de225844d097132d60ab8153097532ce10982ad054d32c61a986de995f1c7c656c9c519570e3c5ae86ec9953093c3294ca78b921b72652c3010022003c006831b064e1f143e180c905ba328e3698ca18b9a12f264fcbd303ae327625b82dc8b931b4c2e484b899370b742e784c0993315c43d54c97860e205264ac6a90c05) (ReplayFast.packedGroup 6 0x2d8c63b8c750da629dc02d82c30e321e941dd88190be61a645df8497032e15b42d5409d8e8217c203dc07b0106020403f879f17560afc275871b111e2a9c44f807b013a01844338083010201fc3cf8bab062629f459482bf043e2074049887307122b244e582f916ea158c5ae89c50e7e1d5c3b68175193d027638d888f0ad62b24439407b8106020403f879f17560184433871b111e21ec050809f01261f4454288a316c631dc04e807900f615ac5198a3d17de292c37583830a5e225c34687370f1a18a41c98adb0dbe0d341dc860310fe07ec619810b14f10276553889f0106020403f879f17561c6c447806110ce2a144518c7716c6024c3e880f90cca1c7c04e88728e831a6c376828f1a2d0276189881d0126027207cc71b111e2d8c189881d01261f4436e852f0e3e21cc04ec2bd102232b2030c87b0106020403f879f175601844378a7f11060414553889f0e36223c40e80930fa221cc1838b5b013a0c9c43581d705ba032c06186d317fa1d3c3af80f9033631ac51e89c4813b2a9c44f8083010201fc3cf8bab060e21ec53f80a1013e02743a081cb03ae21ac11781fb05ee0bec1c180e907722d0408c486f8106020403f879f17561c6c447856709aa29043758a2f10de0bc40bd8293057e343a437c71b111e159c40e809314821bac36985b30b6a2e52030c083010201fc3cf8bab154e227c53a887300c2020c040807f0f3e2eac553889f10f6028404f809d057a1d040e581d710d608bc0fd82f705f60e0c07483b902320d344374741857a028404f809d194a0b741a680bd07722b1c08c40618e36223c03084e1110e159c553889f10fe0fec25a81050106020403f879f175621ec40e80930fa20c9c435887303ae0af465282dd02a6307c06787470e821c640fe82f7071e0e4451b406180c2128c443479f956a220c03f808101062a14451871b111e1e7c28d8d148f3f21ec553889f150a228c38d888f0dba1b8457686590cca199c1a6889b17de338418083b1063621ac439861b1a421e7c43b4d218e36223c5ad881d01261f4462389cb058a29dc5ae85f099c321ec55a88830e361b9c050809f07720e0c5b3ca110ddd2ad6553889f0e36223c54288a30a5621ec04f8b6706c221cc6908a2710d6186c36e8aed0cb2226c3cfc343139a1e7c328868d0d3e2ad444b479f824a1c6c447808100fe020c2118ce10f3e222a690c71b111e020403f8083070629043778d1f910e158c68ec4ab11152d9e54288a310e61c6c4478877165214ac43d86e70142027c040807f13962b241d6856b1a3a0c045b34d1d87120b1438d888f0a56207404987d10dba311c61c8b5d0cca273a0cac2bd0329346e29586dc89d313a436b4d1988aa113c2d64a098ad628223cfc43f0f3d345e2d985f49a2b12944454d138cb616d454b85d3069a072c171479f80fe01743cf801904a205023cfc08100be1e7c09f825290df02f416d80e110dd028e05180a10cb2196c3678621112534462b88a6e9a1f20740498a589a1b19645914d0b8dde34260bd84d49a0f14d43704d058a660f7425c43e7994e0f9a681c38f0dd9302e23d8c0a9a0307a41744cff8d361bb267ec0e505d133ee09f834899ef1d2c0664c4f94fe2eaa56ec6650db92ab632d85d2953b13e431d86ea8a7b1e8c24b45398a421b72268cb3f042d0186556889700c218845568893151233dc43f853d0dde1bac149817b103a024c01689c510e620743e880f305e2313a030c87f155a225c29e84cf010601844498a8919ee134444186eb0d1a1804253841489a303a404f809d07c22a72030c87f155a225c29e881d012602043e88add1146018467b86ef0dd60e0c0bd868d0526134432c86df0dba0d340ab8539110614cc01684d3138a0fe438f860506b20d54437887710f633d659f8ae7042d14e625384cf0106105430044d181460284367406195ba228c05180a10a2a1b7432c806115561baa030cadd114614f428a86dd0cb201842b384d1111e14e44418cf507a2178256ec67f155a225c29e80e9099e020403f80830bc20f4467d8bab15ba220c1f68415010201fc04184a5111615c4546ca8d0dd52b7604f809d097a02f40648adc99f7178c2f083d101d2027c04e81e919f6220c54ec4bd017a046c54e886699f70fb4254879e8a7b33ec4418cfd155a020403f808309aa20245fb8cf71116223c28a8a890a7a12e44518a5b87a2296c36e4cfb99fa028c0508cfb0a2a018429c8543111e228c2b386eb0d1a33e436e4cfd955a225c3108aad151233ee67b84d499f319643674cf78146027c2ae85670b62223a091c121024602cc0814cf58146027c269855d0ace223c2d88cf38a2a12e2556c71b111e159c55684d299e3175436882dc99df01f43b7820a99db240c4998ae3125933ae128865499c70b9c171816519c533a61718ce786d20dac0354ce585ce0b8c2f185e502ca118c671c27b00d52e56149856717ee05ec5ca84d28813159c37584d308f21022670c51b0ac613f266fc3a10d721bd266ec24f06860a943294cdb86ca04dc0b54cd9896612c440a446588ca05a40354cd782b2050a5c0c50109f205dc0a68b8099ab084c3014a9b8cca2a6a669cbaf0b4a169c2498151139d334643980150026005c40a4ccf8052009c2ec4ccd8fc20b1c3904ccb80b61edc3344cc981b6038c0a14cc790ce)) (q (ReplayFast.packedGroup 6 0x2d5e25184a9094e007c252806700d22d7c0e581c503d22d5c478834d194a242a5b4c065048a2d5e1a183490746050a53ac2510ca633ac35b844089eb0d941b1806a898f179c1f784c70dca0dbe1b8836f00d513160358a2d16ad02762518a7512fe12944b88b69110a210c3fb84a9168625f404e834d195a0d241a181890706050c66b86ed14661bbc03381470d1a15745088577098a25e42da865b15da1a5c29284f50be2192c12e8a76898b128c25484a7003e12944fa865317761b144a686c30c3218042628976813b221442187f7152e1b7c37089790cb2199c33285270ca629dc346869f0dda1bac4bb817f0aea183404e4b438946345253ac4a314ea1bdc4be4a7596d2128c25484a7003e129466486ad0d5e29d400a86df07462d0a664c9711a3e25e432986591a392da625184a9094e007c252897104a225e45b4897f199225f468fc65b1a3b2cf4687c70112e533262518b690dee25fa55ec2e3157a0ba25b4c4a30952129c00f825112f216d42528971038e0914197888510861b9c3698d0f0d1a1a54347869712ee180c31488d516d225f458387090d8625cc5bb8237144623c464982c30c762e025b4c68d094612a4253801f038e09444bc868f12ee18243018415011a253431488d50c161a5425281c5110a210c3fb84b5155a2a5c5b481d7069a1bbc4788383068a33241744d0f8dce128c25484a7003e09444bc85b50476191c375865b14221c244be4ce78946242c18388f106020c3449c88b706c23212262c4a30952129c00f8251098a339c6874d158e1624e2687c5b30da6345c3768ce985de242a673c5b30d1a194c32c866f12fa174c0e586d30dbe0d3416882e911e133963768a330f39338e0a1806b03120dbc122834299c30c041738b7a88cb268430d88e2804300842324ccd804233a265dc02119c90036010800c98d300846344a2d804228b233bc0210ced2ea60108ba896bf00845af4b3980422ce258ec02116392cb60108b2c802b008400a40138042004a00bc021002d2c1e0108b06948f0084523473b80421cea33ec0210cf9275e01089d693f300844fc404b8042012a4f7c02113dd01ae010806a93ab00844ea467b804219ea657c269198132b61a48343031232ba64fc5b30c1a1742641c0210a8a15040354aad8b6a2ab2636c27905d1309e0108017184d118e01081ef18fa17942318ce298c32efc36882fa98bb243c102899098b300846734c4f81ba0c741724c338ace14ac5518b630b4e29cc5f786ef0fd20a4c4534c298a562bb260fc021002e30a25fbc4010926107a2a5c0210a96153c0354bf18caa194414f825297cb008400a8013002e1eba5dfc2050c2e17da5ddc481079a110221dc01d087609525d9c6bd0de91b1636285b0972b16cc5384b8f84d2332a5b5c61907c2106a5b4c5b5152e196c57686970ba62a6c0ab82650e4a1c7c3d389c50ada15dc29b4b49826e0d225a0c68f11f52be618688e68a5b081410381da82f313fc27c81790a592b6e0fd8d16820304040424acb88fa306217fc389058a0bfa563cb8b11d12ad61088234954f09dc1a144db8af61bbc0bd84da954b1bbc37584f9052611d43ce4a4588062912547cb8f11d1156e032855a951700840098c6895132d244b1852113012a160108015002e004c4064a81854621ae010886a94eb196c3508978861f0b3c53a4011861e004253fc31318b1000e167800290bb18dc42e46798cbe19e22abc02102b601aa2aac55500ce155a53cc6d1199929d610f8c60947f00ec64140038dce000a51bc0391765229e04b8aca9147201c5dd489f8d023172005c3c10015226e30f8b6a912f16ec5524893807631b2447c6b10c11070612f81c0910f0a6c5f84883838a32ea43fc021002a004c00b87c090f7008457c48778042004c00b8015107121ce0108a3e90d700545f2481d8a561b823e8c9b717ee25f238dc1f30bcd0086010887e8d0b0b1417d40a387061bb2049c2c5140d020e1c48b74810300640f48b048043008443d407f842e181a03dc0bd09810086381870b114e1c6c447808100fe020c4518021113621ac03d868d0d1e028c44b4021914e00844498685112e1c6c447807b103a024c040807f0fa2020c43986eb14de1a6c44384ab1116146c37085a704d21fa466948738e36223c040807f0106159c68f486f8ac6146c2d2486b95462ccc68e888690cf159c53748498ad6292a3cfc0e10eaf0c84173474f84ca098c11246118c42180a03dc07b0db913c60e281f4846f0db4372419787c2072c07cc4c1017a0baa050c2510ca5027e07082e880f71c6c447808100fe020c295851b1a2a220a010c0211501018615e82fa80bf16e40db85d280bb18a411b4021954e227c5478083010201fc3cf8bab00f621ac0eb871b111e207404987d100ba228c5b18c770b9231d4399802105861c8440c887e80431f440498aa7113e020c040807f0f3e2eac38d888f00c2219c189805d114631dc5b1807b10d617243998c7503ae207416e86d3017e008202ec5c7013e2a24553889f0106020403f879f17561c6c373807b16d221dc43581d700c2219c189887b00be01741b380a105ba2adc05e88830dca212426684a309e10286041808100fe1e7c627409f90f62a2c041808100fe1e7c5d5807b10d62aec0eb861108a616cc03088670e36223c40e80930fa2) (ReplayFast.packedGroup 6 0x1aa0a0c4b10281364e0b3816905d11436046850c8283129453281409a83247437089f386a623aa379c84305c9143604783ac875f1b844a34141894a27cc0c881411ad214346a0838307920eba286c14113e61bcc286865093e727cc0a083c91b25365662c82e8875f19442458017075d364e28983410ca90ebe00983ae93e712940a08d41096227ca6bac4b3010927ce1e483f100d22fc2152c2a50ca10ebe3ea855d0ddd05066a08d75028235b44f98383075e12cc2588d710faa1f3402186ed107a1a34693887e875f0e6c1d74d85803e1f2453787c0875f0e844f98d72828336140a083af0dc935be4ae88e5135625fc6c988c699db26bc48c89a915c6238a0a0c14113e635bc1d6439d925633b446641419b0a3504252839d13e605021e4c45907920fc2406c84305d1050625884b31ae23604406882107a205042c087f1089105060a085129b27100c61f4d9180461f5a6c7c923155e22ba6c6c4b11b1712cc40f49f3811a27cc6b24d899b0e2522509ca130fcd361e4a1883d128136166a084b1096635b404283a49b07023c1d24d75894a35d26c0c9f3079202225a0cb4111f135fe48d8307120135f634789409af70f1c20a4d4d8cb635326bcc9af0d1e26a26bbc32105c935d625883f49ae735c443d49b9937225126b8c4b1096602226b7cd411adb12c425980869a8312946a04d6b849607226b1c3a1074600526a0cd411ac535a6152829d0ca5359e47289b512020c4447289ab13b6246a6b1c01d07ea0fc42ef84591ac635960c881890a25358e00a8873053a07226a0c08d1a82023c6b183ac954325fc4d58aa112b9358e6a0808f011a358a527c2bf149d358e38183a49ac316ec2fa4c5d98ba23620a0c14100ce0fc26a4cd4912c9357e047808d075535764ce89751336254c6adc403112d321618e8c849a8312946a04c1b983626b26a9c99d0d1e266a6a0c38307a2356c6a08d530aba15fc6ae870b0dde25226aec3830dde35466a889b69aa7356c00e83f108b2188431785df011e354c2894d418b1a1ab42558d409ab700741fa4d599352214c4c8896711f230cc4bb4d57936e25f42b389969a97352c4ba4d559322159c4bb4d538682086c0e44af395e626742dd899a9aa326643f8896e9a9f25ec2b389949a9b16d46494d4b8ace263a6a4c52b131d351e2da85d49a8b0af417b4d43857a276a6a0c5df003a0fc422c845d0a2612341a084170bfa072269fc52b127934f625283f498e311741f84165826e05941a44bcd98e21b4c1c78bcc9a77199413489ce9a730e0c3774d3780d610dc5964d358ca619c439d8b4998b22d22699c385070e2712698c1ef1a5f0c6c1754d2d84061a4c2fa4cc9802a332202ec2b900b92ad60f08ab49a5718bc2314d298d621bd2687c2111a1d349e30086090c4a085a692c6251a47078c4fb4d218c4a180a5cdc1271735347e3aa812c9a3b10440214d159502181a687c6250c0d339e30486a90d56005266bc4110c11332600980170fa932de3b38732989310fc5f84b6d8822104c009804296d3005c0098015003d1f6620e87d908412d5e18a804502212d0e18a8045044d2cee31486048b5f07a4173411f809a047c08c85af09d902c634b80b0957f32dc62449bd8a4213fa421c37506e601aa138c65704e2221a420c4b109661f022c4c8b1098b0c34482425784de095a244c6030912181a261c1e90bcd027626284a3098625fc04e89230b120e24485458989460274491858903f62dd448545898946130c4bf809d1246221442184c70d1a242c16283890e1a0bdc5ae86d30bda25dc67286030b6a18844ba44c792fe272c48544c58946242c18084a30952129c00f8307061a0c2c47888b711aa03844de44c38e06128c49c437b849a00520f2c1e506f20ba219ec4150c1106060c0837906f613120c0c2e9195a132451686e4813b128c2528971110a210c3fb809d12ea16244bf84c7069a06041c1833d0dda28cc3778b430d1a15dc4be86df0dc2196422a85270ca625e43318697139d0606251809d12ea16244bf84c7069a12a4253801f110a1fdc0c0814706e205744be834b0dbe1b8412881c50cb211544bc85e317ae198c305862f12ee1c7c46a868f153e225c41e86eb0406224a0c0c4a3013a25d42c484c7069a12944b88ce70952129c00f8b3b06962d0c0a18b6d12fa060437085150a3625cc26181cb03d223c455f890a898727e436484c2898f128c4bf84a9094e007c25284c710820d0c59dc1c5048a2d7a420c3830dda1a3442083490312050a263c4a312fe12a4253801f098e0e0c37686ef0d1a2844420834903122cec00a839712712cee04787150755210612881c712f220f466444c7894612944b884a9094e007c1a18345167e092c12881c502be04c40ac8979002a131c4be884112e62cec2458486898f19fc2634b3b893a130a243c55d090e1bac3048a758d1e25da261c5b10986179c36185e49083146c27b4589894602744ba84a9094e007c252897116ae29d45b4806b16760d0c1a2824b024a04c437b801512fa1ab437a855d0b12210427d4b3b89462cea664c61112ed32b607182e894eb128c53a8b3b873624e253ac34d094602744ba8b570952129c252897114ea0dc44be86e10a36343a53ac01f148e01ac53a81e704de25e42f18bd703920d2c305897703f62db42dd8b3b0be9)))) (q (q (q (ReplayFast.packedGroup 6 0x17e410288149bfb20b4329868d0dda0e0c6fe813d069537f64168015154d32a63528ca89b2f14ec6cb4de98e2a24d2553caa703e5362621e86a30ca1143e287895698430d646104d59995e1b823fbc3590dc1155e15e8a06830b129431780e70c16061425585571b1212c425985e703d2336470088408aaf36246ac87f712f2264c2b385568fef1a3c44b8a9f1bd237f437584771bde22143fb88d512be2534478856d17e60ff451b4e018f662b8c3e6455b80d2156a6ffc01f0ace1ff26fecaa31bd137ee1a28349053a09526fcc96b11c223f448b88c306060af455b4d5191be24541028d509bef0e0c6c34d7d945e228a1c0c2770701061638a860b0c5e12ac49c89431b1235f40c289409beb09dc1a34df3963625226f8c8d512ee25e448582051ac1039e25280e708c212c41f84deb91a608144844de58b7617da15bc2b709ea09f26ecc5671669374e38888289b6324c454889189b4f243c295890899fb33f44c94da3971624c26b7c8d512ee2b8c48540e78962039a6a8c95711be2d0c4604ce98d9216c265fc93f14ca21644a14c6991de075c46945578aae255a4f6cd7d0dd5177e07880608b03075c556457f802e08641534557934a143e5378978898f1b6c2604487920a11b618588ce882f1c4443d43f58d421bd21bfc9ad133a23ec46f891503ae32921b3c2150029061e12281c881cf12941fa862d094a039c1fa41419b4e238a073c621094a0f2425584b306fe0f4430580e70f8a1f243c1878f1082007c2018cd9057a281c20d8a6f15a21f3423686510d1a32fa073c4c706fe177c07384a518e20f2425584ed0e12105c1f8806900ce0504675862f0e2a182c25584a509da16042bf8381167e155c6d1868d1b121bb44a089431ac2281c6748185821a24d2073c6210bbe12cc252837f07a20fc403380e7030a061c1b3803d10421f1401f8a7b0f86046c0d5881e86cf131c25283c907e2117403480670956105c1bf814106ce1c541c043678afe2cfc2ab86c11b45061e0c284b3094a0f440c38087011202146e94187895612941bf81850792131c1e8860b19d6061c6a88d591bca1a3c6f48aa312be37bc25c4187830a129438189ec830b1c2426386e506ce12941bf84b307e2019c07383d1030a00f441087c5007e021425e80c9035e046c3e141858956129426386e506ce0dfc25983f100ce039c1e485df02820f443058ceb0dee18bc360804d1b62143c0c2834b0496071c6b7811b01d2061c634855d09aa25e4243897e9adf37646b74db1809a12ac25284b301ce144c09e833f035e040c08d84ab096636c46b74dd99bd637626ebc25106950dfe252837e990b0d846424d85927e299632d894286ff29941bf4d6b936e26a44be89af1ab6256a1bfc37f07e933f629589688b071d044e7457f827a160c289437f8c5a177c5eb837e8aaf35ac00a437f8bbe131c259823707e2019c67e89ed0e2e131c0a0837f046e12cc2ef83f100ce33f44f6862f07a212ac42885570aba15fc2c18d85002a092c287834a8aaf12ac2598cfd0c16144c6eb80bd0aae362425e896711a62b8c4844dd785d20cfc6c48db1928636c40fd81c9103d27b638089ec99fb0d846378cfc93db375c26384b302820f446c687e50b1a143c4f68dd29b031a8469b4557897a25a21bfc45906fe31642ef8343068a365409f8557049209146c044c7894a0fd431684c69bdf37344be4dc19b8226a26f6c4b9126d37a64a88973132204344c94d3d8e0625124f5c9f31239131e69e862113d6131c6f4870b129212ac49e8deb9272250443389349bd31c24263c4a5098d37865c5839c9b1326c44d588e512ba246c4bf85bb1ba9131e25584c6954324b446f837b1229131e69e89eb0c4218bc6f083d10c162a846c48de5098e0e726c4c60b1bc234f4310862f13d61c54550839d163636226f3c9ad11c2269c5718916954326c44d588e5123608142dd8aa09bcb26bc4c987f112d1131e2638d55174d131e54f868f18ba1bac2b384c69bc724c4493852b1241061e0c781869a9f353c4da4187830e144a6f0c4a5079221421bdc2c506160dea6efc9270ace248a6eec937128e1fc449e49eb8dee27aa6edc977155e22fa6ecc96311ea29ec45d49eb9bae27aa145c339066e0a2c1204dd78b1e05043f249eb894a27aa6eac403177d27ae0a089eb0b0316043f249eb9a7a05044f54dd3802a112454287f1104127ae25584b30fca0f44310862f07e2019c02684ed0aba1c0c0d78103128e374425e84b9017a3734295811b13d537464b3895f14de252a6e7cb91111937364b9852b12bd372e65b81da9b9312f40aa84b89b8f0b1448b483990ee2d4c41c4dc581e628fa6c7cd8f120502ce059803e9b870cb44184dc18a56264214fc651053e19526dfc307062622b26dec929139624425d3cba7125536ee18382da9b7325b447f8a7b118936de0ef81c89b6b32c447a4db386a60ce21bdc38913b504ee1bd8652826704cc09d806b17d2021257bc97d135229bc4ad4a8f95ee2a3a6d8ca9f128136be54a89489b5b2b2448b4b97972e24c26d5c68f139536a6488891516de21626d3c1d711fd369649f8aed12850c7e18f82e49b4715fc2464da192220c1c47b4d9f92f2159c4c94d43934a237c6a189149acf246c48082bd1acd36764978ac311f9366e18589da9b332e2c4994d978a7e) (ReplayFast.packedGroup 6 0x8bc18d887a867f15740498adb0cb21cec2528137067e2e544d0433f8cb21b7436f8515069a0cfa5cac9a912b62e544b64adb81262b6c0738d5119f5359e21b8cea9aa312c45708d5100d612cc09b8d670f7935461248d7299f712ac6a54adb894a2b6a619cb630b052b6e6a88cfb0c16354425885b315422b6c6198d729b3f208429587fc9ae7194c32a868d0a221bb41c1834a9867094425584b31aae007c3e2882118661ff256dc60b183e354456d84b1096612ac6b982511bfd34de0338d369ae72d2421b865496932d240354adb856a12c42598adb19f725544b38dc113b92b6e12480690b6633ec40f8be91b6e1a3456d4d6784a2375c70186529ab332a400a4cfb89ea042413e8cfb0396077c55487c895c3127c5704d0786d20ad46834d518d821c5425884b30ca6094440f4d439aea0eaa683c24903d609f2203c699080e17ca60fc0930c692e265c489288f371e6c49344978026307a1f1c5a70b4a1fa42f887a1092e0f8c22785d099df00343724cd994962e743774c83988e2e725fdcc5917c30d141a1813716310a165fd86ed050a0a3c1124bc98ce2039c5704ba984061a6c68b4b2f88aa174258cc24900d52b8633884370a7714ec23343c38cca0f0c64f4aa1807600e42fb4a378b661ed43a08a1d0dd205fc68b85f3007211dc402874493db10dc23349e386b6341a4ebc70b1285210613684f0906b346c2958ae5185a3562402c57b138a1c7c3eec535196a1b823dac3e30cca17423c3c7250f0e1bac3778695173a0d723d2caad10ba2bb454b88970e8220f4132845102ae31ca39ec70b127d1b3638589408d970af4369464d98fe19320c2c8db15662442049c0930e1606144a444db875224720c2c093087219fc0c284db0d96179c0f881e913ae2fc45e4843700191b2e3658bb901251b2e049867f030a1c2c317891d12822c6c41e8aa089b7024c384867f030a18bc21c860b1bc219fc26d85e68c9f07bc5d485e68bbb0374175423b86a632c432c823a85eb100c17a8ad0881b23b41838906854f2c644774093854e10e4049866d081a17742f381f103d22fc421f84b30fa917764db862f136a19b421c88e5120224cc1a982bf0bce0c44597440d812619b41538439081a179c0f881e917e210fc2ee84b30fb9177621c840d012619b42f381f1054e07a43178bf1087e177466c884106f612cc3d945dd89661eba206c2a70c5e10342ee42778e4e1e9413b45dd925e23f447089a7122e08141c4830316e908ee19a86ed04762b82206c2a7012619b431784390c1610320b9c17d02e5176e20186ed141617e41c5838d0b7e33ba289c353057e0cd2282c5bf190d10ce10187b4881b10cc206892a886710cc37689cb11960c3c473440d951e2dec514883310ea23344748903040a276c17d838f081a10ce34688350ca5103637585f503fe17e444985bd0e3a029c4f182dc82e705cc0894277883a107c225849881270a9c13b8933135626c4049891a84ef18bc3058ced054e18bc305827686630d541ab833117c22e7213bc2771bcd0e76466830b120509de1ce84330a0a269448982c5071209dc62986de84ef269448989cb10a62254162843306161c3405883891872201c1ab840d14ee09dc29984a512cd14165508ae3112e2a7c41e87e310e2241c20083fd071a28dc1668a068873176c073443391ba237c6d588ca881b22544298807134a244c33082c50e1a272c0588a76867f144c3278348854f1b0c0c242778dba33b20b2c95b023f252c29589508207061407385e7020607a408f83a107360e8c6b9411f81ce179c08181e903e210340c2811f18b21b24233816508720d2a0b2cc59085e0d840f4813f027a0cfc317821910f61abc04382a708661b342ee411f88720d0a081c0e70bce072c206862f030a182c416827703e600643658703070204dc0b2834b0746129419584ab0206047c6fc8505127225042dd8a07120a0af44768dd511911b2e07383490d9204dc035851108cd09de317882d030a09dc0f38d71068615fe1d0839b074621ea206c18501ce179c381840d03d23632284c95b080625f2282cd51134910e66b68254881b1c0c380862f105a1034641873d0a120d22206c701094a156a0c2c0e7030a10342f3843909b718bc360882d0ca51236009881e881b10343bd8184881b061438589450c5e039c0c285e7087220b4384840d03ce070c4eb86e50d921b04365837100d6119c217848d070612ac3778d55107a367a246c34b054e04f400a440d8c5e061407385e708721c2c5be882d03e609dc3728cfb081a15742828c27070627b42464439846e07c44eb440d81ce06142f387090e1618bc30586c90d82207c2068df7087112366a188fa887307cc139882d184e04f42bf440d887212341fc840d09b626946aa89ec89b7225c4a1418786c62cfc0c3418581ce18bc0c284db1b1232a466488051b1232a4664813d1ace375c6fa4d678706359a6fac5e7184f20b46fa81f2900b179c0f48804957f004c61344db830a18bc073860b1bfa179c0f881e90956136c402c4b11ae9136e6548d8910fe005c0098b690f1e1ecc3e48033080630242528a6f09b6380441085670d1a1a6c55f84490ca234dc3938d970a220dac3d28805083e011466381a901ba05aa6fec1851952362431780e71bf9380e1c1868d0dd937f66fe85e69c03)) (q (ReplayFast.packedGroup 6 0x20ec43e891f129623b41e180f913c63362168c895100e25544cd8967135223e463b89e30dd61bbc1498d0514ee1ee434e847908de2daa116c22d12a629bc2558974845b18dc2d9822d102622844ad896d172a23fc1f08aa903b2354422a8372845b16cc30582d1143a1d045508a4b1b9e08b412d83c30b660f8455483e3106a23d2116c22d12950b46305874114961bbc168825b0b660f8455483e3098f1c5447543e38da60b5e16a84bc85a3252c476887d10761fbc1e18c7713c629dc2f88391120d09f631b801f012609f4168885f114226a44d0895b12da2e5449885b314962aa413386ef128e30dc38a8771132e2f0c33542d184fa007c04982d705a22254429880712aa259c49580f90dd61bbc1498941071a1c546e0899119a61b8216bc2cf10062244427895312ca24fc38a898f178620d2168c27d059e007c30585b305a2292c16b83c3143a2a843778dcf07c6258c490849f81f2320a1f1c6ef078616cc5388667106a0cfc49342d785a209f400f860b05ae0f8c035814714961bbc38a89370b660f845548027078629c462d8aa10cce2e7448e43e384b2292c3778715123a24dc41b88790fd60f0c19fcb9d066314d462242d18b660b3c00f860b1bd20b4216bc49f17910b464a5887d10761fbc4a887b5106909f660f81db003e1bac377868d070634dc5fd425b821224da116c16507c625420dfc52f15b9007e00f819f037d077e29589dc83b719cc68341bf8956353a0cfc715128904ee54f8897107a0a3c23b889307fa05fc39f87490eca1db454181bf04160e2463f865f04b6174a00fc4a5003d03e63338c22803f007c0498af30c1613cc07c88031122213c4cd8d5312a626744d08965153e225c086883d051e11dc1fe817f11261d143a487650a56346c37086630cc20cc4214864c81f3024c00f8c1f0c1613cc09d81df15e6087c168819f15e60b443da82cf01f208b42ed856b0ada311c6148d1b1456226442b89a50cce160a07cc2cf05a22bcc10f859f01f22ab454b8aed04ca076a07cc59f05a22bcc4ab8aa914e2072c13380f88277007c0498af3183e087c305813b03bf204c45089a9135e256c4b68b95153e225c41e83e11526197c13e413b85a204ec0cfc19f067e14ac4ab88fb14e231dc0ef413b85a21ed419782cf05ae176c614852b1a3628ac44c89570dc20f8409d84c68bb726444c987ff111a1e9216bc2d7067f196c6678a7110fa1e944aa42d78f6a167c279889910ae202c4d289570e822aa45388267146e28cc40284ab12f103e61678af3043e03e40ed82d192ce25a444087f30f49076e0ed8ccf14e221f44aa87a512ad076e29a87b50cb61b6c44c880b134a255c4968a770e6628dc3a089fd0e721d9c62b81db05960cd207ccaed158a36944ab896906360f8407c427d851e3724639423b85a21b4a0efc65b0cca2264405895712d20f8429a8a7b0e3e1cac3d180470fb1067e57686e112ae25a447d89fd07c20b5c260401f8d86129419f8093003e24a44d08c1f12a6266c427889103be039c2ae821f0c1625940cf88f7057e0d4c5618a7f0a2a352445e8ae100d606a467484e312ea15e411d86e90712176a0cfc01f067e077c56d855d183e024c67d80e715c2365c035819f09661ef20cfc1e103d6067c67484ab0ead007e0ef80e7094a007c4b6895b135216cc5548b9504ce0f8445088130c6e09f44cb8b8706e737245de427d92da256c4d485b31552099c45088130c6e2b846a8806b08aa051c5de401f867e077c56d8c1f043e182c00f837304fa378c2598d9f03d605b43b4856b188e14ac2978967107e22043f988ef0e8217c43e0cc7714ed1da6279899112c622343b482bf18ee28dc11d427d8dc21b74134827c86e72b6c0738ae100d612cc0a3859f0c161f042558373057e1b4c11d85b30712244a1b9c8f911da23bc43687df10560dcc47847c189e6248447487e7106621d449587af18ee0f0c3a081eb14ee28dc0b68a330be1007e0ef833f183e007c259860b059e08b456d821f0ed2159c2b5856d0f8212ac6f747c18c16087c56d82cf0ed2311c37086dd069a09a433287c103c20b8c18d83a883d736240f580148ed326444a887ff12c622343fe85b307860f840da8a7113fa199c0ed87691b921cda116c91f1242378c4958b030f8a1b820b3c1671b2608b41724adb803a31223e0c7c100661e3c3c185828f8b199448f89210fce21d41f084c10277054c657401f896615746cb84b101ce2b84035860b0956007c3608d8903c204ec0cf8ce90eaf13bc06e8756875337b449a83e1126d007e41087c100661f243c78783003e0dce1f085b307861d042bc85d5193e099c40241eb8d4a04ea0efc33f0126077c15a84a5012624a44d08d4903d62b0c47b42b58e2a24fa0efc4a503bd09f637086dd0cca0ad42b5856d04fa2b0c1ab88f910da1f7c415858284fb1f9c13e42b5924e2b0c47a427d91d220cc43a8c331255077e19f87c503be12ac6ab41df983e12c40f581df096609f20efc2b517d2077c346834d0dc2378c4e58da683d712c460f82b5096607ac6f18d9f17d2077c3468373075107ae0f58ac503be021c56d47c59a2e307a13ec7c50f5e1f0415f84ea83bf077c123827c9a2f1c54258860b0966207c1238be91b6e1a340fd8d171281108602384209aa3256c4ee896c95b70214044803d0082) (ReplayFast.packedGroup 6 0x12ac24644f18e2224da246c711123a252458d8a4112710cfe04a8705067d11b6150821c88cf36f44d1444987c22572166c01305990cfe25280950e1e0cfc4d48967012a25544c8862d03be266a19fc0950dfa18cc316860b067e2574255897f0806215219fc33f012a18b44d085b31b610cfe04a870f012a18b438884ab127e0cfc210c923123e219c493433f88420cfc5648906884318cc2d9842111b225cc6ea890e8843182c51a8a9b188e03e45948421119610b653488d4884316cc5508ba90842100c2008885139d10865508bbf0be621c434c89ce880b307449043af968224021d4cd5313450e964b4868f12dd0c0e18188fc86e702346c1416988a22cba099c31b0c9d040e18d86f2812b007c69e8133003e025437b83a50aba16342c7858b020619b41b98d5902d1040e00f86f702050e96305801f026618bc04a83a502071b0c08143a58d4219b466f84b10ca6362412884ab1aea2da4009887f19a21e3c01987c90f661e0c20182050616135c537817d177e17e436885bf190e2d7423d873e812b007c04a858b0aba1c0c49a893906fb29bc4a04095803e1bdc00f80950fc9094e4908deb16ea2422086cbab06a62f9204ac01f0e06251c00f8133087218bc36187010e061b04252837d0706025413f810d1bc6369c23682c505ee31742958252821b182c49a893d12821b8436e8269128619842dd8aa1075102561c184a50c16007c09984390c5e1b0c38087030d820df449a84ab127202540868de303d6369c23682c505ee31742958a0712cd043630589410dc21b742018a0504d2250c33085bb021a2a841d243a9895624e404a84031416281453785f70d2215a41d48dea874b17dc3498691074a37ac0b683a9996a273a1becd690ca6220c2f343738d8632a2099c01f0e06251400f87030265025644a809510f90b3600a80170f790a762018ad1045b17dc17986d283d733f44d741338266007c37b870103b712940c1c94702cf36946a48cfd126e30a449e41338d8604ca0b2c35317a904ce252801f0e06076c0b3801f0c1613cc37b8701126a04cc3f2855d0b1624e426a89bf02ca35046f18d4913e61b7c33382cd126d059653789a88267059c00f870103b61bdc1be86c901ce1a8411689ed096236340f58be90266060c6c0816b13722a3c05e816512da23bc49089f305b508b6350822c83b7007c381801f0d420a7458e8653049e1f942c6858f03b50a761d181eb1b19094e6f58966845b141c32841db802e12320b3c4a50d86059a0b4c013002e2da443f8a6f0f91059e00f8703053a007c37b86a103b6059c3298169045a078449b8165017a0ba41a683af096e37720b2c4bb097a05941f08d49134105a600f86a10ca6076c0b3806515b613c4129816900320cb4582416982d2207a129c16700ca007c350865309e2076c06e822d03d6163c67087e507060dca116c0651ada094a0b4c0d91b85059e0b380e702d2007c3508be9045a1942166c2831a9237042958de3111a0b321b9c3731281076e00f86a103b6019c0328b490ca20944116c4b31875076e0b3822d03b618d2116c0e702d308b40354167803e1bdc14e801f0c6a0ea40b481668753156c6c04373920a24745fc88ce853b1c0400f419784a20722049c16102c60b9200fc3a90e16129400f829d126626dc1d48093134626ac2d989b512de0dcc4cc852b15861b840cb8900878b231c186891a859b16cc36982cb059a1ed429a8a7707ee0f1438c885d0809065e1a686350636065a1b9c71507510a7600f83a90126268c4d585b3053a0dcc252896e853b12cc14e84b109ea1f541fdc6711acd0dce4db89a30c1621941b943e3934627744ae419792ba065c55443c587b61b4c16682cb0e310ea600f894886e729b44ae429d896612c43ea825116620d240c481370e7607aa0cfc29d068904ee00b8448803f067c049801f0c1612ac6ae401f803e1b340cf860b0126307c00f8af3043e13cc1b983a90d1e1c2c5508b3510f204ea1d4c19f13ae007a1b9cbff003d0dc63a4876518fe2a0a137c72b0841067e137819f003e024c39e86cd094a16cc1b8866f0dd61a3425586510e161b946e886d3086e24d40068a6f07c22aa416b88f086e3145438583a884df2ee400f419f8126007c39e84ab033e1c246aa419f8b661c24337819f0dca1b4c36088510ca610dc1378cef00d60dc41b9856712460afc4784373924e0afc47a433f929a159c4a8419f8a0e214200fc60b0126007c0cf84ab1ad63574579833f112a214c4038955134a196c2e98a9b05a22bb454b815704761e1a19fc33f14960dcc2018b13143a025444b8a4307f627a448a4373966a25e219fcb3512ad0b4633385d304fb099436f422d886e1b242334095813602544428403083d067e2528637003e024c60f860b09e608b4407885b113a269c4cf8959136625ac525819f11fa0f842d989fd0f6a31dc4f181d114ee1ccc1fb842d0da60b0c39083fd0789067e4d9896b0b66182c4ac83e113fa072c0cf89950a561b842608945069a02f4697422d8c6e007c0498c1f0c1609f4168822d171218dc16885b3067e24c45c688fe867f18dc1b98a4b067e20fc44087f3124223bc15f835307862b0c07c86ef186e2e743a48155029a0b7c0e8828a867f16cc52583e11552009c1e18a7118b62a84377866707c60cfc47443738fde))) (q (q (ReplayFast.packedGroup 6 0x1b0c20a8653111e0fd60e3821686fb059c3f2857f06fa0fd40b347e58d6e10f44fa8d7082cf1c0c0b346bd92160c1c478458d8b6a1b2a19ec73314ee1c8419e80f318d5059e0b3858d128625042dd8905152224722c6c9050dee059c582832f128224f44a389430b7614ac43c87eb0da60af437086dd196a1af20b3c4a50dee163449b894702ce188458d46af927e18ce30c89348b1f18644ad458d8dee250c5828a2506fa1a9c37a8383065e24f44a38879120a14ac61486e109761b7449f81530cc2184465781fb087635121d0c26d04a90cf62f8871901e63262152c0bd0f950a5e4ac83e1133d076e4b189c9131d060e37e8703128a0df41d086f703061ae4381833d12722cac58281db067e0a5c0478ac50fca19641528c190d9d076e31986c31ad1060e38189050742060c19f86af094a0cf437b858d16561c0c1c18937128224740ed89470fca19641628d9b127a233c2958c7d1a81060e252833d0dee16343578b2b05421c0c30881828b1b1c0c49c43a1867a0e843578703165624e219ec33d094a1bdc3f7833f0b1e16343818b21928e2c6e3fe893c8b1f0cf43f786f70b1e1c0c4a08947163614ac49f891d120a0b146534b1b924e263c4878a358b662a423f7c37d07421abc37a46bd8cc232ba2c7c4a50b1b1c0c49b41ed93f207b403545698ad2330a19ec4cf011e0df45d986bd054212c419e437d8b1e16341be846b8e0621ea141c70b10f503de01b80f6820f14ac57284bb09a6135414185a50b4e11ac083458b8da616fc26987ef09a90df6381837c820f05bc08388a686fb162c49c855d146a0df449a4b179502255430c899a960b129449b4b038aba134c49c4aff8c36233a0b3c16715b636c251ac58b0b1a163c51a8d6c95f3250c585893e8c67022c04786331a5100860108c6c95c325f446288ff12320c4c2ef4adf9b7e2be44554add88a2112c2d24adb935e16d44d04ad18dee2b163818946956f07c45ed478792e61e1c4c74aab891e2aaa549c9410c2624d2541c04d0231079e0f385e295031834309895294ff03841754a7b934223fc64988e294db36d44934a6583422b7a246c48d127d296e4d6899f0cb626ca522c6190c36234251bc2131a411ad635a8cd493d310544f4426b8dfa09aa51ac01d002a105435e8b52835f024c0d74a1d87422eca14cca6b00290a5614c82950c0506564bf890112360654463426b8e1e09aa501c2490ce6194a4f9caad13e509ae125862704d6280c5358a1d011a1c441d54a1d8496189c501801d04d60e0c31983990956105431386010d1a1bb44a4473180ce1cc2502c245069127be25884b3008118ce4f4887313de180a135c4ab0e0a12cc1258627140a023c3548c950c02103c0448b1d0422071c59f834b026e1c441a6862704d62bc45238632940b092c3138a03003a29ac00a813d0696071c20a8606940712cc12586270962010602080430c0d27ce5f6895693db345441c49e98c0e2a0430049d7890a120430042758b76191a125c70f049509ae15d826b04ea0d0a4dfc01d1759253606482de874b0e944b348a19016215c44c89ce912b200c4278891139d21d61828ab6833f067c1a44011857a004241ac937103f14ac49a89dd127d1b0632d88fa8c67251c316c6e10dbe07ac32d8d48849712ac12543fb83da178a125c711126e092c38283fb128e24f449f8a651a351236532894687f71b5424686c10c5a09443198d350d46005409e834907f63162316c4b30daa18b424646338d4a093c69a462d896220d4043808510f5092e37e824a888707a40cb424b8daa1234360881f0c5a21f4319801d03d227e40338d9306d604dc5a4834504960eac04684431ac918ce43e863310e921f603281f113f121d662c806b026e37ea319c6810c66178240fc6d5091a1b04316885d0cda32a42f181e90c662fec2588d428c670fac6c546318c6218ca402cc59199a0b940f880dd00d51b0649c8941103e1b54246887510fa1b0437e89988d831a3434789930cda1b0465486510ca604ec259880490fb207c3828937128e171c57f87fc90eb24f4551866a90db0af448d485d8c5a171242ac1990b4d207e38288eb128e24e437e8949126e24fc36a848d065e207c49e4835887a1a8c25889f50111207e4a0852b103e3044520481f981220dc43c8a4115460a4c6628a58901f1bbc37583830d1a2c72402c43f04a202123f7c0f51b89123624687ef136a24bc6a78dac8fdf1c0c3f747fd8a56296c3f847ef891a25123f2cd3f0db91f260098017002a1f223ecc66d1ad11f5615c804b04711f1606584ba8f731a5c59042f58c260bd20a2c01902891ece30f8b428f4b0dd462747878c1e29123b8cb9118591da65c88cd28eaf333c58b414599c60512187c6e7061d026604c8a028e930814630473d8c1a1d0215bc069056d1cae00e8d248de716ec69646cd857e36ca364c4cf013910ee16789b884f7023c21d402184f60082349c6750bc5082634982091ac11b063368d888ab702a414542ad8cea17842ad85e2846b376c489421d8c9a07bc11c8235055a0872335c6fd1291193e49b8947127a14ac6a0464d83d232ea31acbbf115118ce0f783231975176e2f085e3079207b40f18bf08b0707a44fb455b87920a7e14f88830ca91236387848c8a0f0c14458448d8dfa1232072c0b502b60392246c711127a) (ReplayFast.packedGroup 6 0xff43e4410d882e2afc00f849708d63324668830b002e0054009878f0f0600cc3698d9b071e0434099413b94961a6423b85f88267128c5b4410d8e1a1414604873e8093081418586150bea1b4417d82f702f616f42fc81ff05ea03c40798a3f0e320124219401f90f6005c00a80130e2a04ec3818cc9003e159c2b1809196d200f625587aa803f005c00a8013021a007c3d78ae70f7a0d84048871502761c0c664870b150a334418d86ef082a0e0c5b981ad144d007e20b871502761c0c6648013002e00540868cd1063600f443589cb07121a3451187ab10ee007c50c40918e2a04ec20b8abf0e0633240098017002a04343858a8519a20c6c01e87c9045e1ebc4e5838903ba1a340488a2306e60b343d58877026610e410e422f821a1f240098017002a1c2c542871502762b9c642866b0f7907764e5868d0d1e046643b887e821b105c55f8017002a004c5d58c97175604340ee80170026005438a813b0e0633243ca87ab0dd6159c08c41dd8e06332400a80170026010c435868d03ba0dcc3478b3b10fd077638a813b082e1c0c6648cd1057a2d7400b8013002a1e543d5881100861e3c01e8783006621ac0ee86e905721b5c385887f003e2a1434c82330be2072c16c835918861f220eec9df023312ac5b4410d9756334415e8013002a005c01e8a8b10d6331c0868327069a0b6416d81cb017a08bc1da8118821b005400b80130a9a1c5409d870319922eac00a801700261e3c019810d07061bb452086ef14661a342b68cd110ee0af417b875110fe17b43f0410d8e06332438a813b1756005c00a80130f1e00cc66882bd0e1a0acc3d7810d0fee272c1c48a6905b602a40ee42b3998e0c9c00b8015002600f443583430f860954159826d045d1fde00b801500261ebc0868b148f87005400b801319a22eac3ca87ab0e06332438a8be1088a10dc09d8017002a004c25282bd0e1a2d8c3c78783006620846cf8d1b0dc219641ac86510f221a3468147958e2a04ec3818cc9002e005400980330ac6288c375829319a20af438687950a9a158c28d8b630f7f2fbc45385a68f2b0af43868a230ac61bac149868d002a005c009878f0f0600cc42a887710fe1f246328bb10be229dc3858a850ed3146c3fb46d78c52283a313c0df0352046a048c619002a005c009866b0c4e1b5c3c7878300662d6c048852f0a62271403e871f0f7e199c36f826513f62ab434e46278e7a189a36bc6990c4f189c43f409196b6005400b80130cd61e0c01986dd0dc209a4313887f0e7a1da42b180908cd7167c0098015002e20846cf89dc8c4f128c0098017002a010c4358b6915461a3430286290f92125c40a8aa314820a4c2b386d90026005400b878f0f0600cc5648b5b0f5e21ec26f8c770cce07545d586df0dba3214131889b0f85137e5d78ae518861e4461e85f0882b167c0098015002e1e3c3c180331042367c3778b5b071e2b9468d86e117de34ea191c32309bd03f64b7852b136d00fe07f80fd053200fa1f3c61b15590f4e44481671149016e3d486dd097209a40a9845314ee1c9402d874d0f2a1edc1e983e7019a0b4c20a8b2b0da50f9e00380ab07cd0f4e25c845307c20f4c3348415019a02ac05486d30c7e26f220ac4b908a62fcc59087188697159c2af891b02ce2432192c3250e2219aa192c6270e2201fc36b84a50e1e12a41928a6b003a1b9c2518a1109120d2c046841515190d2e0e383ab167e0d2c1b58142864b189c388870f09be0c8c373807f064a12946488d1d17191b5e03f84a50e221c3c49e8a950ac624ea26fc07f0e221c3c36b86fd09d2137c2528b8d92722ddc4588aaf12092e264b9897d0a3625c2020c4b1096601041088488970f369c48c47c3918a146c45c84b109661f0a5b7c01d091120d64a3851b127501fe3878711127a01fc3828711106a251a5a9c939127a2904541cdf3123921965b789188c6321944db40bb81761bc222ec9831316196c4c341b1908a25c20d7c95b07c2268205dc571127101fe387807f03d22f5c340862713f2007438886fd13ee038c60a8d9514222a5203fc07f01760f1c31385e10cb21c140d7871108ba06c44a3445d8e1e1d4a0d8cd1b126d02ee3138ba1170e02ea0d7c4a700fd02e64a38521126d01fe5c486270c6221f405c8a4700d6178422e8b530d521aac20a807e8173189c31880b90177323c5d040b98e1e1c143138041095212cc2aa8b890dfa2ddc05d80b9016e18c43888b8d035e06c40b5836b1b5d06be19281af15052e365c4808d08292e2631384af00812e1e35f8c7c96a7180c3678295042d2d26487856312192d0e48d89ab040a0182597c1c30911271e1fe8401138d215628e885495132a244c589970a2e25b2595cc8d0b8219a2590cc75058219a42cec5c30da5165e2cb81670b3906360c683ac96370c4c16180bf05b908ee55685b504762a5a13cc2e5199a038c13c806a9393240c65888e68fdb07ec30247cd8ad225fa0b8c17102de0be2224c96f0892268a14bc29712d51a0e0f885e2879b189463e437d8cc2198c3994373802e004c00a87cc82cf1c0437e8166867f0f3420a41838d061b3a0b3c4ab0306059c1be870306e61fb20c1c70313921bdc1be8183094a0cfc590893693930df40c187030fdf25043f2c905127e28d448e418382ce060c25887e5082a2ba23f2c6b10c52)) (q (ReplayFast.packedGroup 6 0x137e03880750ad6280437584df0d2a199c4ce4b8d95661c543b045878cca19844ce45858b0a161c0094b8380862cea5b9c7111b092da611988730c09127e32d866510ae2264405849f12592d4638a8a3d0a36158c57280430b4e1fa459d4b3f9336196c4d2459d858e16724e0c9c1095900fe2088413007d2c8638186308ec32a3451e8ae5175e1d845f78b3e947b2c844c74761951a11546e786eb0a622cfc34a8a3d07fe202c4ce84d90cce18643928c350ec2042c4104b3f80861bbc36c8b3b0722219259dcb2b133a199c4504b2b8cc6196c44a4a8d899e159c595448d951a123436b4b2b9a962c8632d8992963f196c33388991072269256ec57b1a152b4e4bc865b12e92afe4b4865b12c92ace4ab865b12a52a36471848d891a21941858a8b8e22296a360c6c111ed2a16460865b117929ae1628b0a889b2e741c4882e84df158c564403194961a64018405980b2115422681d117a609ba50fc359163e1b7a0cec7e9033928663128094941f23a443b892f12062a3c6dd49ef860e0af438649ed8d32285a4e7c2bd060e26fe1ad8b510dc126f631482b90d9e1c5456548a589ce13322e6c5cd193921fe25d84b917e62b4a43dc1c303e521de388891c8bdf1b442f782fa8303060443ac1e9010d215629a80c70975211629984b908a61b7241cc3c30e7a273a410c7e903350f662b687e90b4d016e02d822283a32ff42e985d103a20f620a1c01d1a450106255804081b71ac4328408581b6021209ac135010904e609c808481af035c04240d581aa021209fc13f010902de05b8084816b02d404240a5814a021200dc01b0285006600c8142902b238c3d9895a8fef23144718b5712b51fb633b84ae8f7b0c6c3de4163817a12f20acc16302b21322254c0bd044507260f481c8810f12a404347c981fa26623a4cd0f1a4d041e02181068a0b0c2c0248749177e03d4368850518162d7439f47c382a2055c2d3469d8a5e1b7203cc07700f21a723dec37507711ebe4c88bf513311eb611986048bbf22c42ef89388a0f141c48247ab921e0d2e1a5890a8d73104430042a18542086a35bc6b70d72004a283c50711d51e562b18b34830b0ea40c24405880a25ba3c7c8df11a2356c46a4783980623da3bdc3f90fd91b5e46f865b11b51a2e1f685e68bbb0c842ee4683824e0cda2c1c8f11706159c0b3890089d300742c142bb85761b3a06cc0d901090ca6345868281a30ca427440a78226045405380d08d4b325430384891af626fa335c6a30d4a004a1ecc71d07b21c7a257c653090a19521dbc6b3076d116e329865708b61102256c4af095a021231fc4d309ae157c42243ab86920d0c0c483aa8b27164c00945ed8ac624f22bec4f50689153615e8874899309441a4438b8d360e2c37644b38b7a1b4a24bc5e30bc207c41f7806a88ef1894231446b9a3a104c0098361073204e41a244579346263c2b189828873333c401443387320d0a20bc3990025105625984b101090f3e254831b010e0eee10883b583c20dce3148a1e81130b9417180db03c2021e2538085810a0224043801285eb1b744db42cd8ef626dc1418717059a1964314899918c6084459e89ef13190b3614182b90d3e18a4159c6cf15961942144c69f0ce21b3c22b865085071c544a442338d561aa4009422f8dd626d210ec2c705921c842138b8083ff070c10b41e5817a088c49b41dd83a2001464482d902a62e62095c94902ce24ea08cc63f09f1043601b803900c220ba021c6eb05261bba019c12b0515007e48d8cbd1215005e58384c903c9005624483cf0c0d004e009846b1991004e20b8abf05062a1400f8497021a04641b98d4d059a00cc43f8015002e004c021862113d906b629981338cc21b7208cc03310fe1a7c43b410d85062a1408c810d006621fc34f8013002a005c197803310fe007c24b80430f1e1e0c1b98c910c1618843de87c9152e2bb455685b51536055c0ea8cc0823300cc08c410d802e005400987af021a0e2440a410d802e004c00a803310fe010c376868d107103b616e82d902a609a4144409195ba12e201ec04504ed00ce43d8013002e00542a68091002a005c00980ed1042105c55f801f092e18542358cc90f1e1e0c019803d0dda1bbc519869b19a20c2c1028d9b05fa1b4416482c714f208b40be83bb147e1c9c25c87ad0a4206b201ec015002e004c40a846b19920434375869b002a005c009878f0f0600f426a82f10b1500f620b8abf003e125c00b801500260814185809101da2da401e8417157e007c24b8615002a005c00982050bee1e0c01986d3026629e201ec8210f0600cc36885bf0b7a0bec39080a7044600f2086c091002a005c00980ed1042105c55f801f092e18542358cc90f1e1e0c01986e902fe07fc0868cd106160814559804902761b442de872705f61c843d680a7044612ec0d6c52b0af904362358cc9002a005c009838f10290246048846b1992007c24b8417157e185400b801500261e3c0198cd1040a0e3c1c8813b0e7d02462358cc9002e0054009878f00661bb43778a330d361cfc2bd8577012103b620b8abf003e125c30a846b1992005c00a80130f1e1e0c0198cd10616081409d810d0da20af416282c9058e2acc5d587af0d36321466381ad0e421cfc1c880ed05f906b6668810d082e2afc00f8497040a185436885f70267) (ReplayFast.packedGroup 6 0x1b40278353057e0c4418782db0a26293c061812f0da61d6c3bb81c089bf059c42344d18a4e1b82265c61f12b901ee1e8807a896335fc24d449f982a239418889b4893730544da449192360c2c47240958c420252246c2d30975121668084ac859716e416586d2822b05440a9811488af0074200417d8cc205f200cc189003110be043825113aa1322200c6530caa121422043fd811e022c2cb8a1c86cf12b4300860308260d9a1d6c6230bc10ea634f8652873f0d646178c788257157c2b3812a86ff033c002855a86f32c1c1bc8b0703e20ba458381f10aa628b426585e686fb158428c84910b490dc603486890e350cce2018a870c690bbe5ad87b885231c4448240ef8ae603bc26a42018a42016a0ccc5310dc1039e2fb82910be502ae6c286d915161c0c10080ab08f6066454280e70db21c5451e8ab30082161c31883a90e7a15b459d853116c6311c37086c11732054c6428beb157d02ae1008199150a010457980e715021b6438a8a3d15662a842c38a0b0bea17cc5698401015618c4177873d0ada1bb432d86671676127c44c8b63188e224c52c86c10e8614b46428aa9157d02ae0b380ab08ad080638180e715021b64559804115e618c44f680e715021b6438a8a3d15662b9431882ef00822bcc5508a6704022c7a0ccc0e715021b6438a8a3d15660ccc32d83710e0618c40cc8ae5073e21920ccc0e715021b6438a8a3d15660ccc38186310e7a196c1b8889900822bcc55086d514ce19642b1856d08ba2c7c04a85310332311c37085ad02a6123c1be868d0d9e0ae436b848d14c50df655085f30dda106451c8a5886e328f4073804115e61b644f68401092618c42f9816708f62c942d243338db21c5451e8ab301ce2a0459082ef933a198c44880e700822bcc533858713da354c54f8897166a20f4599828f07fa31cc4498c4706e1061e17786d2815f157c28d86e104d202ba0b7c5910b2502be26a87c30b4e2dfc36984fb02de02bc53b83331a3d05f63318b35107a31cc44b41638a4e2d82073c041167d02ae55986d900822bcc533845d0f52148411186d30972054c05582d307c203344ce88910e960df2020c6d900822dcc52d40418082361203ac6a713c101065c686d916421b640be845d008214ac2528abe80831b640be845d0b3e039c02086e102c60d341cc8b10808301d436c8041091905f636c88650ac6146c5728bef073d039e0be801308d21b64381863101ce11742c38b5082fb08cc32c80750e2a28f436c87030c62039c22e82b10d9e123c43741638db221945cc82c5071228f42f58cab1729039e0b3871509562b4c55986d90ec218c203ac6d910ca17ac2c3860b0c521b5c24684df02fa01d40b3863102c6039c1d68899133a0dfc00984b108d2080438a8b3b140228f454689cf093e2b4c3608413030d0dfe1d6899d0cce202c44c80e70db2219430586290dae1234559807502ce18c40b1817d0daa17ac2c3816d14020e245cc842f0d820dfc1ad8b3b18e615e451d8b6b15a6115e2518abe875b039c36c88650c1618a436b848d00ea059c318816302fa161c32d83ad02da115c59d856b1719115e36c81670c62273c360842f17320e24162835718a510be09e89cc875b039c36c88650c1618a436b848d09be01d40b3863102c605f42c38013096211a41008715167628f46a589cf188e104c3608b99030f0d841a284d119ce04fa073c6d910ca182c31486d7091a137c03a81670c62058c32c80e702fa161c37586ef15920e445cc83ad0cc6196c34a8895028e273c3608361139a0d0c09e8841002612c409f818700d6126c217853b15ca28f21d6c6d910ca01d40b386310c1618a436b848d09be1bbc1c886eb02c617ac42b8899075a004c234879c875b01d436c81670c6221943148ac9173205f436a813d139a0dfc1a6834480eb1b64590845709be0eb4009816d0db2117431486d715661b5443285eb0b0e010c3758ac91732173c59d807100ea28ec23c8c3d0d2a2a144ce8b6b157e32141bf86db1549173e29386e1029613ea22bc6d908ba1c0c31885631719058e655838f058a1bb45cc869702c50eb636c845d0e2a28f41d6856316410eb638a8a3d0db211a44328ae516420e7e2c38b5b17050bae1f08bdc82fb1b641c187030c621bbc0be865b05d61c5422b42eb8db21c0c318817d07061bbc32d871519f505f630586290dae1b64246817d0e0618c41c182010dda21942f5889902c62802100c6d9173a21920b1c99d156632ac1008285050e0af411481cb0b9e1b040228361150a0c7464282eb02c62afa0bec3830c521b5c36c848d09be21942f58b99058a190c42b889902fa2dd4100839f19ca18c21cfc99d0cce0e0c2c386d902ce0e7c22e801308d222841ab868282fb2e641c186d910ca05b41d6816708ba04a4162833705f21b6c0be84fa8c871b644328b99058a0e0c2c38ba90c62059c1cf845d002611a4595812905f20cdc19d817d0db6190c27e4b2b8cb62244401884f0cc60b145da8b75040207f45958b9b06ae0cda5d4c2c507061b9c1d6816d18a628cc655835716552e5651986ef0b0e15b459d804f188e2e5450044df8db21c0c31886d910ca137c5cecb5b171b1c5451e44df971a2b4c36c86290c1609fc55986d70b0e1c5451e84df16762b942b184ab08b92e664968b958cb624a2500c85719c9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c3934513806a025c39a407d806a025c03e4505812e1c9226fc0970e6d127e04b87328907025c38f446d812e29da22cc097006a1ee21e9c09713cd0ea6414812b927a04ac49c437f86c210ca1baca45176e236a020c0410db90d4e04b80350806141219cc571155d0ca66e3892e86332e9c4d542ff8cae120c22d42df8dd60b7c5a489cb124d0b7e3758b331692272c492429f834203fc08e4239872e0d1a056c097006a0b144e58ac907122e8c655870d08f61d4403e80ad0ef21b4c58a833b04ba30320bac0d505c904362b38a4105e2135204ac03500862b943df403b803a2fc201cc3350676052c0ba4037834e0ee201ac837006a1c54425403585be216c01a8239013900d641b883f107600d401b884e806b0b7c42d803500760c6201bc037012a218c01c882f05fe20cc0868827053e2b9c194429f821a209c04a886305be216c01c803705fe0c1c4198ae71055043608682df10b6187c41d410d85be216c14f882f006a00e4113809510c600dc17f80611056072c419883706c200d401b82e918de0ce204ac83f05be216c01c8035006e0254413810d10560d4c417830b1076187c11381cb097212ec17d83d107c202f4162884f1066179c3e582e90cb22bac42f410d812a209c16f885b0622043204ac2df10b60254415882f060e043204ac83f06a620ec04a84b886a7059c42385170a42212c37c885e812b025442983d107c22b5c42743198c32300211cc037007613643fa856709be218a04ac319007200ec04a8a43109d025604a82391075025604b85c705be20dc385885f0e06218c38a884b063200e43e380951076211c2b1851b153e2b9436e86e117622e3a11cc8370e06218c18c8039006a00ec20e85fb07a2171442b411783de0c6c15c862f0c9a08e411883511a6211b40258117144d0d4631781ef06ea27e218cc2df06310ce605e811110450ca6086882a8633216c309883a85bf1c4441b429f861620ba145c09709aa03cc51786ef00860bc462842678b0623d212fc251049204e4098843500d5073604583aa8383272c3d586ea82ab13e42118b3d0cb2036a097c5331709026e07882fd02fe2aba04bc097025e223204bc1550136025c2d68885184a220428b84ab111105560aa8b9082cb04d403541558abe159c1e9412f8e2a21e205fc79f03c2021a03bc0ab0db901b633683a880a31a4c19486750bc20a7c22c83c9160e33ba027c7d30b4d00ce1a982bf059e013c29d8051039601b44da812f11ca127c5c5816505b6268c05e81550066051c53e8be7148e231c4b781ab09ce01345eb811b01d22d0a019c04f059e14ec03689b5025e2e2c2cf8353057e127c16d805111ca07345e3816510c6009c0198cb10dc211543928ccb0f4e01dc29b80c3017d055629d806d129104be097821f02a904be29d806d009e26d41a982cf0dc235fc1a8406d84ce097c1a9806d0dc20b3c5be812f0381099e1a9804f00da1b8410f815508760d4212fc04f128a01b6027825f06a61b840368531019e0d42036ccb106a61b8422a8051004e00cc15f87150006087c036425f8e2a32c41a986e108aa0144013853b00660afc4ca8b6300da0b3c10f8b8a83830d440aac2bf0066014401383530dc232c422a806d80da1b4a097c0511962099c1a986e108aa009c019816506220d441458cca817f0094299855b0e65014615f835305be0094577803319621b8422a815500a2171c05f872519961d6c3a6825f06261b4c3208335067205dc05481c1025d097e01983530dc232c422a82bf05be009402885c702aa02fc665853b009e26d448b86d30712097a145ccb1057e1b4c187825f8c82144a05fc2bf06a60b7c370815519622bbc29d804f04be30e419c8177015202fc290894d025e1d643b98319136a0e24145431986a61b8405f852b15de033e1838318817f0afc1a982df1962097c19c80a9187205dc370815515de02fc1838313019e1d1c3aa812f14360c66487871512090a2e1878318817f013c15f8c390a76304c4da4051857e0d4c16f86e102aa32c422a802515de013c01986d300a20c4c05f885b133e32343e04051857e32c4055863706a60b7c577804f059e01446d0899e83831ea4067405186a61b840aa8cb108aa009401982bf18ee31d439287370eb61d343bc837f051614844f18cb1057e030c369812f02ee144c5278051038101de1a98cb100ee1b822adcc0f0da501de22a803306a60afc36985c30cc601da29dc70100e114b618389148a330c1c4864077976a190403b407182ce0d4c36c807113021b84381883480ef2e6c19c407186a6286c037c703127901b61338cb70a59013e387875306a6286c02780538e2224ea027c4a5009d014603b812e809f1c4436c82cf065e1c3c327403390f200cc388889c806714ec029804f00de01c4028806d0066225415f89ff0da6172c65840338a32220401984a5111100ce6588659057e1b4c2e3881b00e201bc03680530f9e013c02883530a7627fc0e581bd17ae228c2598a070cd21ec439c80330e311466561852b111a146444e871310f1146628c8869057e0d4c2908cb10cb21b5444486d30ab6030c16f81cb0b96224450c8bcb0bd1156e15f86d3196201bc036804f0ab61d643ba812f03821b322adc2bf0da601441a987670a5a2bbc29dc30710e114b62e58c548a3314841e98cb100de) (ReplayFast.packedGroup 6 0x1b7c4c1860d0daa09944fd427182de26140ae8383131a249413889830e5a014c4c4830913021fec377856d0ad6311c126415d82de2614184898100a626243fd815d130616844c58649131a212433b88f30d62249407c8b29188e1b52358c251197224ea33bc05313120c244c088490ff631dc0198b63124a1b542b6880e82bb0574324c7031275057600e8053131209c44928b311bae0d340ae8677088e01a43248b5f11e6072c652890c84e326343968053131205bc4c2803311e619b452b88d706f62432126c0f90da9071e37d893a82df00743dc86b104e234a417f81c7049a223c301816f0f7e2142138c3830f721ac425186c30f7e27d413888510c051efe00e8c4a8d871ee448680531312223c0fd821111ae0c2c5ba86c312491ee63dc838300a626241848981131a290404e47b9931a24343dc892500a62624184898114d202723dcc69f16391e46162838900f60c244c08ac90ada1bce65586748d871ac458e89f504a2358c32986c313ad192662c83ef0e4909de201855b100209da239cd01010d111e58c840087a72e8c40880eb07a510c615e8caa84f7185437985bb00622b8c41e8b3502fe1b5a12fc0530f2226220b2c24f0492097c009843104f60592214c053131227bc48642bb8c8e19242e0844708e60aec2144417872e105a3d3c971121a2abc45c423f80a608fc4c4479d826a0d123ccc26504c6226a3c3c0bd16ad1dde08b88d683331b643fd89811512113a08ac115033101ee03d83098e2a24ea03dc053131201ec46b830b121901ee18486d90eee25845448787130607bc49d86e10dba0d3432c8d3100f6179a3c8c619129d1e1e3bb89610db22a2458084b88eef014c1848989121a0c3449d88b9190a2494029898113121b244b88a690beb1c0c4c6451981c21b7c1a68d7687af16cc01886d4861323cc0298519131108fe30f894e80bf017c16382f6837306e411f420782a61a220dec985057a287c0298989131a0af465589ef13c612d43fd8309040e17d42b981bd17e60f5a2fac93b131a212438a898086131fec0298989131a0af465589ef13c6044409d8613129d03d607a82f902fe1352066c4bd1b920332110ca2f022321141844063857a32ac369839f13c60bec17c8063116e211426b85f509a9018e15e80c90a9a12ec088822100c50e561ca85130f151dd637781948edb0c6c3b647738d3e1b3a3b1c3d917de1b5a2e5c3930dae1e3450487631041082e1ec80948233196452386dd167a272406f81a70a2a336c48640af8a362cf408c80ae81cf16cc52180e70415113e57285a50dba1b842e5844f0c6906f60de85250a421fcc24141bd8ff62584299848280c714d429984bd05ba0b6c2e681bd06b2018c24f4771862a2f8a3b6c1ef0fa9147e06e89f8884b109428f84f88d8f020c0fe80ac897f1b1c1dc424b8dae074c102824a826714bc09942a3926a2504387893d0546014c25f8c67127112fe03f833f894624da151c07f16090a8647d80c91181086e4eb833e80ff1c3c03f42198432086c15082a3163909ae0148025097d01fe37e807e84970264114407f896a1d4c3b6805304d6092c295807f0e2235023b6c753182a158c3b6852b0ee212e41e8885d1ba51dc63a9876d0a562cf432c8ad507590526054814902591db6388881f0ea506ce1ab844c82c305840d94767857a24623b2c13906891d864b68a8913b91cde058846c87eb28ec39b429b85360fd23acc71102551d5606180cb0e251d462ad87208e9b08242fb4747863a29fa3a2c9510f0e26422a8c9b512ba26ac46388e5123608143d941458aa22c1c2a1836f028a28123a1c31119151cfe29883088e7320b45534733873624ea105c5610eda082a356cb2f0bc510ae3cc856087ef1ccc21542bb87ee11b200bc017010d023e04786ad05751cde2ad8bce8b5f03842d780868e6b023c04589e88e671d942b942e781c20c840f782e68e4f060c043472387de1c8a0c1c21116dd0196032818304e627e2392c4c3010d0dc631783708e471a042f441d383a60d646524185830a266a296c9ad0a5a23ea390c6630cc211b238fc99512f6353c2af816713110c0e5bd88e10606245a38ec1e918dd08b611684d68e37161c2b045938b261d6a38ccb4712cd089e113822904c20262389c58308d90c262ad846c85fb03c418482fc806b00d453c428b806a0a2a04bc097199511c604b847080b300d404b8058840300d404b820082fb025c0be46f9812e00d443f42ef806a025c17741d1812e00d40e846d7806a025c52c46d5812e00d441c405b806a025c02d421d812e00d410e41dd812e0772366c035012e271a024c035012e0122343c035012e1a1a076c09701d900f601a80970079162e04b858a8d83025c6e5433d806a025c19e40f7812e03da349c09717791a2604b8cc0813300d404c4683812e00d43a24277812e00d413b4675812e00d46724657812e00d4699464f806a025c5cd4643806a3232058c035012e02c2320c035012e2f3231ac097195d18c601a8097154917ee01a8097170117de04b8a3e8beb025c639444d812e11322f9c097185517c601a80970f21173e01a88a687af00d404b83d68b9700d43b84597806a025c3a84593806a1c8a2c8c0350e39161e01a87208b0700d438c4573806a025c4e24561806a025c39f455b812e00d42f84537806a)) (q (ReplayFast.packedGroup 6 0x111429781bf0dba260c32c86210ca22eec300415d873634a2029c5f50e16262c08688f3038e0c24385827d02da15744c5810d11e626043fd8053130e023622c86ea80a7014c08a89850c4209f40c8818b021a19b46eb815d0d3e19441e489bd184e17a2029c27d032205b4046855d00a60c24385898b00f604544c2810d11e626044c487fb130606d40198925038616040eb89870e0626342ca81bf0dde0a1463b8b630dd6137c346877f0f1a0aac1c98225194a07ec1a68cd704bd070e46b85f5021a23cc385898b061200cc492898304fa06440b6808d0aba04544c289810ff61b9c0df859518ee2d8c375846d0d1a070c15c862905121ae427a825e84fb15741848703131a166c234827d13060c24385898b021a23cc4c087fb0dde1bac1498c77037e2d8c24181bd0ae509f618487030b36122c13e8115130a104c5d0427d86121c0c2ca42718706290212fcb31068a0d0c09c824f1115092e1c18417047f0edc0fd82f6839f18bc15641158a7604344798115038f00cc492411580a60c244c4810d11e626043fd8703131a2d8c4248115130631dc36a81bd96b6243208ac1151219066614786d6822b0c244c08703131a06642b68053022a25844a78849021a23cc5b1832f00f626243fd80570ae606f43768383038e235c317815d130e04cc610848282bb057433685c507da0fbc22381350af9071e2b98613040a074c12585f909061064022852f0b9e16b20dec10d11e60af4029898906121a34374868f1b36261c46b866d057218bc159419986121c0c4a7898d1302212408688f316c601ec3fd8043175e243421482bd0ae6287c24141158e0601ec2f5810d11e606f44864057871e33fa027c2690f0a1e843d8835d00ae054c0a8804f0cd1043608a8985121a04344c3830913021c0c4c68b5b109206640e3892506c2073c3518417166212b20e7c703131a1c2c4c5890d061226045ad8115130a21240e38925033204344c381cf094608fc4b086591a35095e1b082e905ca0c6c0fa41cf86c204344c38417166232e44e6824f02ca222c0988b2c838f04544c2870b1316014c4c4890d061226043fd8c4706f60934138404f89820f840274199931a1c2c4c5890d059e0c244c0897116ee29a40cc8925190a1e9a08ac703021a261c2f5870b131624341678309131a1e44492811516ee06640dbc80f010d04560868987121a1c2c4c5898d0bd61e444928309022a196436e81b19512057404341158d3e2f64329865104a226f410b846b0c1104360e38309022a25c431b82cf13021fec08689830e16262c03d8077152e2ab412b8133151214c41a681cb0e8e1a240d8890d058a2ed417d81b7039d0436486853b061204544b889810ff601ec099810d15ce24941628bb50b3a073e162825e821b253c46b83090c6e04544b889810b3a0a04368810d058a073c4c6892503d207c41cd8cb904fa095419983fd13090a061848115130225c42b4807b02661fec5da825f124a09f445c863f03622abc4ef83ff18d62de41ca427d86c21b64184831d190a0b944b08a8913c9097e2b48c4703920cf212bc66304f9073e0298989058a24941b08c6f05d222e40d887868393198c61141158e16262c0e38115121a0b3c381898d0392073c310830917421a3435486ab0c0e0b7c1b0841719e9073e167890d038e1c2c4c581c9130a045c57188d683930c244c08b5b026618dc3fd898300ee2a5c556853104ca11b434480b11395071e0e3860b00a626244a7804b0c3e186446b898306360ae455c41c78c16014c4c4894f0c3e186446b898306a234c40f7851e822b1c2c4c58703131a0c244c08115026618dc14083f9121a1fec0e48897130a1aac308894f1306117403b8287152e2ab4298831b04ca235c23681cf038d072617c86ab0c2206d612f8982822b04544c282f907f2225c2fa4115929e0a04256811511ae0c6c1da4115836a0c244c0805313120a041fc890d0c6e1fec185861f03920c7445c8045187e107c1e8844b0e16262c08a8257130611741f381d5038e11b212bc1e90b31072631b81c90e160a1a0e4c1e903920b8c5288256850f014c4c4898b13061864689428187f2014c4c483d5082610442ff85fd129e1354435828111ae0c6c1088463130618642da82871a26262a143c05313120ddc51082e3010a072c55489608503253c0fd821f042e013402989890c3e2434185816d061226042a988b90ee2011424982a9083e0a1c5a28281091e1b4467c86468aa70c244c0831d034203fc3268121130613844b08c290a771c2c4c544d581160d9a249c61f0f661dc40228261083e124c04c43d585f226140fd83f91bc90be60298989130a183430a82718eee260a11fc4ad04a212ba0e3c23f0ff616d442c83d50fc2160a0e1c98701621baa0b7c93b0e06014c4c48309094616844c5815d013a261c4c087fb131a28445518dd915ba24ec57284d509a61a3422c898501620fe447987210c121b7c0d881c3069a1d1a0a2c5530289057613881c7131609c40ae8649130605bc399892482df243403d8053131209c40ae838302de261429d82c511e6366c17c81e911ae128c3cf81b08c9305bc4c285b30c922494548890c8c9309c4399815c84e305741c1816f130a0c244c0805313121fec4c6827104a216844c586ed101e28cc346856d1672194c0a386590cda) (ReplayFast.packedGroup 6 0xb7c15e823f088221d432c832502960ca416f82bd047e11042788379048a364c2578659064a052c16f82bd047e110427884610e490916252849500d607c415b82451b2a13ce345808489e311040b6870305be0ca415e823f0cb208dc15482f90a362834281849a890b182c31084f088830b7c15e823f065219642208237064a052c15e823f06c2059c283848509e5141e13e82f9055214ac4f245038ac6113a220c16705be1c2c220827909e513fe38582a889e70a441a08aae833f0d240cf807289e32b8c0aa43258b8e0c94277c70b02c9023e35d8ba108fe1c0c1e6862110fa023a22ec45d118913b638188ea89cb16ec3488a16815f03cc2c84059815e198459e405580aa016210ec2c5043900061608000845b1b4411641078ace041a26ac6d10b9903ee05080fa89a728dc3a444af89e6156200dc4f3003511062798554827f13cc2204053827e014a255c50300a512962a08052892b151402944938a92014a245c50b00a504de09b8052827b04f402944898a22014a23ec54300a511ae2a3805288a314fc029443d887a014a21fc43f00a510de21b8052882b105402942798956014a0eec6d104f101662288058800300040ee4431860e10c20e8cccf03a1119636c862c88c713cc3b041b386aa06ca22ec8150551116e3fb82a888af2b84154444b94f60aa20f6c62f03d9111e30f8770888b00943aa44338866073221dc0290d0d10be01386c08853128c393441989ce189a206c6a70c21100652a8a0c859b01bc16643d58d7a0a421e3c40d05450ed66d0814a854f0a9c13e439d873a06d21d6c46505510eae5b2849a87432094506439b878e31c21cacb7b05f50ac636782b10559040e48c8da70db9036603580d9101a040c0fa437795920b7a00cc01918350dc600c852c86bb00644dc430380320c0a1a0c0190e3d0cce00c8dc2865b00642a8432980320ca2195c01916990b3600c82cc845f0064117429780320a5a192c01914b50c8e00c8d9c863f006455e4309803213b217fc01906590bee00c88e085f300644ca42ef803226b2171c01906550b7e00c8916855b006438b42a9803226ca151c01912b10a4600c897a850f0064277427d803225aa11fc01911f9059e00c88c282ab00644d3414b8032267a06dc8ff0a3623d2038c16700a627ac50d892700e223d2037c6f702961c0c49f827d00de25042d986cb120901be00c827d0e021c0c06d806f0aba04ac694890508760e0c2bf82bd047d01be0b3806f0e0620d44a3815500a509f603787030e02052c49f80db0d4209f2140c42309f109f60b38947106a1b740b38053065e251c41a827d0cb206f213ec7eb02561b8459e8ae504f901be380806e81b71c0c06d427d8cca18d206dc14b0e021f944a08167127a24744a380531436251c1aa81670e0224f441a814b127e1fac0298b3d0cb2199406d8423120a0b1416584ff0da616dc32742798b6e16e419e421b803216244a2414b8e02052a02dca2500b5052e38186a10cda19440a5821b08461bdc095816700a613e40b3805317122bdc28d899114de25420a5c66d0d42052c0dec0a10959052e350814b0dea1f643368651037a220c2f384a30791052e33686a10dee1c0c328816700a618dc2ae8423128e171c13c86e10dba13f449e8269029616943f58935092a025a13cc51b1279086e5d08621043506f633689d08313006469e41658032251207dc65302ca1942063c97d1aae134a03fc4b90976031c34340198e221bf438280fb00fe24dc60a84a30031057e0b3805280331c3c3ac8019152902ee2b18a94816f0bbc5514073838a0e8201ac035093d006638280fb00321c44151401981760c940af8659003202dc31183ad07da128c35686a50e6a085a00cc15f003202ac039415f816e057c0b6c4a500a5057e38280fb0dba1c3c38280fb0a361d4a0accaaf12e502ee19187110176128c05b40d18156071a05dc0b701a20a4431580bb03f6141c2ef88ea8177129c24440b7837a13c200cc7110031019e32c86dc80331c1407d807f003224da017c9370a2e24f200ec29b15f60d1a00cc01909461c3c3ac86a10d1a1bac60a401980322c740434019810e00742538341094a006403384010d7e128c017839b094a007400c841702be05640b684a7068204944fa82ff084611f413c8b770a0100be00e8341094a129c0c4802f08b61bf46af401d894a02dc04382510992007422b84af082e1c14398401d810e132400e83650e7500762518383003a1bf43ac86ef1829007604384a504a2007437f8d5f0d7e116a05bc4a701760d8418f84c9016d02ee25280530706021c25184c906d610bc346802f074602ec60a427989ca16c2017c6b7005d097e62c8278838f2cf449e41c38b4601aa0dec07f00e506d643b892e836333741d54191890614f20c5ccf7093d05be1b88ac0815b346434e400594660b1405680050b2d05b60b7808682bb1b941a18249160d04362f784d680f70b0c2c34053927617d4385898b021a23cc03d818b06122604385898b021a23cc0298b630ff6261c0998c21090606f4046856b0ae5014e184870b0362014a03cc56d00f21baa08ac1d70509014e0b68115130a014c08688f30e16262c184807b006624940ae898116c626343fd83d90dba1b845f78269090615cc0c5c431121905b608a89850e16262c184869f1302))) (q (q (ReplayFast.packedGroup 6 0x99c47a8231069a033c18086a90d9e123c1e38b2707710f1e051830707660d9c47888f509da09c4480436781460c1c15388e9008e0c0c1ae83670732105c2098629046618021d7c6b308550d9e181804704620d3411e835d075e2994119862906cd0ebe18182b906b909fe13f8650854f104415380a3060e0fac47f835d0e2a23d429583c7075e27741da43af808e0d740518307060613b448083eb11fe10441538231069a0c0415c8715019e18a447a852b075e117c367868d13950f5608388f0875f1c5447a832f0d52143436783b9091e2d62176c6290851011e051830711f2011c30983c6808f028c18384ed120223e40238371075e0bb46b040478606028c18384ed120208c411e835d0e2a23d4082821f0c6e11041da862f0e1623fc4248b5b00ae156c394804708c20a9c2e283c707a2107420184a307a9118629b87b70ab614ac68d8269009e19a462385cf1a31110631b80a3060e13b4480823106ba1c5447a87df08220a9c38588ff078614ac68d873d10922d6c333855b08da0d5c027441181460c1c2768901047a0d7438a88f5020a1c2c47f83fb02d90bb617686ec86271944501827f886e01aa118c0a3060e1f7c276890106ba0c4c11883b5076623d413f88f90d361a6438588ff07861b7c3708b5b0cce1cfa13fc231076a028c183830306ba033c189868d0e1626f447f8a9704fd0e3e36f86e116b6199c29886d484630c0c3178231019e0c0c195cafd010d0c4e1d980a3060e13b448088f504622a8c04e428f945e2c342b9423181460c1c11883eb11fd08c615380a3060e0ecc40e88f482331bac55585a4819f028c1ae80cf060e0a3c06780a3060e13b4480835d047a1c2c47f8659020a0fec68d816d054d040e2e885d90b72099421740cf86ba1c2c32c82a907660be423083b305f20d7438582a90cb2033c68d82a6819f0d74181823d076612c418082b90146033c338873b034e040c5b340cf86ba0c0c11e870b076612c4067831305520c0408c82b9054608fc1da865901460dc41958231016d0a7e1c783910be108c642c85d70c16183c0e5815504622704108821308222db406b829e816f0be450680b70521033e1d982f906ba0c0c11e870b05520ae4051823f141a196438184b11a3609f4270829108820c04338873b034e040c067431386ba1c541ae870b0552196417c831308c32cf40af431382320a5c251831287ff0ffc26c4313852212c41ae823d014608fc17c870b0552283418981a70e76110605b837086270d7418084b106820c4c69c84be86270d743858d0d055108f60518adf047a08fa182c4c90829046633683050606028c08c830709da240432c8b410cfe23fc20482a70c5e14e40a143058146046418383050232028c18384ed12020c041ae8adf07060e244748a47034e0d9425f430589da1bb448041198232028c181835d060208fc182867f148e0c4c15444098c5e10a2189c1670626105c01981b48627069c15c865916460ee20a1c1430829046632c835d0cfe291c340866d0e06046418983ed8e2a0be2189c35d01460c1c147c71511e904662588371028e0c0c317835d0572028c08c8adf060e0c3447f831314c20a3c1e3431386ba069c25880a3060223c45208a69070623a427a83b8851f1f7c47c8b410c2604cc36f827504122d6c12e85f082330c0411f830502ce069c08180cf14c220f40aa410387060e241dc84f50369033e2cf829881470d74204830307da18bc1ae82b9019e167c08180a30d1a1b3c14789130232117a147c0cf0b3e040c18183ed0c5e0d7415c80a30d1a1b3c565868f04ff19441b8411982060c0c1f6862f06ba0ae4051868d0d9e11fc26940a3819e28c4181835d060209fc051811884ff1bb416f8adf06ba06841e380cf146224644738313051e004c13f803316c6172c2b686ea8563004c317823302720ac444f84a0851f033c18183ed0c5e0a3c4898a6115460f52147c103078e0b7c0678a311232239c1898613166600cc5b186eb02fe172c1478a9f06e21a8c215c43d0ca1046615c83b90dd60d342cf89190f561b842518da68207033c16f8a3107da2b7c1ae86590b3e246408c8102819f0b7c06788e68307060c20a43ed86ba0fb4204c70312350fb61ae82df11ce0c4c38a890f0e1624641f683fb8ac6146c10543ed91ce0ed41ae870b0e2a246463b87e302da31d41538b870df10fae385835c87671c541ae439b997a010c56e8409181610aa1cac2cf06220e521cbc39b159d04a62e08128868f18843d64337871e156a157c71502c908f618281668253170c2224127866e0cd409481270c7a08f423686f10aea156a0bac1650e2a05d40c4849a838b0b9417481ef05fd023e1e6862117ae103435381e9042e023c14a81c482eb0bbc0ba834705f20abc1bcc56304f10d1e1a082ae865313bc15442af8da618e4375429986821bba0e2c45f0d9d04e631286ab04260abc30286cf07361782098cbd70c42079c0e2829900d604c41a3407399220ca4045813900e60d1a194c23305622db2192c62103da2bf43ce4135913e188415b84f517ae04d41cc839703fe1eb41d98af0826b18845eb8b4f056e1ce41a28135092d0ade1f685e0848b18941fd417582ca0ca416f82bd047e0c940a58245063a0d8457386590e3a05d440283eb0bc20bec1778703090a126a122c3250296) (ReplayFast.packedGroup 6 0x18e38a89368017000c26380470016200c4d080631345002e26385eb00160b7446382cd11ca004448d42dd898e011c16e83b313c631dc19a80c90e2a241415e8ca30a990cd645b88ad108a2c340ee86ca85bb000c0d78db88017000c00582dd12ca25a4152896d0cb6324c4698cb11242042413f42dd858e0b744d189b10b1a246a16ec0ab008e1b7c1d9835900ee0b74031c8bd12ea2444078806285bb09bc460858d115909be06484bd09aa09ba163c00312322b6c365400b800623fc3ef88f70f0623ec47788ab11e2239c05580f1108a215436f86d309ae0b1416482c70d1229c412e800b0c950a86001894684df1b4c42a82c1058610ea121cbf3087507f60fe89a2846f15ac34a86ea830b2bcc0c242138ac61bac34a80431446145c5d2876309f613e41ec859d0152109c38d417182e224420fec98f122209bc49440038e16000a0e7c1fd0e2505c66a58ac882c303bc36b4159921e056445d415d933a255c1508706829324a44908a71123d04e66ef8d8e82572b246c740d59156232460288ec816703cc40440518aca05c42d3402f888a328416e40278b760f02001c6f70005005e28b800d8ac60f643188027097213e40218c65077a0fda001c94900a2003400b86370e12000c3f58937127a00bc48288eb0ac62fcc15e8ac907b21b4c0a486310b7e16f42c9405192920034384800300a224f4017891d06da13da028c00d0e1237cc1b9400d8006005c00680b300a21c2448e81cf171502ee03681391105024634f861080a319bc0288851086e0f246778ab7012102ce00b866f0166005c337809506de0c12059c43704250246249806a801b2524048800d127e24144758cc51281024600680170c6e17ac0488a8304f202ea048c0170cde1a7c0508414801b005c00687ef0cde02541b682370692124c2358b18801b005c33787090d3e0ebc4ec822f0ca610dc0068cef092612ac245815d0626091c1368243074e0ba400980d5016605840c940278a52024200bc949002e1c240018937004e24f42b18828804f009c33f870900062b3c1e8802f0971005e4a18279129204ac2dd83a3004e19fc4a08acf07a2005c54186d10cfe1c2425c84db152a14543228ddf0dca0d3419a40178cfe005c1ae88eb0cfe2ac456781cb07a231e425c834d1531005e11b8515092611ac25d801700d504ae4a48709025609e41d4412b8746009c09583b9120904ae33f8acf07a209e4384812b152a33cc11b4027804e252216ac6790b6a31d436982c3087612f416a8d4687831b4c11687e10b3a1d321dac5b50cbe0ed20a4c4bb029213ea013c3c1004e1c240018043126e24f44a1893f005e10945e085a507b20fd21e0c93f004e2414384893d0fd62d6c145827912710ee636588ea876b07542e940278e1217b413c8709025500960148025004e33c43ef43b388021f7a1d1c003126d0b5e161843b05ae17521c9c5230f890afe24c840a81772a3c02384db146624e405d8904854b25a42da896484ff250c49f89050b1a23aa0ccc571159105fe0bf819882df1b4c16b89fc82bb19ec13f414584a21d9205dc0f516ba01f200bc1f10549000e37b87091292051449e80bb028a24743848949002e23ac1ae8003057e0e4c23e867f0c5e1b941a682d90396178a0a2c709072605144a0867f127a252400b816d1666288c3ca868d0706250c58e815d06de0fbc0b7407b858201ea122cd1112e505161c986210cfe0adc558889f002e0dbc3728b07028a0914139826d095a1ce42198af11abe2da209fc481027d0e4e37b8392800f001c1e085fa80fb01f45c943938e120e4c4a483a302d90e4e4a4816502da0cbc38484a31422021c00b809d145e0a7c407804315ba144c3c588eb07260af457c43a38bda2a5211ec98f0c32254204ac095027a19aa00bc6f7002e0594364836d12921c2411e4373944624f21b8ccbd0dd6158c4b943678746006a0c0c9b11346246c5358932802f005c0c043038abe158c4bf42a792362b344bf418193a6060214fca230ff225ca0c0c165030224fc49a89430dca16d430c86590ba6072c656867c847b1b9c5a941a18af20ffa07fc17f1a11033e5d28996816f10dc32a40a381f6273204ac137045e2ce40294047812a057c258804701461a3407f83b306821baa051c04701fe0ecc04a815f0962028c1ae80cf06e208fc38580b70551033e1d9809502be011c1ae870b055203fc1a082f909620a4411f8a0d019e08f408280a30606068431783b5037e2b9463b829f14810256023835d09fe011c1ae823d014603fc38184b1020a1c54148857105f2146c5ad809481ff0d74381835d0e2a011c1ae8303047a033c153830702aa1c2c15484b1047e283405182f901fe068431783b5109206fc5b1805716b615cc63b8482845f10fc32841a185720aca07fc70b05f20aa4346866b0d4600cc0d080ff036a105c1b38193027a158c11743678aba08ba183c2b90c521c54158cae905122e7c3b942a7808e0d7427f804706ba05d41f68b3d0dba14ac0b6827c84232cdc36685f883c7078c1088196846310f4109cceb082907de5ec80a10ca210f421f8437082e004c27a8764808f0ecc0518307054e23a41f5804704620d3418184ed019e08f41ae830105720d9c20b8a650466004c1588213196607dc1b943678606011c314835d0572028c18383b306ce)) (q (ReplayFast.packedGroup 6 0x137c23687790f12160c1af80a9061e0cec376828d0481002602a800b096a00240698aff0bd60094333866502c6127c3c984df0efe1dbc467800108620332069c003128e002632c80550bd6002c25a8375004a0024055865b0cce19940198163022a120c06688cb119a1a7c4f78bd9014203ec33a8573042e0e0c234801301a6236428d8bee81a717ac468802d11aa335c2c281a50202064a066c66702c6199426f877f093e1e4c3b784830cb6075c0008ca513de1b6c2b985750c61002600180250282000c48c8a49194a054c13489ef086219642f580cd12b6197401689af0cea25f434f81bd172d00060eb8285055608941078009000216e444d83e50ba903360018693093e16d44ad881900f61b4a02ac05502da002a02ac8eb00aa000c47f86dd0e2a036a02fc4830d121dac1628389010632ac02f820c80ab000c02a82b90c52239c48088f70fbe23fc32c80ab0cca1dcc247871511ea036c2b186e1159216a40a8863480ab002c02a816c81970e2438686f280ab000c47b88c90c36239c48087df11fe17ac00584b501961b7436f8b3d0a2a036c292852711da015447884dd019a096413280f9076a1d3c13181f90bb223a447d81fb1136065c1e8869f19ae22ac06b84cc819b033434440cb800623dc46488e712021f7c47f800b0156196c333866501961b840698b8b11ea18d42b18ae481a7000c34f86590fbe23fc2f584b50b3e23b401688f101a60d5c0de88e881a718d4066c02f0d8d032e001869f0cb2232447387df11fe17ac25a86db0a36149c24f88ed0e9600b4478802f01a61b1c0de8a0e805f011401740a7805a02c465e407982ae174c0b482650be5015601687f9197a0ed434a844d0d1100be241849f0ebe1d2c0ce80a6805b1fe465e8add005a0a4c03e400b801600bc13e829700a9019e033830680ab000c15487f105f100be001802f11de25b4019892101ce00bc47789650016258c4a5815d0c6e01bc4b78937000625b44778c7716c61fcc0df84830f761df424f80331242186408488d318d208ac1428819008a17c403d807907b20b6436d8aba805f011c001800b005e200c4d08d49131e23dc4a989e300ee1b8436e863700de0d6404b89a307ba34641ec8bef098203242e78431122100be005812f005e1c0c065402f8006002c09780cb00aa035458b83e1005e0332065c2a10c6600ba02ac00b025e05bc019802f047a18642958c2912ba247c03b86dd001a032a017cc7700aa1b44017416f8006002c4ad89971782246413c814b8006265c4db8b5b1026355c145897c825f000c47f88f503be23b206ac0d502be01bc09780ab0a7104be00189a9132e26bc306851718ea19e41c9824309710356001806318ee278c06a8a29005e015430689911b8226ac68d81bf07b22fbc64d8191019211c42d640d58006278c63b86d105820b0c02a843b0c1a370425c4063800626a403184ea805f16e401740cb8cb2031634f81f6805f16dc097802e8023000c48c400b8022052c005827d047e0a8c14b81550c1e032a008c00b01aa23bc4b28719018a25bc037800312da02ac008896481cf0d740848394818b000c3f988ef12da259c062895f0c1a00c463b80e702c609e207bc57b0dde05ec58940e78daa27bc48440c58c1a1cf40188c770da631d456e82bd058617dc36a84d701ce03dc0eb83110189035606a82b4812b04dc39d809481ab002c2638b1701aa05bc2d98b1700ab31d402a416f92aa0f840b785b90b6e1c1c6828c77088903560018b1712b606bc066c9a9019716cc0b7406380061d9a02acc7713c60b5c369400b855e1c0403180cd008e002c02a80d501ea0dd40e780031342256c0d78c75019503d634f83348197000c47181410c3a2f4c4fe89dd103231e422a826908890156066804700aa032c4d18975122221143658b0d145e1f741cf84311129032e02a80cd008e0ecc63b89e3019625fc48d812f057a1b2c07a81dc8197278c63b87150195075656e8220822b10c408a88ca819724e4061c845145e2b7424185730862241202ac003019a011c00581051342246415e895b035e186425c8c750da612f42db80cb0186015422281d918f209a42ec40cd800623fc47b87df00160414100827900061f7c08288ff120223c43ee8add025e075410f804711ce23b430c83e1019a199c08186de83ab232402380030c3623fc097890111e22b743ee87df020a239c47683e1019a199c0ea85d8819b127c0ee874b0fc203320e7c10504f206e61d98200835b1b2c48c40d58e2a09fa005c701055e000c02380d500161fcc4b288b512da242415e894b0c3200cc63b8b55124224dc08488d318d2172458d87b31032073a0aec00312da02ac4b282a50023324c4698cb104b62482005c00301aa002c00889a1035a22f2008c00b02ba035400881ad0fae080413c41ad8192088c13c401180061a7c48c88c500220cd4471415d800603540ae8803134226744d188bd122202ac65886df0a720d641ad8077035a15344f7843109be11b405887790dd606e415d415d81aa011c16380ab0dbe0d641ad807704de0574459861905a90356001800b0b3e23fc47b88ef05ba1a7c4768d0501aa0cd63148ad90959035647683e10c3222ac3ef88c901aa21341fc87a30c1207ec3d981d51b92120a16ec8ed000623dc47f80ab0f0629c2005c2af0016) (ReplayFast.packedGroup 6 0x3dc07383bf042e0832073c1411716128c07389910ffe25444b988d906a6243a073c00101ee085c07388f116822a8a073c24316c635544aa8977134a010c5d78c2101cd090e121827b12ae219c4bc424391be376446a4217842e05b207bcddf0fce24ac49188cd0dde010c525891f01ee0d4c36b400b82a62b8c00542419322264c13d88d88477245413d88ca84572d8c4d2891303d7308409981ea842f158c3368a230dd607ce40783830d1a280c07d81f316be0d941a2420d825a064c59a815282830544000862f0572050448088f5094623c4551868d03862d020ebc1c90266120a0a0c2b9000218bc0a08af5025a08340c98b350dd6054c346866d0b8a1b3c1e8848f022a075c309841a841b0504096800100220af40bf8a0702a5070e33682b282830ae4000862f094605040dbc62f0cda0caa0a0c141135626c44ae897f123616ec309829c828305040b64189967a146c028875082ff18bc3368afd0959050601287af06e101ce610846c801720f459a817f153d0006000800a8013280c0e140018e2a00040c48009001700040b240098002002c0a0823f00e60d04005832905f2085c0da8009041901ce148849b05f205541078073036a0d040db849a80130ca432c817500121a7c28d82258502194210bc3770935083e6ec82ee841b2cf40b641f98162340c2ad41eb88da2d6c22c86eb0dda15ac19b407380660ca200ec01d0c120edc66b8b6d082e1d92001c00300e5033e00180ce83bf000c22e41d98006118a0ebc0030a11074600187c8839f000c22d41bd80060bd205cc003017103f600180fc835f000c5c341ad80062b6a0d2c00303d5065e00183808327000c6ab41918006368a0bdc0031af105e60018cec82ef000c6f7416f8006378a0b0c003172d057600187d082a7000c4d7415180060ab2097c003118904b600189a8822b000c4ad4101800625f206dc0031341018e00189308003018c000893e818f000c4d08b3d131d00063818063127e1c540018063131e26844d1800111ee002c0a08d4b12ea2a8c6a98033036e24a2031c0030002036c063815f00c626a44c8851b00de01da031c003018e01bc30684ed02be036c03180ab167a08ec4c940c7818e040408a812d10da13aa096c0db0c1a000450a85b305a20f0c018812d16c60f5c2b687e916b61bbc0bd812f0283128c005412f8b560644589890a825b18342d982d1025a26fc1eb89ef121d04b615e890e822b036c48081010c1a000450a80c70016128c47a860d0b660b4413388f115ca2b741eb4101818e00044d5800b0002036c47c84a3132235544bb8ae5037e31dc02180e795ba35f2063c00301b6000400588ff1352128c00189b70c1a1d042d986d318ea0b0c00189b7102625f40638add0bed036e38080e70002002c38a81010c1a28544a4816d0c1a16cc01882d111d6058c06d86d482031c54000894081db03b407fc35709a103b607c860d0b6600c41e186d5089a0b82073c00300c7000403188fe81b727bc48240d782c21fe206ac0030359000606a80db01ae000206dc7010001035e0af806f0e06034206ac003158a0002052c03312390156001897d1232231422b877b161d002632c80c501550006005816d001224fc0018001001218a44d189a105721c544c780258ac60292004c0010012000c02a82cd136226dc06b895c8013002402a80250016128c06a40d78c3208ea06acc7702c6035436e87eb127214940698cbd0ff203fc39b40d58cb6034e2f580a980f624e2012c00900aa000438a86290572009411e80d31679009615c86290e2a31dc0b185eb004a02a406986dd0dbe2cf45368525069a243c11d8483057a10c44f789930ae6092c34f86b5163a11a435c80cc81a7196415880aa81530dc414f86e9014a08ec03d8972814b2cf428d8659023101ee2b88cbd145e2b74021807c80130a84001858f0006000448c8055086227bc15e80090c52204c2f58715132e158c5118b3315920e0c5cb868d00f625f435c8ad9014a256c5d880d3015214742d38151029e0b6a069c0030c521a3456c85eb03b219e463d89af00fa0d3435a8469019b1d9400940a983a214142b9875b08ea04b4280407b9446158c62f807b145e001c1cd407b961600b2004c00100aa0a84001865912321c544cb8563057a0ae4314881316661a3436789ef1592123c4ad8bb10b4a03b428e81d90e6e1a4a000c0550002268c004893f0006268436e851b0e2a263a015c0a701fe1fe2004c93f0006268405586590d3e194421181630c6e200c2f58715131e146c2b18b330ed2288c27e8043012e05dc1be807c8003000c02a800b096a00044db881711ca0eac0eb816318ee172426f849f0efe1e4c0048c930dba176459e875704561b4428a83d1133201143a188c7017a2292004c003136e23942c089b10d3e19643288423102e25742e48c7702c614143ad849f0066075c40c807b0e860b6436d8178800301540058009019a0dd42f584b50dba146c00088d90e2a233a000c6dd0a4e333c2928c77093e1e4c26f877f0ede11b424181d719260004142864313de29242b980a90aea00ac37540cd8006002402a83ad11c6050422585d90da22b6c2da85b90b6e1d0c63d80d50006238c06980cc81ab000c1ef895a81a7000c1d688e3001609641a7874f03f224c40fd8197010d033600181531026)))) (q (q (q (ReplayFast.packedGroup 6 0x18845eb80bb0d890446052800b0192252407ec9411272344449a40c98016032447540f3820a128c06fc9370fd60802066c935119e24144a1861315c5032600580a5054203342518d91019224da066c1050946030e0dc8936807b00f40228203186217e202ac05504f625e42b8850e8177153c4fc40b39256184c48f40af8dba1b841ab838b02f90296052800b02c9029600182830006131c000800b04f205b41508937014a18bc0a140a593c6289449c88cf120a074c061405580aa1e3a046c8d304f625a2039c66d012a08c420b811880c3185402ac61311a100de00588eb014a0a82005c7150007000c01b80010016059417c832900c2033402a406185f20ca415c806100ab05d459e403780060594001832905f205b413e8001001600dc06681ea806f0ca417c827d000202ec0f5400d820e24e2001c1510016000400188f51332003401b80cd132601cc4b183bf0ffe14e40b1872100aa243a039c0030002002c4cc800d006e03344c987ff077e23d42f5895102c6308401f802b094625ca02ac43113de02c42ad85750dd500fe390846d0a4a1b7201bc7ff077e23d401b80c912c500de3ff83bf11ea00042f58951121e0af40198927086227bc01b8973005a28bc0598bb50b3a1c6a01bc89f09ea18845308417094e023435f8324801b000c4cc87ff077e23d4000800b02da258c4f18037019a003201bc3bf12c6278c3ff80bb001b264c13c890f184225cc21881d48007000c52e8af500e6158c01b8bd10a2e0034109832f02c21bba01bc00315ea01cc2b180010016188408a8a230dd61a3401b8c410c3e00fc0808c5f07f2180201fc04d1882045444f862114c218445d0845f07f20194035887b0bca0f4461f812f09c2069c06f803f023500de1c1889f0c420ae40f6816109ea023402a8327006d023644f81ed0c421ae456c879c80e7000c60b8af514ba0004005816d00e62e2c066827902a604040c9815d145e29040218add0ac21b5c15e859d01e62ed42c3407395ea297405d8153002210c415e8279020205745da828f004b16740574003801617ac001802501aa25bc40b81bd12010096000800b004a0334001827900e625bc07e8901136212ec37086dd0cc20b4c13481290da501ce03983d511dd01ce07b83b300e60f6404640f792d2041c4bc408d81ee0d2c04640739b4e03dc67e4003804a00040058621113e033403984f502da2cf432c8135056e2f5c530841708be04c400140d58a36158c1fd86eb00860f645f7802300fa023422740738002002c01280cd1716366456387e700e50336036882d17bd009600580d5004a25bc07e8901059a1b8436e89e306b212344d886611236033413c8bc50371033640b897f0f9a16745da833c804b000415c8621004a02ec06681090766041c13c8979121603dc47840cd822223a462380cc8223284c03940bb8d3e19b40fb80bb17bd03560008409001503361d9807311d2239c47d8b2913960724099873680e700cc48180f712590186310869f0385002e000807301aa2e2c005849b02ca09f417c832903d606d433682f9065214ac030827905220a640668aa280c3158c375868d0449002e03980010b8e05fc06a807300c2002c4c888f5077e1ffc46c861513c6243c62e805713de074c09d8110819314845398200801701cc06a8b8b00c203240c88c17025a31044248615001618dc00b8011012a0af46cd83830233375c20a40c980e6035403080010a56346c51581070192113c1bc88f0819314ac37082691456171c5b181410b8e0322085c27b115101864778bd10fe6258c4b388d30c2a2d8c42489091bd6015c4f781d300c2156c23680990eba14bc11486dd1a32042c0cd40d580e6035424d816504fa0be41948001036e04640f5c1751a35046615c82f9065218bc336811904f20d0414c86eb019b0e0c34680cc837b2f1410041198ac614ac08c41b785f20ca4295832281ab01cc00085c701aa05fe4d5896f15ea266440b80fd1202278c0de86e104d212340a08a071361050631b80e7812e114c25c40d581aa24f403980d5126e0a84475852b0dc212344a08107127205fc503894281ab01cc073810901aa28940a0899111ea0efc4b9890f15ba278c02b86cb073e08820a0c07301aa039c08480010b8e05041068107019223c20a0ca250c6e005c0a0812d0202064c0ae80111482010c178858a8283025429586e1069a0c1206ac0e700e6042406a87ff077e23d44c8890f057a27bc13c8521037231945f98640819b02546eb86530ca20c4c117824f087a0d9406640d5800218bc0a08c17025a05fc0a985bb01a905fe31b801704f1050615c802504f1032668d852b0dc209a45f783d91456278c246822b140e28ac2958097122a114c68c8057098203242e740e781ce23d41df8033124d039e03980e702821f7c4778c1711f223a447d852b1a36113c0e486610ad6311c226883c82830504019812d02a6058441e4141924205bc031892b125a16ec370848d0da5039e03980010cda18bc2ed407381ce05940738001047e01cc5c581b502aa0be424d84a305220d04107866d0dd607cc377407382aa0be424d8073052206dc107407382aa0be4506832905be05fc177884916b607e45b1813300e503de5b181ea81cf05440a084a301ce26ac4bf88e5102e25741a9891a81cf128c0a08b8b0002) (ReplayFast.packedGroup 6 0x1bac0218907119622b41c68c3d00f9012e000800b063618a415c828910860c1c39d86730222012c02e8ab5110e27c421f80d8822300042ee81e1082904361e7800081e71e9400040cb858a032a076c001082a078464040e981721b7204cc87d0001007e058801e80cb246c032890e807b0434369400b80160264150400b801602645494037880615bc01e400b80161c040748099001601bc6c8800b02be250448e893d188e24144a18037126903a60748701001503ae695800081d30264005806f02be2504074893d1272146c59e855f0fea24144a18a0709f20bcc31d8d6081d3002c079815e81cf080449b403d81de00f2061c201116900de1628036815f289410040998e06002a026c0bb1252008e16886888017008c4a48023128200040118a830016247448282c51b36233c5298d86808f00043368651082a0f24261403b96660efa011c00100462bd4031812d0016045c620837b002100c65e88af5077e1e5400b40238002008c49988171356002c2e3811711ca246c018803b008e25fc1a9895c808f239410282c50c2a205c4ae804d13b61a141c2838701d2026446380470f65026600081ab063a138c0904047888e03ac02282610132084423c846f083d00ee4b78205058a185440b899903a2366c37086dd06ae0d5407381d71bca04c46b040318002045c38a89ab11ca246c1628d9b070a0e1c4d588e50c2a266448d82050062231c4ae832d088e01141308bf70131008e011804700761c5414f8389121e1f8c02c403b8e2a00ea04bc6ed139611340e4891480770004011800b022e011c0e0868d02461a3c00a866d0ca2194c21b841502da130c123803a80470004011800b022e0182041c35508da025c03ac1b301621bb2030c06112aa187c46e4023800209e404184cf008e002c2e381170046167c03a83310a421ea429c835504d612e41008453012e120c0578a9d0f2e1e8c4aa88dd0aea0afa03ac967080a094a002c07b099e041400287e304022422011c001022e133c061802300e9030e03d83fb000a243a01dc3c900760fc2002c389000a272a041c2790e2a00040058031008e045c6c8807580b2243c62e808280b302ec06140478016011c00089230fce24ac08b88cd123e0d4c48140478016128c38a8921124e05bc68d86e107b202ec000892b1092045c466827b009e156c02b89028063000418e85ae8017002c150800b1292002c49f800b1282002c02c85b30c1a28541688031123a24e402383d7066224da018c60d142a00c4076816c80632474005c13b00b2002c4d189290e2a05c2005c11b00b2002c0a6800b028601642d9860d142a0b4439e80ed00e9002e02c800b1256244c4bb8b0d058a0e2436985b50de5002e0a180590b66183450a82d10e7a00c4005859f00ea04d402386d506ae0cc43708111121101d6491890312422c343ee82208017183439e85b305a2285402c8141001601d20a6c92b122606644bb414380b205b438a80bb06e20a7c3748ba70f360e8428d844e826b030448541239aaa0c6203ac97300ea258a02cc13b00b224fc09d8059129204ec02c89410276016448e84cf0c1a285407c813500162414060c389058a0304564407f80fe0802060ccab1466030202cc71500b1046605d87a9040e088a02cc0bb094604644cd89a3131e24a4401891108ce25946a4838b16b621241628ba30d1e1b8402c84608233046408dc9ab024624ca08cc4a3023624ac4c8891312ce03e42958c4716b606fc5f782c50231046e25184cf0b6618341d0873d05a200c40a0811b0016243c3cd82c501831c34341407f8a42088c16580c100fd050605d892b1242249c0b789290e7a346c42486e115da013c1ec855a827704b406d85b300c62a44008413580f603b4632891108ce0b141c48083000a12cc1e9413188f2195a094c0f9001623641bd890e824728d448d411b81da26442b18318823332ac4514111829a2c52064c0bb1346263c061c51b0a0502ee1678000814b0d8c397401d803a093c11c407b871a0b8203ac7dd03a901c659e86dd0a42258a032c90b020e242202cc0eb0c81011e2bd838d0ddd00de10484e5031100060238000804b09144a8400b988e2ca41eb4003928224e4482893506a6233a000c0030e02002c00184ed00020094353840d174207ec1fc8037120a0af417b838316061bd201bc02500160a84000862100061a9c5308ba102be01c40e380750cb2004c2518295023100ce28d8962804b002c00184ed00de250c4a08557120900564d2880b12f224544ab835311bd002e3818002800f157c02c4003801625240058037065e000c06481110bd602941508007020a030a003c015076615c4517807b15ba1fe402188091696001c36b80250ae5005608088f1116e257c2908a728007032400081110c4217ac0528003113e002c00a80bb0066051c4fc806b032e019413681cc80cb08cc44f8621148e27e403582b703ce09cc0328af1093a2da439c403392920ecc47582a1126a02a4610803f005624e200ac00b0002044406480a5000602ec02682e30066046c0d180148237227c310811a80672a0c0ca88eb0eea15c408080331245046e27381230352291c03581e7010d02ee00084090221007e00f8cbd1396248a00ac08b0c42013405d81ff002902ee273862113f202ec0c78418823318841cb86ce8177)) (q (ReplayFast.packedGroup 6 0x104243821b0542012c262802b00f901060008005090e086c150830101ea012c23b8040804b1c540128005092202741ce8097008601340218491013a0194185842c809b0014027816c804b1c540058075000a025c05380ad009a0bb4012852b00cf019c03b40ad80160014180803f012e012c18480ad00ea029c0558071082902b600082b90c520c1c39d80dd034e1ef408e86b50319029e57a816103261bba04bc715000a025c021809d0922013c13c409d98820c2c00840978016001418084ad007f0eec000402b801617ac06a8a5f01fe08044af894b12ca00b401580f9007d020e100807f80b2258a031cc41062a04ba005c001000a002c24380630fde18bc0f789bb079627da031c001043602fc243404b817e0002005c0010016018c096800500220c2c6208117146a036a01ccd111295002e38a800a804b242418688b480170014005804b09220094005804b00fe171c0028b7100861244082839d1652311c091838b1092173c05681c10d1a05b4023803880ff00142488b7100c2048c1ce807f142a0c2c094891080970004005821f022e012c03f89ab1266246c51a89a280ff2c5c082807f1322263c487879b12e625443a28741161a11ec13b404b800a012c457830d120501fe05d8123109200140828b17142a1084623838b1652156c2e78781015a0c5c2f882c5071230e2012c04f004a2642027c3fb00b20c543ed403994be311c594804f0ace15ac6e68038809f082c375852b0749002e002800b16e20414248804307f609e2021c8d90616243a01cc6dd01061b82005c0010016001408b804b020a09e458b8a1501fe08043648043080a00e2025c3c500960136487830d1175012e6238b29009a0c3448987e300962442026cb29188e22fc3eb88bd009721241264043817628544d589a303a2246c224896f0b660b443f084c10f6a062a01cca2312c5002e00080bb000a24ac3f38933124e0e744818117125202cc2d9884900ae0e3c251804d16b624840b781490c6e156c0274005800a2b440028af5001601fc01c81610002188402584e90ff212b40804039800a002c03f804302a62bd4031801102c20b1451989cb19561c345d185130eb600e432286d280ff0014031800b01b62bd42f5801114d6032a025c7f901390016005800500fe023c380807f02be012c0e3408f80021964380808e80ff025c025807f01d2002c0028097008601fc0258659159e0f440538dec80ff0004002807f012f0004002800b0c42026444f806b01c6025c00086df069a11ca04bc0010016001432c887517ad024e4a5861f11a5024626588e480971c0c02580910126002c00280910c42012c2f586590bc20f4438a8096814f115429086db12d225bc3f98921080a242433182c5024d025e01984b900b901fe03f800a8123012c0058005000201fe31084e9082901ee05d86e1040e130203ac0010c420f343b681ef06a21774523404b8002002c025800480a30004025c89f1086188404c806b01c611ca021c621013201b44438090803f24fc5358904800b001400f815f00861c04068401f8e0600160218005003e01060558943126a24fc49b85b514e1001600f80430156002c2f5805106ea010421c804d0dbe0d5c1aa8097000a012c290852500f6252c4af80a708d9012e00f804300a20dd4026800b00821c5403a4005808601441ba804d015610e4005801f0082001403f851b0096030a03fc00b0086007c0288375009a133c04b804100ea167c03f40978892218203fc04301561b7c060807f120e24441f08da8800b010413c8521000a25ba03ac0ab0dbe0d541ab843903a2352408f81a50b6a29c403c8169046e2ca403a846c80a3007c021805100ee1c5402fcd490c32047a028c00b043e007c02180ab0bd6013436f835706aa1c5405d80ab0dbe10e436e81a5035e07446a4811f10b20f7c02f401f812e0dd40b680430156002c2f586dd0a4e149421c804d0dbe0d5423684a3030201ec00f8050812f0bb4005407f86aa010c055843902ae002c2f5805100fe244423380c116b61a5434b852f112901fe1aa81570b6a01e40b48b29046e11b4058809680a3032c48a404d815610e403b86df02ae24b449485b502d20132021c05100de2524028804300fe18dc069800a80ff010c02884a301aa24fc07c87eb00fe24da06ac91f12420bac49440938e2a01c2016c94b12de00b44af405181261c0c38a80430c6e002c2f580d903fa035459e851b06062b940df8817126625fc48d8667155e169c162805108e103664b98951005a2662049c04300161c0c25186370126148406c83e30a4217ac065890713ba244206cc91f13ba24a2049c00b0bd625bc49080cb1211012e05d85210a4e14944a5896f1242259402588d280bb25bc06a896280671484019404b81f200ba021c00102be18dc005804b01b205b4079827900ba196439d86df08a20d34088894905fe0a1c02180930aba1b12088c00108a206a406e816b05d2122442089f080bb09e400580d900b903ce0af815081b3002c3148279030501f631481828097057c31b827902da012c03e86590e7603cc0a38a5f0dbe036449989a312de257447288c712fe246c1aa8d0514e20114557817303b9036638a800b0bd60194065813880fb09e4005804b00bb1a7c3288653189a0a6c30440439b1e002c2f5812b0dde) (ReplayFast.packedGroup 6 0x1dc0ab8439000a02b4197862900fa042401f80290a66038412c8dfb027a014c1198601001e180c2078873022d007600580090bd6001431b801d009e00a4016401d806a002c34f80030012001413c80410052252c2cf802512de1fcc45a88d3003a196439d86df0dba051c2928799005d007605680fb0142007201ac00900960012004c7150016002408680ab000a0cbc36f843900ee055c0b68b3d0a4a00d40648993002b0ed40704009800a02b4005869f14060024338873b01d202fc08d83b11661002650180a30142105c08d80bf0011002e005806f01560054001800500162dc436f8a1502be1b742938525065e01fc07088db13362444102874e811b0014197896f011a259a005c00b002a061403fca1515e602ac002832f0dba1b7c168816902ae0382005c00b00fe019c0018005065e00a445a896f12ca1c644b3895f080e1d0419c80d680ff002c03f808f04f101fe13c800b0e2a010601487f300fe25ba005c0410015016e33880e8806f000c47288c712fe00dc4ae4041802a001425184a700b619ac02086dd0cb2028404280c302360ec4052404182da146c38a804080b702b407c839902890106001815912e615c44cc403591ca016446c4015802a00d405c815f0e02010201ac0b900b6005401a89368173016c00a809f80ce023e014893680b7001400a804b821200f4014c52100521b7201ec00300fa03b201acaf30156001419786dd0a6a14cc50a86df01c20b4412e899b134626746a9827480531484002832f0dc212e4134802908a6046200ac0030946000400a815f128224e43f588b100de13144a1890501e200f42ce82c9045a082407785f68043149c29285d305a2039c0dd86d2802b0004005c4a3001605b2000c07d000a02b4000400b8006252445889390672000c002832f129222c449f8939128231943a080d6800f15dc1c886ee8007008400187010006002c0af810501be016c002804b006a000c05c8007081a0ff444f81ff01a9001e025800300de00d402d815f002a023c4bb8807000e2642047c04b006a000c02d815f011e027c3ff88d912e60d4c4a8409f8006057c002806f00b6002c28d86e1069a027c0cf8125149a24e2047c907121e319c4854089811e01c2017c0bb005d000604480008247295c00041218e4a0002051c0a30001047e0e28000813f027c000411d94a6000208dc2570001045e65c800082230ccc00041039a02000207fc117000103e61bf8000810b021400040f5892e0002079c4e9000103ae1e6800081d3097c00040e7817610ba071c4430001038605d868881bb344c00040d9990a000206acd950001034e18f80008103020400040d1817618d2067cc590001032e6668000818720c400040c195ce000205fc0e3000102e60708000816f273400040b385d20002058c2e5000102be1b58000815b0d8400040a783e2000204ec1e90001025e0f7800080fb0c6c000405b8006057c251805a8097000c380800b0542000c037815f015601c4000800300de02ac0af804b0dbe0d3404f81cb167a031c46c83e71325012e28c80008043002c150400380160a8403e8001000a008401a800b020a000c3058061012e13a452f80e70829000e002802100160414001804b01be025e00080e1113e3164239404b8006001401080350016012c2518083002a20a42b88d6e8107000410c8443010d000e00080050042000c0418bd703d21052041c0010cda291c1b5813701ba34041f44003804200d4005827902da297c001403580020c84075402180160a8401080350106012e025800b0171020e005893f06ea002c002804f0156008c36f40218002002c01a8375010600140708097000214542a5807706d2008412481b0812f000427380e100160014266808707a2301c1e583f319d632fa011c0231285020e005815080fb002c4a44023817616d436e8157000a0cbc667816900450036006893c806b002c1508035020a02bc00080bf001624da02dc0330097002c082805b126d00d600582a10096002c3578001000a013c05580bf0b3e087c00586df087201dc03c893f017614cc36f8157020627cc1f083db096e32841328907006a1b4a03cc43912ca0a9403c404b8016012c03386af009b0014197804c80cf0014027c4150002025412884c918b219c405b400b8e0600040278005190a2f4418e836105ca02f40058715019d013e000831d000a0d8417280bd190a04140058715009e088c3f9400b8002002c002871d0829017e002832f12ba23444aa827b12ad010e000800506c213dc166400b8002001464287030016036c38a8042805709e40a5801080170004002802b0e06321408283750e2a0014197804d0016297c027c201010625ba026c0bb015601dc23284391a92047c0ab8cfd0b6a0b4454d8688805700040028c85020a1c54381802b01b6010e00881150296076413c402b800a042410f802b00be019c58b402b805602bc005402b8176119405580771a36352429a853303b6040a005c001000a0d8404a8304800b0014015800b0435007e27980008017001401584870002007c17381ef0056002c0af862f14ae0a844fc86590bba0d3402185210dc5010e0158936803f00ac005806f1286007c48e4041815601c2015c7030015009646983151169002e00080050602002c012848708ee0014012800b1292))) (q (q (ReplayFast.packedGroup 6 0x2e0b68047001300040b287150002002424d800105f2000c002805880131c54000800309360be4004816d04fa14ac000800b012a09e405b82710521002e03b80028013000416f81b505f2126c13c800794d20a42002c0011419000e194800180020a840018007000200140608c410c3e0452001c001000e036c30c81148003002c00780090002057c3808088800300340088003001e008c00380010122000c5b88011001e003400980170b3e002c13c802a80270544006c7150019004600580010126001a006c00f0e06002c003860b01e61054001800116e2002c004800f0bd601c4019865900ba2b54567400b801e000400480070c16000c002889f0016033c058800d05fd003e0008375000d00060008009000e182c04b89f9000a03ac34080d5003e000c07280af023a02643958dfa800300043578006800300040028109007a148403b85210012001c38a80430479000600380010d5d00260048061000d0026004800501822a4c003400b817e291c07a4009962e001e00582a10016000c003800f02be002400881e5023d0046003800f069a1c04003815f00661b82007c00f00160014004801f00220014004800700060bfc012815f023e034c05f809d0026067c1b380b48027057c1a1834504aa02d4045801a8023002400280cf07de1a04090400f80de001a005c703000f001c0058009001e0a843108003002204bc57a80150672004c0804015800604bc13c871500420402007c0070542001c005812d15ea002400280c102f2013c38a803080170024005802900120034005c00b000e0a82005c00700122bd40b6800b02f61c5401d400b825a00140608c410022081405680030cda0864071801d03bd001e00380090016000c10d400b800600140608b70800f002c00780090052001a007c00f0017001c004800b0c4200544b78027002703cc256400d800a02b4310889f013201ac05f8103010d002e00989490026001c004800b0052002413c800d0b3e00ae0018d91126e24144a188b1127228bc3ee8b0d03f21c843ae86df033a0d34015810e8053000c0028621003e227c04c82ff019e01ac05f80b08027001c0048013001e25bc31087fd0e2a2662009c715000e00243108099001e001413c8075015a002c0018d9100ca004c4b98993117623644b18b0d01e228bc42287dd09ae07e4390846d07f21d7436f819d0e9e043c0fd80bd0c0a0d1c0818b0901f1004e00180f70026041c2b38aaf1169004e099800300123644002832f12be05dc68d86590cc62b3c1e8807a801f001c028800880170024003801300ce003c005400d801a24da009c009000e004c00240278006257c45a83391211004e03a806d0c4219b434f829b0b8a031432886051582270c09f400f800a000c25684a303c602040718251042a0bfc07c8013015a1fb4264815b0205001e00780070012009c0148948805702f408f40299282250c6c389050b76061c54f40278006001402780238f520d34254811e801f003c0038023126d009603480a70195008e0038009000a007c4a480cd1281007e04b862f02461c8c52380bf01a9003e0078007000a252407e804e801f0cfc003c00900060014060801f001e36440118007135623944d8897f1236081404d8026800f002400280c1000e007c001800f1b22008c012859f005223744d2897712261f745178b0d01e207e43ae819d0226011402f4029800a0cbc11d80290b762a7c0c3883c8053237c4bc8205155e012437482fc804b12d4002832f00ca009401489ab136225fc3e68026805312d407b810714ea37c2012c2411331008e003801504f1007e0038017800a013c00ac0031b22001419785210f52080436e84b910aa114c06840078012001406080031b22001c046800f002a05b400b801f006e26aa00fc003000a0cbc02a82350ae225da00bc059054d005600480050182001c251808c800f00240028017002a259c4b7800712be00e403940078012001406088d304f231944a58045121237ac02b8007044d005600a8008803b072c00f80b2802f000c45a8015800a0304041400f8006001419788c7117e042c460400980122b4400482a10e2a002400a815315ea003c5e88a5d000a0cbc1df8213001200ac06d40158e2a18dc0048af5001e2f4406d83bf002e00aa007c00905420074004800f035a054c38180110e2a002457a8a5d077e00542b18a23046e1a5c1c88561043a1b4a00ec00905420024001812f003a003c2518101021a018c620801101e2057c57a8153161a008c2cf8115039e01140d0811303f2053c3ae819c804700240808003025e00860c98aae803b002415087030012003c57a800102f10056004803a801f000c004812f00de2bd40b684a300220ce408040098012057c001806f0e021c0c05586dd0a36031c4c980dd0b6a0bfc10f80208017000c4a488b1120a0ce449c4009801602ac36f8009001602ac011893e8017002404f800500161a7c50180090006003c17f805b00060bfc0028651014204440fa8085086a032a007c00902da002c25186370bd602a41664009800a0cbc004801d015601dc36f843902ae003c01280290a4a25944b4801511a500960018009003a003c05586df00ee055c21c8005065e00942cf80790a660384131826513e622f446d889b12a50096004801d0099003e00580ab0dbe) (ReplayFast.packedGroup 2 0xbe424d80d905be06d42518006800b00040b287030002059438a80050006000424d800900b20be2004c00102ca000413c800902aa03fc17d800d00160bbc00085bb05220a8c30b8a0a8017013c005400d8002002c24d804f0031002e000849b0016006400681b480170004005868d036a126c006c9cb05bd)) (q (ReplayFast.packedGroup 1 0x18843fe40098002059438a800100060be4003827d052e1fc2003c00102ca1c5400082df05f2001c0b384a305222b340b640078002059438180010e2a) (ReplayFast.packedGroup 0 0x102ca1c540008003000e09f417c80050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h91 h100 h105 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,Z1752,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z302 71),Z3993,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1113 7),(R u71 Z1997 71),(R u120 Z2791 120)⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1375,(R (R (R Z2302 u41 41) u61 61) u173 173),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u71 Z714 71),Z4132,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2411,Z3581⟩⟩,⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z954,(R (R Z1825 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4011,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R Z2059 u100 100),(R u120 Z2834 120)⟩,⟨⟨Z578,Z4079,Z578,Z578⟩,Z1415,Z2335,Z3321⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1575,Z2439,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1027 u5 5),(R Z1900 u69 69),Z2707⟩,⟨⟨Z425,Z4027,Z425,Z425⟩,(R u57 Z1225 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R Z627 u69 69),(R Z4096 u32 32),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2360,Z3386⟩,⟨(R u1 Z811 1),(R u1 Z1653 1),(R u57 Z2505 57),Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3976,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R u70 Z1949 70),Z2761⟩,⟨⟨Z463,Z4045,Z463,Z463⟩,(R (R Z1295 u58 58) u154 154),Z2253,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2384,Z3472⟩,⟨Z873,Z1707,(R (R Z2588 u113 113) u122 122),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,Z916,Z1769,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z310 71),Z3997,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),(R u71 Z2003 71),Z2796⟩,⟨⟨Z529,(R Z4066 u91 91),Z529,Z529⟩,Z1383,(R u105 Z2309 105),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2416,Z3603⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3946,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z976 u148 148),(R Z1874 u5 5),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u121 (R u105 Z2100 105) 121),(R u120 Z2838 120)⟩,⟨⟨Z596,Z4083,Z596,Z596⟩,Z1421,Z2340,Z3351⟩,⟨⟨Z778,Z4156,Z778,Z778⟩,(R Z1583 u91 91),(R (R Z2459 u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨Z163,Z3962,Z163,Z163⟩,Z1039,(R u6 Z1915 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z437,Z4032,Z437,Z437⟩,(R u57 Z1232 57),(R u105 Z2150 105),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u6 Z638 6),(R Z4101 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),Z2365,Z3413⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),Z2547,Z3896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3981,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1958,(R Z2776 u56 56)⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),Z2265,Z3231⟩,⟨⟨(R u70 Z679 70),Z4118,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,Z2389,Z3495⟩,⟨Z880,Z1718,(R Z2593 u122 122),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,Z1786,Z2651⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4001,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),Z2013,Z2818⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4070 u91 91),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1390,(R u105 Z2320 105),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u71 Z732 71),Z4141,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2425,Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3950 u91 91),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z999,Z1881,Z2688⟩,⟨⟨(R (R Z391 u41 41) u137 137),(R Z4019 u32 32),(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u120 Z1198 120),(R u121 (R u105 Z2107 105) 121),Z2843⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1430,Z2345,Z3373⟩,⟨⟨Z790,Z4161,Z790,Z790⟩,(R u128 Z1620 128),Z2483,Z3810⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3966,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,(R u6 Z1923 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z446,(R Z4036 u100 100),Z446,Z446⟩,Z1274,Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),(R Z4105 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2372,Z3425⟩,⟨Z854,Z1693,(R (R Z2562 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3985 u91 91),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),(R u7 Z1971 7),(R u120 Z2782 120)⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,Z1334,(R Z2274 u100 100),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨⟨(R u7 Z694 7),Z4123,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2394,Z3517⟩,⟨Z889,(R Z1741 u100 100),Z2613,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z948 u91 91),Z1806,Z2661⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4005,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R Z2035 u56 56),Z2823⟩,⟨⟨Z574,(R Z4075 u91 91),Z574,Z574⟩,(R Z1400 u32 32),Z2331,Z3317⟩,⟨⟨Z752,Z4146,Z752,Z752⟩,Z1563,Z2431,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3954 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1889,Z2701⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4023,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u120 Z1207 120),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2847⟩,⟨⟨Z618,(R Z4092 u32 32),Z618,Z618⟩,(R (R Z1453 u61 61) u157 157),Z2356,Z3380⟩,⟨(R u1 Z798 1),Z1634,(R u57 Z2497 57),Z3818⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3970,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,(R u70 Z1938 70),Z2753⟩,⟨⟨Z453,Z4040,Z453,Z453⟩,(R (R Z1291 u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨⟨(R u70 Z661 70),(R Z4110 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2379,Z3445⟩,⟨Z863,Z1699,(R (R Z2567 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3989 u32 32),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u7 Z1977 7),Z2786⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,(R (R Z1345 u59 59) u155 155),(R (R (R Z2297 u41 41) u61 61) u173 173),(R u128 Z3293 128)⟩,⟨⟨(R u7 Z701 7),Z4127,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2399,Z3524⟩,⟨Z897,Z1746,(R (R Z2619 u59 59) u179 179),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3925,(R u1 Z10 1),(R u1 Z10 1)⟩,Z905,Z1754,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3994,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R u71 Z1999 71),(R u120 Z2792 120)⟩,⟨⟨(R Z526 u91 91),(R Z4063 u91 91),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1377,Z2304,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u71 Z720 71),Z4133,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2412,Z3583⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3943,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z972 u148 148),Z1852,Z2675⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4012,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2093 105) 121),(R u120 Z2835 120)⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,Z1416,Z2336,Z3323⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1576,Z2450,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,(R Z1901 u69 69),Z2710⟩,⟨⟨Z431,Z4029,Z431,Z431⟩,(R u57 Z1226 57),(R u105 Z2145 105),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z628 u69 69),(R Z4097 u32 32),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2361,Z3388⟩,⟨(R u65 Z821 65),(R u1 Z1659 1),(R u57 Z2506 57),Z3866⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3977,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R u70 Z1950 70),Z2762⟩,⟨⟨Z466,Z4046,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),Z2256,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2385,Z3473⟩,⟨Z875,Z1710,(R (R Z2589 u113 113) u122 122),(R Z3909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,Z1772,Z2647⟩,⟨⟨(R u71 Z311 71),Z3998,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u71 Z2004 71),Z2797⟩,⟨⟨Z532,(R Z4067 u91 91),Z532,Z532⟩,Z1384,Z2311,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u71 Z727 71),Z4138,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2420,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3947,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z977 u148 148),(R Z1875 u5 5),Z2682⟩,⟨⟨(R u1 Z376 1),Z4016,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1187 u32 32) u56 56),(R u121 (R u105 Z2102 105) 121),(R u120 Z2839 120)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R Z1423 u91 91),Z2341,Z3352⟩,⟨⟨Z784,Z4157,Z784,Z784⟩,(R Z1585 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3963,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1041,(R u6 Z1918 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z440,(R Z4033 u91 91),Z440,Z440⟩,(R u57 Z1234 57),Z2161,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u6 Z641 6),(R Z4102 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),Z2366,Z3415⟩,⟨Z845,(R u105 (R u65 Z1675 65) 105),Z2548,Z3897⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3982,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),(R u7 Z1965 7),(R Z2777 u56 56)⟩,⟨⟨Z477,(R Z4050 u32 32),Z477,Z477⟩,(R Z1321 u122 122),Z2268,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,Z1513,Z2390,Z3500⟩,⟨Z882,Z1725,Z2594,(R Z3913 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,Z1789,Z2655⟩,⟨⟨Z315,Z4002,Z315,Z315⟩,(R u7 Z1130 7),Z2016,Z2819⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4071 u91 91),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1391,(R Z2326 u125 125),(R u128 Z3309 128)⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R Z1555 u32 32),Z2427,Z3635⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1000,Z1883,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z396 65),(R Z4020 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1200,(R u121 (R u105 Z2109 105) 121),Z2844⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1434,Z2346,Z3375⟩,⟨⟨Z791,Z4165,Z791,Z791⟩,(R u128 Z1622 128),(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3967,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z447,Z4037,Z447,Z447⟩,Z1275,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u6 Z650 6),(R Z4106 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2374,Z3427⟩,⟨Z856,Z1695,(R (R Z2563 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3986 u91 91),(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1095 70),(R u7 Z1973 7),(R u120 Z2783 120)⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,Z1336,Z2276,Z3257⟩,⟨⟨(R u7 Z695 7),Z4124,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,Z2395,Z3519⟩,⟨Z892,(R Z1742 u100 100),(R (R Z2615 u59 59) u179 179),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z949 u91 91),(R (R Z1820 u44 44) u164 164),Z2662⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4006,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u120 Z2040 120),Z2824⟩,⟨⟨Z575,(R Z4076 u91 91),Z575,Z575⟩,Z1412,Z2332,Z3318⟩,⟨⟨(R Z760 u32 32),Z4147,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1564,Z2432,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3955 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1890,Z2703⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4024,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1210,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2849⟩,⟨⟨Z619,(R Z4093 u32 32),Z619,Z619⟩,(R (R Z1454 u61 61) u157 157),Z2357,Z3382⟩,⟨(R u1 Z800 1),(R u1 Z1644 1),(R u57 Z2499 57),Z3820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3973,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R u70 Z1941 70),Z2758⟩,⟨⟨Z457,Z4041,Z457,Z457⟩,(R (R Z1292 u58 58) u154 154),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3178⟩,⟨⟨(R u70 Z664 70),(R Z4111 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2381,Z3446⟩,⟨Z866,Z1701,Z2579,Z3905⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3990 u32 32),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R u7 Z1978 7),Z2787⟩,⟨⟨Z500,Z4058,Z500,Z500⟩,(R (R Z1346 u59 59) u155 155),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u128 Z3294 128)⟩,⟨⟨(R u7 Z703 7),Z4129,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2401,Z3545⟩,⟨Z898,Z1748,(R (R Z2620 u59 59) u179 179),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,Z1760,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z308 71),Z3995,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),(R u71 Z2000 71),(R u120 Z2793 120)⟩,⟨⟨Z527,(R (R Z4064 u32 32) u91 91),Z527,Z527⟩,Z1378,Z2306,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u71 Z721 71),Z4134,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2413,Z3598⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3944,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z973 u148 148),Z1860,Z2677⟩,⟨⟨Z368,Z4013,Z368,Z368⟩,(R u71 Z1156 71),(R u121 (R u105 Z2096 105) 121),(R u120 Z2836 120)⟩,⟨⟨Z580,Z4081,Z580,Z580⟩,Z1417,Z2337,Z3327⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,(R Z1581 u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,Z1035,Z1905,Z2713⟩,⟨⟨Z433,Z4030,Z433,Z433⟩,(R u57 Z1229 57),(R u105 Z2147 105),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z631 u69 69),(R Z4099 u32 32),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2362,Z3390⟩,⟨(R u65 Z824 65),(R (R Z1661 u41 41) u161 161),Z2511,Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3978,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R u70 Z1951 70),Z2770⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,(R (R Z1318 u89 89) u122 122),Z2261,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,Z2386,Z3489⟩,⟨Z876,Z1715,(R (R Z2591 u113 113) u122 122),(R Z3910 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1783,Z2649⟩,⟨⟨(R u71 Z312 71),Z3999,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z2005,Z2806⟩,⟨⟨Z538,(R Z4068 u91 91),Z538,Z538⟩,Z1385,(R u105 Z2313 105),(R u128 Z3306 128)⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2422,Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3948,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z992,(R Z1876 u5 5),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z379 1),(R Z4017 u91 91),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1194,(R u121 (R u105 Z2104 105) 121),(R u120 Z2840 120)⟩,⟨⟨(R Z601 u5 5),Z4085,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1426 u91 91),Z2342,Z3353⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,(R Z1586 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3964,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1043,(R u6 Z1920 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z442,Z4034,Z442,Z442⟩,(R u57 Z1235 57),(R Z2169 u122 122),(R u120 Z2904 120)⟩,⟨⟨(R u6 Z642 6),(R Z4103 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2367,Z3417⟩,⟨Z847,(R u65 Z1679 65),Z2551,Z3898⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3983,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),(R u7 Z1967 7),(R u120 Z2780 120)⟩,⟨⟨Z480,(R Z4051 u100 100),Z480,Z480⟩,Z1327,(R Z2270 u100 100),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,Z1514,Z2392,Z3501⟩,⟨Z884,Z1727,Z2607,(R Z3914 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R Z1794 u100 100),Z2656⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4003,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),Z2022,Z2820⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4072 u91 91),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1395,Z2329,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z739,Z4144,Z739,Z739⟩,(R Z1558 u32 32),Z2429,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1884,(R Z2697 u100 100)⟩,⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1202 120),Z2117,Z2845⟩,⟨⟨Z612,(R (R Z4090 u32 32) u100 100),Z612,Z612⟩,(R (R Z1450 u61 61) u157 157),Z2348,Z3376⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,Z1627,(R u57 Z2493 57),Z3816⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3968,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z1053 u69 69),(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z450,Z4038,Z450,Z450⟩,Z1277,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R u6 Z651 6),(R Z4107 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2376,Z3441⟩,⟨Z858,Z1696,(R (R Z2565 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3987,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1097 70),(R u7 Z1974 7),Z2784⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,Z1339,Z2278,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4125,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2396,Z3521⟩,⟨Z894,(R Z1743 u100 100),(R (R Z2616 u59 59) u179 179),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z950 u91 91),(R (R Z1823 u44 44) u164 164),Z2663⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4009,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u120 Z2045 120),(R Z2829 u56 56)⟩,⟨⟨Z576,(R Z4077 u32 32),Z576,Z576⟩,Z1413,Z2333,Z3319⟩,⟨⟨(R Z763 u32 32),Z4148,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1569,Z2433,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3956 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1892,Z2704⟩,⟨⟨Z421,Z4025,Z421,Z421⟩,(R u57 Z1220 57),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z622,(R Z4094 u32 32),Z622,Z622⟩,Z1456,Z2358,Z3384⟩,⟨(R u1 Z802 1),(R u1 Z1647 1),(R u57 Z2502 57),Z3823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3974,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1065 6),(R u70 Z1944 70),Z2759⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,(R (R Z1293 u58 58) u154 154),Z2250,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u70 Z667 70),(R Z4112 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1502 u32 32),Z2382,Z3469⟩,⟨Z868,Z1704,Z2580,Z3906⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3991 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u71 Z1988 71),Z2788⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,(R (R Z1347 u59 59) u155 155),(R (R Z2300 u61 61) u173 173),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u7 Z704 7),Z4130,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1529,Z2404,Z3546⟩,⟨Z900,Z1749,Z2630,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,Z913,Z1763,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3996,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R u71 Z2002 71),(R u120 Z2794 120)⟩,⟨⟨Z528,(R (R Z4065 u91 91) u100 100),Z528,Z528⟩,Z1379,(R u105 Z2307 105),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,Z2415,Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3945,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z975 u148 148),Z1869,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z370 1),Z4014,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u121 (R u105 Z2098 105) 121),(R u120 Z2837 120)⟩,⟨⟨Z590,Z4082,Z590,Z590⟩,Z1418,Z2339,Z3328⟩,⟨⟨Z777,Z4155,Z777,Z777⟩,(R Z1582 u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨Z162,Z3961,Z162,Z162⟩,Z1037,(R u6 Z1914 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z434,Z4031,Z434,Z434⟩,(R u57 Z1231 57),(R u105 Z2148 105),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z633,(R Z4100 u32 32),Z633,Z633⟩,(R Z1478 u125 125),Z2363,Z3412⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2541,Z3895⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3980,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1952,Z2771⟩,⟨⟨Z472,(R Z4048 u91 91),Z472,Z472⟩,(R (R Z1319 u89 89) u122 122),Z2262,Z3211⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2388,Z3491⟩,⟨Z878,Z1716,(R (R Z2592 u113 113) u122 122),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1784,Z2650⟩,⟨⟨(R u71 Z313 71),Z4000,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z2011,Z2817⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4069 u91 91),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1389,(R u105 Z2315 105),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u71 Z730 71),Z4140,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2424,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3949 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z998,Z1880,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z382 1),Z4018,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u120 Z1196 120),(R u121 (R u105 Z2106 105) 121),(R u120 Z2841 120)⟩,⟨⟨(R Z602 u5 5),Z4087,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2343,Z3372⟩,⟨⟨Z789,Z4160,Z789,Z789⟩,(R u128 Z1617 128),(R u128 Z2480 128),Z3773⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3965,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R u6 Z1921 6),Z2736⟩,⟨⟨Z443,(R Z4035 u32 32),Z443,Z443⟩,Z1269,Z2170,(R u120 Z2908 120)⟩,⟨⟨(R u6 Z644 6),(R Z4104 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2368,Z3424⟩,⟨Z849,(R u105 (R u65 Z1681 65) 105),Z2560,Z3899⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3984,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R u7 Z1968 7),(R u120 Z2781 120)⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,Z1333,(R Z2273 u100 100),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z691 7),Z4122,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2393,Z3505⟩,⟨Z886,Z1736,Z2610,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u91 91),(R Z1796 u100 100),Z2657⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4004,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R Z2034 u56 56),Z2821⟩,⟨⟨Z564,(R Z4074 u91 91),Z564,Z564⟩,(R Z1396 u32 32),Z2330,(R u128 Z3313 128)⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,Z1562,Z2430,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3953 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1886,Z2700⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4022,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u120 Z1204 120),Z2135,Z2846⟩,⟨⟨Z616,(R Z4091 u32 32),Z616,Z616⟩,(R (R Z1451 u61 61) u157 157),Z2351,Z3378⟩,⟨⟨(R u1 Z795 1),Z4167,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u128 Z1629 128),(R u57 Z2496 57),Z3817⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3969,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1054 u69 69),(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z451,Z4039,Z451,Z451⟩,Z1286,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),(R Z4108 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,Z2378,Z3443⟩,⟨Z860,Z1698,(R (R Z2566 u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3988,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u7 Z1976 7),Z2785⟩,⟨⟨Z495,Z4056,Z495,Z495⟩,(R (R Z1344 u59 59) u155 155),Z2280,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u7 Z700 7),Z4126,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1520,Z2398,Z3522⟩,⟨Z896,Z1744,(R (R Z2618 u59 59) u179 179),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,(R (R Z1824 u44 44) u164 164),Z2667⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4010,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u120 Z2051 120),(R u120 Z2833 120)⟩,⟨⟨Z577,(R Z4078 u100 100),Z577,Z577⟩,Z1414,Z2334,Z3320⟩,⟨⟨Z769,Z4150,Z769,Z769⟩,Z1570,Z2435,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1025 u5 5),Z1895,Z2706⟩,⟨⟨Z424,Z4026,Z424,Z424⟩,(R u57 Z1223 57),(R (R (R Z2142 u41 41) u58 58) u170 170),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z625,(R Z4095 u32 32),Z625,Z625⟩,Z1462,Z2359,Z3385⟩,⟨(R u1 Z804 1),(R u1 Z1650 1),(R u57 Z2503 57),Z3824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3975,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1067 6),(R u70 Z1947 70),Z2760⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,(R (R Z1294 u58 58) u154 154),Z2252,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1505 u32 32),Z2383,Z3470⟩,⟨Z872,Z1705,Z2583,Z3907⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3992 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,(R u71 Z1991 71),(R u120 Z2790 120)⟩,⟨⟨Z507,Z4061,Z507,Z507⟩,(R (R Z1348 u59 59) u155 155),(R (R (R Z2301 u41 41) u61 61) u173 173),(R u128 Z3296 128)⟩,⟨⟨(R u7 Z706 7),Z4131,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1530,Z2410,Z3550⟩,⟨Z902,Z1751,Z2639,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)

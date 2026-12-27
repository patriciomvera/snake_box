import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1974385) (lf 286739) (lf 286739)) (node (lf 2066251531580122365960) (lf 102266661453876) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691421857) (lf 9150593986187843141784)) (node (node (lf 117110136283283) (lf 8389607532) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3260675) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 1679437) (lf 130307497435301)) (node (node (lf 106113677893785) (lf 3162439) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 5839167571) (lf 9150634525732254580904))) (node (node (node (lf 13423149193) (lf 132507191877809) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160357) (lf 1736788) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 118208171548823) (lf 69827243663455) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (lf 35737953443865) (lf 8707854109071898132676) (lf 16040911015)) (node (node (lf 3615787041520735256611) (lf 3318163) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021021) (lf 5704810516) (lf 68727060930637))) (node (node (node (lf 13825851550) (lf 1007699) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 101715094462613) (lf 17114718431) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3211553) (lf 4228128799) (lf 4228128799)) (lf 1116998273120764056) (lf 13893198023) (lf 62129454227529)) (node (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 47834259308566) (lf 139104396091621))) (node (node (node (lf 29138736029715) (lf 17249018041) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 139650862661696) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 7969714099905612644488) (lf 141304224686273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 14966579351) (lf 3178801) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 12396716465226540220488) (lf 136904835915977)) (node (node (lf 56628003282983) (lf 98967321215016) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299262110) (lf 123709622509721) (lf 13503521126143398363182)))) (node (node (node (node (lf 1335443) (lf 508967238281003088) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750308872) (lf 117659824472116) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 549490837693284426)) (node (node (lf 117110136348821) (lf 8389492796) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 120409073901723) (lf 3178761) (lf 120409073901723) (lf 120409073901723)) (lf 103366442524836) (lf 7315529805) (lf 129757741613220)) (node (node (lf 864779649745649816) (lf 3162443) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570810909) (lf 6107619411) (lf 16040960171))) (node (node (node (lf 147339658756124) (lf 141303419347153) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289417) (lf 1867876) (lf 128104984289417) (lf 128104984289417)) (lf 9445602263833815416992) (lf 123709890977997)) (node (node (lf 117658348617879) (lf 69827176546398) (lf 117658348617879) (lf 117658348617879)) (node (lf 35737416622121) (lf 126458870415456) (lf 35737416622121) (lf 35737416622121)) (lf 1035945575865450695) (lf 6510329888)) (node (node (lf 12684861595) (lf 3195157) (lf 12684861595) (lf 12684861595)) (lf 106115288703145) (lf 6376005711) (lf 1908841)) (node (node (lf 93469629776035) (lf 3178861) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 121510330671253) (lf 13429734148748914294828))) (node (node (node (lf 3422724115) (lf 679987) (lf 3422724115) (lf 3422724115)) (node (lf 12550774955) (lf 138550948364346) (lf 12550774955) (lf 12550774955)) (lf 55530236715075) (lf 8265136760400524181660)) (node (node (lf 101715094462601) (lf 1153061708313116862) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 139654083887216) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 6375596059) (lf 3178789) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 16040714439) (lf 57731139051561)) (node (node (lf 125905692565667) (lf 105563317338136) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 14967054551) (lf 139104396091565))) (node (node (node (lf 29139004497941) (lf 141303956185273) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 141303956119745) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 1486237360290627659) (lf 59930162520133)) (node (node (lf 53328528793625) (lf 3178813) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 123709085573321) (lf 132506789388489)) (node (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 123709622493337) (lf 16175194287)))) (node (node (node (node (lf 1122313) (lf 132507192107241) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 549489187821797402)) (node (node (lf 954862087519248530) (lf 139104127525053) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 12027736550504854511682) (lf 122610245099679)) (node (node (lf 981886983952629915) (lf 3195149) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 14832738507) (lf 61029808365639)) (node (node (lf 1008911880453062808) (lf 3178833) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187765) (lf 6107586579) (lf 15973843114))) (node (node (node (lf 13691617436) (lf 132506789224625) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 2064508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 13745439023113) (lf 69826371108926) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 139653010145376) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453641) (lf 123710025212113)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 7449731147) (lf 57731273498665)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 118761551593620) (lf 16980517101))) (node (node (node (lf 5570224147) (lf 2040023) (lf 5570224147) (lf 5570224147)) (node (lf 12550758563) (lf 117660629778496) (lf 12550758563) (lf 12550758563)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 101715631349909) (lf 141304359002305) (lf 101715631349909) (lf 101715631349909)) (lf 864788446912544936) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 10805829787) (lf 3162407) (lf 10805829787) (lf 10805829787)) (lf 4501284810151336230954) (lf 53331750412361) (lf 66527500509225)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070832476190) (lf 14430036119) (lf 1957999))) (node (node (node (lf 10182836931263069331474) (lf 8389615707) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 50031738740763) (lf 9482770506747171569856) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286613) (lf 120410282221763) (lf 486445941139456068)) (node (node (lf 53330676293657) (lf 3211583) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 132505178579145) (lf 128108474212521)) (node (node (lf 95668787273890) (lf 123156577386536) (lf 95668787273890) (lf 95668787273890)) (lf 35738356162593) (lf 136904298930377) (lf 140203907735759)))) (node (node (node (node (lf 145140367032329) (lf 141303419363561) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 121510733373595)) (node (node (lf 47830836371475) (lf 1153060608667254972) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 15906513101) (lf 495453140528185382)) (node (node (lf 6644080675) (lf 3277139) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 5704925252) (lf 1941613))) (node (node (node (lf 148439304618014) (lf 9445818464107209818288) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 252219172996694024) (lf 17249067199) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11216124835161333678124) (lf 138553766936676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 468418346611163144) (lf 123710025179297)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 14027448523) (lf 66527500755017)) (node (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 52232641470535) (lf 15906676941))) (node (node (node (lf 10403094675) (lf 139654621610198) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 126456722931776) (lf 4094009387) (lf 4094009387)) (lf 11953868503918762827842) (lf 69825498701915)) (node (node (lf 119309428007061) (lf 141304224751857) (lf 119309428007061) (lf 119309428007061)) (lf 3959857203) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 62127843418185) (lf 128108608659625)) (node (node (lf 1026919682362613922) (lf 131951596797976) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200686117039) (lf 136903762043093) (lf 69826572574799))) (node (node (node (lf 99516071190675) (lf 8255135803) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 105785658223678075989245982)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986900) (lf 13893198019) (lf 486445941139210276)) (node (node (lf 106113677910173) (lf 3178821) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 1080978823360118984) (lf 136904835670185)) (node (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 292768064398032928) (lf 9150593986187843240136) (lf 16040911023))))) (node (node (node (node (node (lf 548883) (lf 62129856946257) (lf 548883) (lf 548883)) (node (lf 3837174995301750325284) (lf 105565196386356) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744829) (lf 9150593986187708924056)) (node (node (lf 99516339658901) (lf 68727664902204) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 120409073885339) (lf 3293443) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 5167996997) (lf 129757943210180)) (node (node (lf 123705863938201) (lf 3211591) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 6107603027) (lf 9150666052579047833768))) (node (node (node (lf 368669) (lf 141303419347177) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 1753174) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 120960977551514)) (node (node (lf 118208171532435) (lf 69827243663423) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 963883583378350274) (lf 1843297)) (node (node (lf 4093878293) (lf 3293455) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 1695823) (lf 131407143297191)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 121510599237829) (lf 68727060930605))) (node (node (node (lf 1204243) (lf 1007667) (lf 1204243) (lf 1204243)) (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 119307280507029) (lf 17114718399) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783081) (lf 139653412798566) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 141302345474257)) (node (node (lf 6375612447) (lf 3244321) (lf 6375612447) (lf 6375612447)) (lf 1116994424494424216) (lf 14966972619) (lf 62129454227497)) (node (node (lf 99517145063587) (lf 98966247473176) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 51682885550102) (lf 132507057823949))) (node (node (node (lf 46730922074131) (lf 16712016089) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 7969822190145161576596) (lf 141304224555201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11289668610479358230546) (lf 8560262142083443753096) (lf 13060754226330580041762)) (node (node (lf 14966841503) (lf 3211569) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 12396716473473078771788) (lf 136904835915945)) (node (node (lf 56628003266595) (lf 1376296) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287689390) (lf 119311441666201) (lf 16175194343)))) (node (node (node (node (lf 1597587) (lf 508967238281003056) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 423388398255423514)) (node (node (lf 810733705035423890) (lf 141304224653533) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 120409073868947) (lf 3211529) (lf 120409073868947) (lf 120409073868947)) (lf 103366442524820) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 1008894837821505688) (lf 3195211) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 95507501207548606221221916) (lf 5839151171) (lf 15906463915))) (node (node (node (lf 1417373) (lf 141303419347121) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 1884262) (lf 128105521160329) (lf 128105521160329)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 117658348609682) (lf 69827176546366) (lf 117658348609682) (lf 117658348609682)) (node (lf 62125695688745) (lf 131956428636256) (lf 62125695688745) (lf 62125695688745)) (lf 1035945575865442498) (lf 53332622835744)) (node (node (lf 14832345243) (lf 3227925) (lf 14832345243) (lf 14832345243)) (lf 106115288703129) (lf 7449747535) (lf 62129454243941)) (node (node (lf 1351717) (lf 3195245) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 120960776315076) (lf 13429788193594314162220))) (node (node (node (lf 5570207763) (lf 67076786634802) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 139650460008506) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 119307280507017) (lf 141304359002361) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 141302345441441)) (node (node (lf 4228112407) (lf 3195173) (lf 4228112407) (lf 4228112407)) (lf 67624193466427) (lf 16040845519) (lf 66528037642313)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 14564384919) (lf 139104127590605))) (node (node (node (lf 46731190542357) (lf 141303956054201) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 1269787) (lf 141303419248833) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 113813212455107) (lf 55531981545509)) (node (node (lf 53330676293663) (lf 3277117) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 132505178595529) (lf 132506789388457)) (node (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 136903762026697) (lf 140203907735783)))) (node (node (node (node (lf 40134926082057) (lf 141303419363565) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 4501428942383386017818)) (node (node (lf 1237015) (lf 140754468831452) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 981886983818403986) (lf 3244301) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 15906480331) (lf 495453140528414790)) (node (node (lf 1335331) (lf 3211601) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 102157552558725185994768402) (lf 130857723052202))) (node (node (node (lf 385055) (lf 9445818464107210014928) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 2080894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 18143619768329) (lf 572024230268092478) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 126459138850916) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 6375989319) (lf 66528037642343)) (node (node (lf 29140078370853) (lf 3162479) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 120960574849172) (lf 16175177933))) (node (node (node (lf 3422773267) (lf 2089191) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 119859653066816) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 1826911)) (node (node (lf 119307817394325) (lf 141304358904033) (lf 119307817394325) (lf 119307817394325)) (lf 1080961229026328744) (lf 119310502109321) (lf 9445746397716005126304)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230938) (lf 62127843434569) (lf 132506789404901)) (node (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 999917878962077846) (lf 69826572574823))) (node (node (node (lf 10182981046451145187346) (lf 8389615675) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 954875284611965122) (lf 69825364418591)) (node (node (lf 50031738707987) (lf 9482770504547611443392) (lf 50031738707987) (lf 50031738707987)) (lf 31339638464533) (lf 13758980291) (lf 486445941139456036)) (node (node (lf 10625612834976808796184) (lf 3277119) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064504365) (lf 132506252353741) (lf 136905372803273)) (node (node (lf 126455112851618) (lf 125355600674856) (lf 126455112851618) (lf 126455112851618)) (lf 35738221944865) (lf 123709622395033) (lf 140203907735727)))) (node (node (node (node (lf 110512261243017) (lf 132507192074449) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 1523770) (lf 101716705222821) (lf 101716705222821)) (lf 106115288670369) (lf 122610245001371)) (node (node (lf 1252017190694215698) (lf 139104060407996) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 14832738501) (lf 16040927463)) (node (node (lf 2886000675) (lf 3162463) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 5704925204) (lf 68727060930661))) (node (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 117660227125306) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 3615931174303144902723) (lf 139103322218709)) (node (node (lf 252219172996677640) (lf 141304358887647) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 11216124835161333661736) (lf 139653278580836) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 468418346611146760) (lf 141302345490641)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 14027448519) (lf 66527500754985)) (node (node (lf 10773132750418941878306) (lf 3187075) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808193998979228) (lf 52232641372183) (lf 15906676909))) (node (node (node (lf 10403111059) (lf 2039929) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 131954281152576) (lf 3288703013) (lf 3288703013)) (lf 11953940561512800755778) (lf 53332690034719)) (node (node (lf 101715631349897) (lf 141304224751841) (lf 101715631349897) (lf 101715631349897)) (lf 3557187619) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 12819095707) (lf 3195179) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 62128917192781) (lf 136905372803303)) (node (node (lf 1026919682631049378) (lf 136349643374616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117023) (lf 119311441764505) (lf 69826572574767))) (node (node (node (lf 117108257235091) (lf 13946306041455445753914) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 123159530176596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964864197) (lf 123710025195735)) (node (node (lf 102815008792731) (lf 3195139) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 14698537163) (lf 130307766132933)) (node (node (lf 106113677910169) (lf 3195205) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 1080987069898670284) (lf 9150666052579048063176)) (node (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (lf 292766964886405152) (lf 8265118743802991411352) (lf 17114718415))))) (node (node (node (node (node (lf 548899) (lf 62129856946225) (lf 548899) (lf 548899)) (node (lf 3837174991453258285064) (lf 109963242962996) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691389105) (lf 1794139)) (node (node (lf 117108525703317) (lf 8389607484) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 102815008776339) (lf 3326211) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 7315497035) (lf 129757943210148)) (node (node (lf 123708011454621) (lf 3227975) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 5704933443) (lf 9150666052578913616040))) (node (node (node (lf 630813) (lf 132507057856721) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 1785946) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 122060489179290)) (node (node (lf 86871620378770) (lf 69827243532351) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035941177416278210) (lf 53332689952801)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 5436465227) (lf 15503777959)) (node (node (lf 11476967587) (lf 3228003) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 1543675923) (lf 811091) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 139103053717661)) (node (node (lf 101715631349911) (lf 17114587327) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 136355548954736) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 2080595991) (lf 3277089) (lf 2080595991) (lf 2080595991)) (lf 1116998273120665752) (lf 16040714443) (lf 66527500738633)) (node (node (lf 125905424130211) (lf 1245208) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 423386199232135190) (lf 132507057823917))) (node (node (node (lf 46731190509587) (lf 16712016057) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 117661166649416) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 7969822186296669536392) (lf 141303956250849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 1663051) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3309873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 114912858317001) (lf 128108608430249)) (node (node (lf 1324083581899038754) (lf 102265856147496) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1144019871287689374) (lf 123709622493385) (lf 17114734831)))) (node (node (node (node (lf 1597603) (lf 508967238012370992) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 549490837693284378)) (node (node (lf 954848893111279762) (lf 141304224653501) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 12027664488512367419458) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3227913) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167217803412) (lf 14027432139) (lf 1892455)) (node (node (lf 1008911880453079196) (lf 3244363) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 95509714830349899919622172) (lf 5839151123) (lf 16040681643))) (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 1966192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 1253401) (lf 69827176415294) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 136354475212896) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 53332622835744)) (node (node (lf 10805813397) (lf 3277077) (lf 10805813397) (lf 10805813397)) (lf 136902151184565) (lf 5302214727) (lf 66527500755045)) (node (node (lf 29139809902627) (lf 3244397) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 990910679573102740) (lf 13429788191944442740780))) (node (node (node (lf 1812127763) (lf 2089209) (lf 1812127763) (lf 1812127763)) (node (lf 11745452195) (lf 109964048269376) (lf 11745452195) (lf 11745452195)) (lf 55530505150531) (lf 9298167940976811278492)) (node (node (lf 119309428007063) (lf 141304359002353) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 139654620758136) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3227941) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 8781650092566125297862) (lf 66528037642281)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 122609976533143) (lf 139104127590573))) (node (node (node (lf 46732801155093) (lf 1153058409375531192) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 9482770506747171700960) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 120410416455883) (lf 59930430971973)) (node (node (lf 53328528777241) (lf 3309885) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 132506252353743) (lf 136904835899593)) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 119311307448473) (lf 132507192058063)))) (node (node (node (node (lf 145138219417609) (lf 132507192107217) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716168335497) (lf 136351522422836) (lf 101716168335497) (lf 101716168335497)) (lf 106115557105825) (lf 122610379350219)) (node (node (lf 47830433718291) (lf 140754468831420) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 981886983952621714) (lf 3260685) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542185) (lf 14027432133) (lf 495453140528414758)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 1744981) (lf 15839346858))) (node (node (node (lf 647199) (lf 9445818464107210014896) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 105565599039546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 18143619751945) (lf 17249067247) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 131956697071716) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 468418346611163204) (lf 123710025179345)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (lf 106115288604825) (lf 7449731143) (lf 62129454243913)) (node (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 990910679573102740) (lf 16175177901))) (node (node (node (lf 3025491222364862709779) (lf 2089175) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 101715094446217) (lf 141304358904001) (lf 101715094446217) (lf 101715094446217)) (lf 1080969475564880044) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 12819112095) (lf 3227943) (lf 12819112095) (lf 12819112095)) (lf 4501275802401721630746) (lf 62128917192783) (lf 136904835916005)) (node (node (lf 810742502202319010) (lf 125354526933016) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691405471) (lf 123709622509781) (lf 62129856897103))) (node (node (node (lf 10182981059645553156114) (lf 8523833435) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 1026932878649893058) (lf 105784551419033653416149022)) (node (node (lf 10404224882845128286226) (lf 9482761497348356702400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 14698520779) (lf 468429893160960036)) (node (node (lf 10625756950164884652056) (lf 3309887) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064504349) (lf 132506252353737) (lf 136905372803241)) (node (node (lf 126455515512999) (lf 126455112319016) (lf 126455515512999) (lf 126455515512999)) (lf 292768064666533936) (lf 136904298930329) (lf 17114718439)))) (node (node (node (node (lf 11275534473) (lf 132507192074417) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 1572928) (lf 97318121808009) (lf 97318121808009)) (lf 141300197695649) (lf 122060556427466)) (node (node (lf 87421443301523) (lf 1153060608667254972) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 15906480325) (lf 15638257863)) (node (node (lf 3422871587) (lf 3211615) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 46734747664404) (lf 62129722662989))) (node (node (node (lf 1695903) (lf 9445818463007429755056) (lf 1695903) (lf 1695903)) (node (lf 1342104577880981547) (lf 119859250413626) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 88520954929301) (lf 141304358887615) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3326235) (lf 2214846491) (lf 2214846491)) (lf 864792845361676440) (lf 14966989007) (lf 57731273269289)) (node (node (lf 10773348923201055662114) (lf 3219847) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1564735) (lf 51682885648454) (lf 16980484301))) (node (node (node (lf 84672462880915) (lf 17249018089) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (lf 11953940565911115702338) (lf 53332690001999)) (node (node (lf 119309428007049) (lf 141304224751809) (lf 119309428007049) (lf 119309428007049)) (lf 3557187603) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 62128917192777) (lf 132506789404873)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 123709622509769) (lf 69826438291535))) (node (node (node (lf 99516339626131) (lf 2072701) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 14698504387) (lf 130307766132901)) (node (node (lf 123705863954585) (lf 3227973) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 1080987069898670280) (lf 9150666052579048063144)) (node (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421881) (lf 9150593986187843240088) (lf 17114718383))))) (node (node (node (node (node (lf 141841429446674) (lf 62129722499121) (lf 141841429446674) (lf 141841429446674)) (node (lf 3837174995301750325256) (lf 116560312827956) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389089) (lf 52232909905947)) (node (node (lf 117110136316053) (lf 68727664902204) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 5436448837) (lf 127558718357668)) (node (node (lf 123708011454617) (lf 3342663) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 5704933395) (lf 16040960203))) (node (node (node (lf 630829) (lf 132507057856689) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 1835104) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 123709890978005)) (node (node (lf 117657945956498) (lf 69826438225983) (lf 117657945956498) (lf 117657945956498)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 1035945575462789314) (lf 6510329936)) (node (node (lf 10537361557) (lf 3178773) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 11476983971) (lf 3309923) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 1812111379) (lf 811059) (lf 1812111379) (lf 1812111379)) (node (lf 11611234467) (lf 136351925076026) (lf 11611234467) (lf 11611234467)) (lf 46734143692867) (lf 9298167940976811344076)) (node (node (lf 119307817394327) (lf 140203773386943) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 138554572243056) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035271) (lf 141302345441489)) (node (node (lf 4228112411) (lf 3293473) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 14966972615) (lf 66527500738601)) (node (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 122610110881991) (lf 139104396091597))) (node (node (node (lf 46732801122323) (lf 141303956185305) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 119860189937736) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 141303956250817) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286643) (lf 1486230763086635074) (lf 59930430972003)) (node (node (lf 1318945) (lf 3162419) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 132505178595533) (lf 136905372803301)) (node (node (lf 1324114368627269666) (lf 105564391079976) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1144019871287591070) (lf 136904298930389) (lf 16175194319)))) (node (node (node (node (lf 13020446866) (lf 508966138500743216) (lf 13020446866) (lf 13020446866)) (node (lf 92919941079177) (lf 125356405981236) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744801) (lf 549490837693218842)) (node (node (lf 954862087250813074) (lf 141304224522429) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 12027736546106405347394) (lf 140202699612375)) (node (node (lf 981871590655615122) (lf 3178765) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366241058964) (lf 13758980293) (lf 61029942616135)) (node (node (lf 1008911880453079192) (lf 3342667) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 95509714816837451367415836) (lf 6107586627) (lf 15973843146))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 2031736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 18143619768341) (lf 572024230268092478) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 138553498501216) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 6510215200)) (node (node (lf 12684894365) (lf 3162391) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 6375989323) (lf 57731273498697)) (node (node (lf 55528088969251) (lf 3309933) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 120960776315028) (lf 16175177957))) (node (node (node (lf 3422740499) (lf 2040039) (lf 3422740499) (lf 3422740499)) (node (lf 12550791339) (lf 116561118134336) (lf 12550791339) (lf 12550791339)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 88520954912905) (lf 141304359002337) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 139654889193596) (lf 132504104607913) (lf 132504104607913)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3309861) (lf 6375858207) (lf 6375858207)) (lf 2287666513556575436826) (lf 1712209) (lf 62129453998121)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719620923932702) (lf 14967038103) (lf 9298240007367613317292))) (node (node (node (lf 46732801187861) (lf 8523849851) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 131954818023496) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 32437673615379) (lf 9482770506747171700928) (lf 32437673615379) (lf 32437673615379)) (lf 33538930286629) (lf 13893214411) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3162431) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 123709085556937) (lf 136904835899561)) (node (node (lf 127005338427555) (lf 119858042454056) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 136903762026649) (lf 132507192058031)))) (node (node (node (node (lf 145140366901257) (lf 132507192107185) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 122610379350171)) (node (node (lf 47830836387863) (lf 140754468700348) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 14832771277) (lf 468430992672604198)) (node (node (lf 2885984291) (lf 3162451) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 46734814781461) (lf 15973564586))) (node (node (node (lf 647215) (lf 8892402629997261095088) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 109963645616186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 252215324504653832) (lf 17249067231) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11216124826914795126824) (lf 136354743648356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 468414498119122952) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (lf 136902151184553) (lf 7449862223) (lf 62129454243881)) (node (node (lf 55528894308389) (lf 3309935) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 1761367) (lf 16980484325))) (node (node (node (lf 10134659219) (lf 1892567) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 119307280490633) (lf 141304358772929) (lf 119307280490633) (lf 119307280490633)) (lf 1080969475564880040) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 14966595743) (lf 3309863) (lf 14966595743) (lf 14966595743)) (lf 4501284809600976371738) (lf 53331750395977) (lf 128108608659657)) (node (node (lf 1026915284316102818) (lf 126454038577176) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117051) (lf 119311441764553) (lf 62129856897071))) (node (node (node (lf 86321931657363) (lf 8523833403) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 1026937276696404162) (lf 105785658228184424664121374)) (node (node (lf 10404368998033204142098) (lf 3162371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986916) (lf 120410416439491) (lf 486444291670442020)) (node (node (lf 10625756967207516225564) (lf 3350935) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860085) (lf 1008921229322191048) (lf 132506789159081)) (node (node (lf 126455515504802) (lf 131952670539816) (lf 126455515504802) (lf 126455515504802)) (lf 292768064666533920) (lf 136903761928345) (lf 16040911055)))) (node (node (node (node (lf 13423018121) (lf 141303419363537) (lf 13423018121) (lf 13423018121)) (node (lf 128104984289445) (lf 1638472) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 122060556427418)) (node (node (lf 118207768879251) (lf 2089087) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 15906611405) (lf 15638257831)) (node (node (lf 6644097059) (lf 3277151) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 46734747664404) (lf 62129722662957))) (node (node (node (lf 1695919) (lf 1007715) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 123157785346106) (lf 96218878664867) (lf 96218878664867)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 84122774184073) (lf 141304358756543) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 136354877866086) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3178785) (lf 2214846487) (lf 2214846487)) (lf 1116998273120764072) (lf 16040730831) (lf 66528037642341)) (node (node (lf 10773348927599370608674) (lf 3277179) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738356244527) (lf 51682885648406) (lf 16980484269))) (node (node (node (lf 1220629) (lf 17249018073) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 138551351017536) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 69825498701911)) (node (node (lf 6789122479188201341064) (lf 141304224686305) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 12819095703) (lf 3309867) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 12396644407632502292552) (lf 132506789404841)) (node (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 136904298930391) (lf 69826438291503))) (node (node (node (lf 117108525670547) (lf 68727732019261) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 102814874558611) (lf 3227907) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 123708011454623) (lf 3342661) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 1080987069898653896) (lf 8855486620552901755048)) (node (node (lf 26940786663433) (lf 1474612) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421873) (lf 9150562459341049888920) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb438b4cd9861a0c24099808c99af14642bb4c238db2308a66ac1c50e09334e16287f31075334651c8a37147a333e2c18b2a999b09c41d84ccb85b2286a664c3d90081331e0948622923726ec48d49b3937626ca499c039013624844da8932998b0b6417b4cc390de312a660c2b3101d32fe39586f0997b21bc4404cbb9092166a638c6d90e6231c265cc1210d5132de3e88790996b0cd420f4cb3877a0fe2658c55d02e21aba657c875115132b63e8878e995711142cc4ca98cb231aa653c487194b157425a4ca389660822650c7691775327e0e887590e0d32761e188aa99371da441e4c998eb21c0a48fc91f0071325e24385c0992b1d4c3814c938f82313a648c43309cd323e3e88838991b1e6c3784c8b908216fa644c873190f0ddc4424c8591821e3a5c1c8731705320e3e88799107132063cd888098ff1ffc3c74c7d810e03a263dc7d31151316623e8c5898eb017c63a4c7981020c3a1f7c3ef0d5131de19f8087068931d622285b098e706dc5a84c71836e1bd2637c7990de12d7e5af803898db01b417d4c6b8aba1a9a634c1b705ed319e06c80cd00b931962c08c2898c70dac4424c6182e21aa262fc2b3101531763e8883698b716042cc4c598fa21c4a62bc47d09b931562c0859a98a705a43564c518c56225a627c8cd1129313646688929897197c4544c498aba2022623c55d101d311622986f09887162c47c4c4191be224a61fc79911352c862c2858715f923ee4de88fa91fb23f42278b20987b05bc584cb09007130ee03482f8970b01b45c24c398b4a0c3a61bc319186b0b641b682f698671e645a8490f921e00a2618c6530da530be2c08c26985b1d146114b0385ba23e647c8b0298570ef41b584249853121c2de4c2780da166a612c06d05f1308e22a86f0984300e43f08923134226da457c3c3115d26264dd8988876b10fc287847887670ed401583b296f7238460f8b6b0f8e2dea60fc897112a19145d14bb98ae62ee25b5c3ab16d5307628c85150e05306660c863f0f96224a60ccb7d1831306e0c286410da1306644988950c822daa60bcb3d09fd305628d84729827146c23c4c118fde20ea606ca8d0e562a3a604cc090f961f346064c0f98121f243e38c0d963600c4605c3ab112d3026449889507522c6a603c31b002602ea602c72f0e6227a2601c15302be109258dc637163530062a2853910752ffe3f8856b10752ff619a818701cd2fee2f986d497f30e9c1854bf78d061b325a2c7ef16892fd6167842097e720f414b883297e307a41194bef8f321c0a5f6c75f106d2fae32a86a897d318ec5f3c46f0b692f9613a803097c722545f0c63715e92f7e1c0888497bb00e41e68921136a25ca5edc1d10ed61c125e8c3af075a2f425ecc4870e252f5e318889a97ab07443b587af0e092e962948ba497a70ca45c74b7586522dd25e8c7c70061266e4dd899a979f0e4418449a386520b3c20f49259346241e01c890712492f362ae86ac9797162432a860c9793042c3124bc7873a226a5e2c10b06d12f0e3e1803097830e9c44b4bbf8fba22a25dec66311612eee237870297731f0c41e4ba38f8e2e8a5dbc7d3176b1b643894bb3890e2ec636c8716975f1b643e9872b0e292eb632f88ac97570a7c0204ba988fa1c4a5d3c6630d5a2e9629588a897471f240184ba18fa622aa5cfc639173b11ac2d54935937624d25cdc16307cd2e66456853711552e5e1b58896923b00e407b891d126f26f449b4b958f361cac5a84b938b7a14d44544b918fb222a25c7c2cf084d2e361ce836297170c1c3844b898fe215b441c4b8788e200c25c2c5810b392e0e1b8888497031a3427d862496ff11942d54b7d8f9a00c25bdc64311252de61eb8aee96ef19644564b75859e10a25b9c36d06a12dc627e862496df189c30f4b6d8fe601025b5c3a900612da646f87c111292d9e242871292ab26e44aa4b6591a2224a5b1c7b711292d8624585bd0a6e1c4a5afc91f130b26e44c24b5b80722d6c48e4b5d8b12199c24585bc96b723f44ad823a8d0b235c2ee86850da92d6646883a711292d5e16c837705ed2d5628d803096a7115437a4b518db21bca5a7c30f169b0e941d18030967b144459e4b4b8e0e1c1428e87c500612d2638387050a3a11ca5a3c2510f2d2d163f6804096871f8c3cb4b418546010259fc5130c452cf6289889296770f7c1ee80409673017c2cd4b37826e0d8a59ac36302c6187a599c10b0c3d2cc61ea8362965f113c3784b2d90822cae22a85989653147c3c74b27916a2252592c69516471a4c0204b2191f6001a58fc0670b352c7638487030ede075257dc00703722bea58dc63500612c661d08af4962f0e8458ac39f00612c4e3c8879704f2144c0184b11853e06a2587c4f500612c363fe8b0b8ff60102584c91d160f00a4488c8fd12212c1647c8067160723dc0034b0189fa1e5257fc06700de2bf60038afb805223dc4dd890e95f31cfc3794af7923626ec4c84af58f7e1ef40184af389f62bc6349861c95df0e441b14aed8702220a575c45514d12ba6003803911f626f448e4ae7923a00e2572c43f0f1d2b8e04385b095c328443998a1295bf0c6450e4add943a2b6e19189e295b329fc3998a8095af0c4c1848ad5943a0c644ff4ad395a62adc55f872b15892b4e5698ab30e662ad2569c72d0e7e2af2568c1270061) (q (ReplayFast.packedGroup 6 0x16f4702c52d091e001c4c34e03909e2a3a6f9c2d910960bec66286db0dba01bc033837311f2243c6f3c4570b31149651785251be6286c6fe8de714fa37fe53c8a77140e162416c885310961b6453f4de793fe0b646f385831bfe380c55388531c022aa2701c58305b2380c4298ab310961b8436f8c550b3218245ae86a700ce141c4c6c4e711fe2632701c2d91be2214c4fa8e018db2212a6f8c2d9063a06dc2cc8457089e212c62a82f70dba01bc0338df09bff2a34429884b0db22a3a6f9c5251bee37cc51f8a3d1bf7195451d4df39bf637cc6fec879144937ee5068df9941619545044df385b237ca6fbca7b1beb29e432a8a769be723246f38583109637cc5538655151937ce36c8df30caa1fd45544df38fea2a3a6f3ca9b1512160442588530db22a72292ca2f1be637946f08de7147e28e45008a3d1476160c6578c550c1a18242df88ad0d4e01bc03385249bcf37cc6f28de11bcd37ce6f08acd157627f45258a97150e2a9450c81b70b1221e418e82d90b32212c22b844f0b360bdc30686dd008e046c6f8c37315f937be49f81729bdb160c35386a9174a24544a2817302321832292c14501ea1494147893715cd37ae6f58323063227826f5c9e7063a280a6f4c9e3063a27fa6f3c8ad1442288c4f189ff145228942c0831d05b206dc17b83490c1926ae1b689aa9bcb21dc43a8a3c9bc721dc6dc4de19bc2378c54c86691515378e32c865f151137865588a970caa2a926efc2430f25377629e854709c1376e1b883f49bb3094468149db955a2b144ed86a90d4e05b40b48dd78ab615545844dd58996134441b4dd381120e941854dd193c60c9c4e24dcf864e004c1044dcd82ae062a6e5cbc3006211c43844dc9853a0a840d44dc784a235643c84dc59ab21e3a6e1c03f0a8637063cb89a104a536fe2a38543088536f60b080a89b77151c2554db9943636de67c88ac9b6b05740864db38a961ffc34dc03b0d3d1a5e34d803d0d2d36c640c88230f1d36be439886f149536b623084da9b571d0c3a68ab69b530a6402049bd945226f44ff4da79b4a19342d54da58b6204d42d549bb8c5e26ea6d1c87110e628f26d0c2d31b3f09cc6cec2670f21366e21f84651b2136664398c8911021e6c5074d918f1e26843e74c198f2226fe3848999834a26624dec1b716ad26ee30a8633134200c24dcc30d061609d40eb49b589fa13d430a84750b5526ae16c831518d1269e23489a589fa110a4d0c78f04da1e5a190c17106420fea4ccc26903a9265e0da8b509317238c60c497785223642014c9770051001e4bb8006927b25dc49e4039934200e2481c9a11205251e4d08946922b26d448a4905936a2412480c9b512011b8e4dc86e291ff26e447f494d93722532498c9b9126124ae4dc892a921b26e4486496f937a26aa4b3c9bd1315256e4de895a929726f44a54929937a24a248cc9bb12310b8e4dd82e292b326ec4b7495193762562497c9bb12a1248e4dd892e90f726fc43d46e3934a1b8a490c9a70dc5164e4cc85929233265c2c942e392ce0b8a01cc923007124564908038805324640144913922600a2482c9150051001e48280069207240c00349019202001a47fc8ff000d2ede3958bb698471cbc6114c0f91c2303a66dc6d919b522be43b88ae9a5b0cec6964d238676348a639c73118e5306e4718c1a9b2f21bc5764d9590de22aa693c2691a4d34be46e8d2e9b270cb45e74d158652345247bc6d90dbe1b8400381bd11ee26ec4a44d9184ce0b526c7c171062e0fda6c6c1370ca200bc1dd4d8b8036039a6c4c4fb0c39361e27d87949b0b159426d4d838d1a18726c0c01f046a08dc6bfc1a303ed35f61cb8c509af71b4c36681870bfd35e627d878e9aef06042144d758a9614f441d4d73906a14fc41e4d7189f61fdc3c74d6f89f615326b6c6530d9d35ae00d80e89ad31e2c3114d67839e1c126b2c1250845358e236870a9ac31ee43c7850f0e05357e0ae83629abb162453b4d5b8ae61b4a6acc7b30f6a00c26abcaf51129355612483609237246c01c4d5389de1e3a6a8c51b0e11353e25c84bb085611726a6c3891109352e33288ac9a9301a41c482f89a8f350c0204d45834a0d826a1c10506c5245e01489a1122d35063348d3f8b1216f269ec8450de10416082800e9a771e643844d39906a146441d4d3782ae109a69ac86f110534ce36c8a7c91f723ec0034d31856a2446014891112c525f64dc897c92f726f44bd4d2f872e2252696c7790bee21b2694c7d1114e34a2695c059024e0242694c5c308fa1c9a693c1a503b5349600d80de9a47006c2fb80e69a4321c44404d1f84d20d8268ec56f0d9d2bde2b08af7007132be32c8cae9a3709441b04d1983560bda68bc4630e0534560e88bce9a270544092818a9a2311142a784da9a1f202c0d582a7045934363cd88829a1713e42214d098b1229e2683c8eb0aea20ea645cc8b1151341623687029a070da41b081291625340601c891b12112f0e3e28bc299ff0ad467ec039123625824c0c9bb130133ee4558cf98786287267bc631112e33d630f861d04f233ce09483e5967a00c21f1c3e500760f8a678c4870b8533be65c888499db19cc4564ceb908622aa674c4a30a76152441b4ce790860bda672c6450c8600c2671c63f0c8200c2670c65918c1337e29385bc99bb00b401783b099b7) (ReplayFast.packedGroup 6 0x33ea742c80b10120aac6eb4e83848e1e42740c5810b7d39fe1b68e7d82d60fda73dc2d906ea39e603782f89cef004c1034e758f5e39a2737c7bb0e1139b600984ba9cd31d4c3824e438f6e2aea712c79d1c33156c4044e13836e1b6463987df1cd9046616c83c306da0462708c1b7198933de0db86f8923b0eac5b58b3d0a3a188c70885b285530a2448e411985f20d4c1fa8d8f07ee011c08c82a900e624ac48f4cf5912e33d4449498d9c2e18d431b898c998f18c444987b70c62225c449827919ee331c0998031167a188c708c0591b69331e13c86310b5e16cc2f5851d08ea00c421f8cc6833327fc0cc8a268a4b2aa43e98aaa8333066451943498f6e1c220ccc2d91c4a149470c89e31cd20d2432c86650cc629e45518e13153639bc573891f123624fc708884b1c7e309c2cc859b086201bc0338b0711fe141c0cc86af186e05ca71fc31d1c7b0b647214e1194f20c7416c85850b0e23fc0d68c3705f63314037806d06e605cc58386af0aae156c5338a9f0ed238fa1a4c9e3069222a47088e13153638f45514e13863a216c16c81b70e8e384c739c2fb0b2f21142cb86f49ce3399c6f6434993c629e454288ad115238f453e831d036e1d1c662836b069222543cc860d108a1bca737c3c91c7a22aa735c47d176d39a64288a2e9ccf160c6134e538b0a161c47c4e2d94ae1d5452c4e259ca638b455789f11c4a2a9a716ce2d13fd38ee2c888fe9c5b28cc72985251c32278c7168e3b15722a6c32c8cd11c62295a71dc9ab1cce196471d8aa29ccf06dc18e82d90e8e0bdc4d588ad077a0d247338aa314be39ac7344e6d8dea2b9c2858b069cd70c7416c82f706d6176c2eb89dd14e6373c153842502ce1aa2734cc75108a1832733c1b7063a0bdc1b58e65912a225c3228af49cc71eac01489b09c5b38b45144e618cb22892716ca31135621447164e5f836e31d272ec75114d531d637a8c7505f5396e2c7884a9cb305cc3574e5783c2077c5744e558bb616aa729c6e3146139462ab86a69c9f1c1c381827703a9393660e85769c970acc1fa4e4796d62272721c373036706cc17b4e418412081c0ca81e68dc71edc3718df199ca224a371c7cd112a09d413587090f221e542348545182d149629286e314621b946f08e191c822ac454b8a871be22862708c5830b361834456806d01e23842720cde11c3222a471ec7d10f6e1e3c4498895167a38f271fc7b711262254381851b1c7b04dc3244e378b0216f2490cc6b15791b8e29286e3146237844908a97154a162471b87b70e0a224c44a827519c938de3aa876d158630a453a49219bc238644908cd114aa38c61e188ac9c530acc18a83f49c4f0ce443649219bc2288c70c892119a238d45294e21925624e2490ce350b12213c4908c2919a22934237876d0f6e1c0a490ccd114b1240e3b387048dc714943728de11c32240c5518aaf142e2a544fd8acf0b120b64371884a920738644818a19141a38dc50449038dca378470c82d91c422b344fe8a97154a0c742c4884b0b7a16fc21b8e2906da30dc17c81ab035a011448189210f6e121c384846f14e938866f08e191c4222b41e18e3e9c43378470c8e311bc238f470c86e5115a0f0c71d88ad07863884371c8ad07860f241e588a9108a16f42df84370e2214d4713891f035a1b8a71ec2d91c32212c2c488ad078638ea292c5251451388e155880c8a4b1a5c1a385251bc238647118aa3155e285c54a89fb159e16247214e239c8238647118a191c6e2832711ce191c46391c71e4e4987960f245844e4785b239162c4884a9c5b334452e4e239c46378470c8e2d1c8a38f671e89ee9c5b38b44fe4e459c8a334471a89e69c8b2114721c1b7135616f42df8e27115939064f68a09135638fe6688a509c7b26ac71dccd114a538e6480892c9c47388c4f84e3799a2280c71ac3c3175938ce0798afc9c6322b41e18cd113cd38be5d68ace9c5b26ac7144e2b9256244a713c14b079222a429a8915128a183435480ed1c4d38a66688a609c4f0d240b9831b198938965068e239356388652a8cd19c2e1914321898d95ea2dac44a45258a4a0ef4668898d143537f63068e210c1126366fe898c9bff2a3432a8a9a9bfb288c5138df38caa28924c6cdfd109a263453e8aa7141e2a346f8c2d90b02212c2de8e070d4d26366ff898d152627b45448a09063a06dc2c18df2931b16046f8898d1415384e4f78aa1036e0c746f94df185b2160442586d910a6160455f8df113e9001e22d800712fd381e21b85270b36166403384af0a0e384a668ccd11c0d383616c884a9c0f37845258de5115933466f08e1919a222b45434cd19c32378466888ad152d334670c8a2519a222b455d4cd19c0e22b450c498d8b3231542de85bf0c12115422b844f008a2632292c525109a37847068a39149629045008a3d147637942c18cd10b3231543068609095a113c03780671c4316f42df8e05028a212c07a82db1c3f23fc49c4e1d827e013408c80f49c37113c2474e0d9c3238344ff498d8a5a381442582df1319381636c86dd1c09386643b8879154938367068a209c2f224c44b8e1587562bd2706ce0d1451384e22d8979130223e4370848e9c230f241e18dec9c1f0f244994e0d944a37847038a229c1705cc704c9051289381e2c182d91096166462a86090db21b6c36e845500ce))) (q (q (ReplayFast.packedGroup 6 0x462787c7091e1b26643ca4f0b93321c12784c06f18a93c1e2ad86a69e071d4c3e087049c131aa4353813f02e6156c7044ef98786363a08cc119144d37be076860c823328bc08c8a3093b7004c25b41198232278a0cdc15d0c45046608c8199063a276c6f781990232066a77bc1731de324544a249db93b6066a760c75100263bc24edc31d187638fc43b89db11593ade04a88fb0b16212c21b85bc987f13943c749db87920f2c75b490196d63c0212cc12700b2022a0cdc87713b622b208cca2f1462240418f8c3b0cbe198c33286590ca6066c43b82d9033204644f789ed0c623b0430f85d701d627a461f88ab06ae0d4c12c828906d60db457380391136279c58389650f3223842ab82b513ee1d2c4074c3f8cc619941e483c3114e00e44f3896511c227dc2ae874b1012203412f82b48233240418f86630cca19640cd859510ee066471f8c3f11563bdc6f0811914a6238454f87d310ae2a7277bc65310ee0b64318861f01d60d5c1a9836b11360a2432986310c3a187c331866515ce256c11d84fd15ea064c742c101001d30fe71f86590332289418f8c3b0ca60b647608631114e0f0c32f86631d0a294477988e1160e2a44280855b0e9a2dac61f88089d0b229c1e486630cca175c4ed874d1de6375c7428b070a1639b450f4ed3943a23845164ec18c6216bc30f805f024e39c617c836b1cb32bd444d49019202066a4edca2d11c233e2480c6590332289451886530c62187c07589e3063a38fc33186650b2a21dc16c8119120222ac1a9835706d60dd4144889b122a251477c87b114592406331866510ee0f247798915128a28744ad82d911c228b477c8375198a3b4c1aa419b8336289a154c2d905f20d4c1a8806702920aa2225c3c9079621dc7798e0f0896247c48a8b07000a26144cf86750b02170442585990dc21144247419b90ee066472c819b115a0f2c1e483c3120227bc73889ea920321dc45683c307920f2c4ed8877115a0f0c4808a851506293c18e88e1150237be71f8877115a0f241e588a90fb224544a283c305b23b046f7837505f1240643b88ad07860f241e58ef71bda2a820cdc6590cca198c4f78aa314f22a844808e3f1df6066c1e483c3122a294c4a288e102e62a7c6eb86ae9e031edc44d4ec182e63a566eb86ac9cb3066472c8a2f13c628847818ef69cb3278c72c8a210c0a28bc480c6630cca3c041e489009cb328843028a2f1df639640cdc31d10ee3a540cd4e59863a198c332887707920f0c67c8a3111c2246c7608a2d127e156c72c4f0390ee22b41e183c90796276e18d89db150a2a0c5278e3f11c22a0461d8eb693b70c6c43b88ad07860f241e58f03159629744708e3d015a276a782c1ad05f53c0e43b8e8d1e0130ee16c837518753bf677e8350920301b418d887705b2240417d4f0180da0c6c16c8e3f05f606b47574eff83ba1c6277ec2390f213bde43b88ad07860f241e58efb04013a1e48d8ef683370c7443b8e8703353bee18e8e7a9df3375c72c4ef7927e396267dc87719f53bd611d83569c471f6c7114ef387960f245734ef1974a14d425c4eef8f4e265a0ccc19913fd3bb603f81389dd722b41e483cb110a22043538e8d06f214245844ee98a1a15da6f7ce8d0d52246c08f8dee9dcf04c4074414594fe1f4c540404d828a013407b4ee58296050405c4ee3829e19745734ee18db21cc437a4287850e08ea76fc1a9007607d2715ce2b00e5095e0cb825704753b762e185bd00a2026a76dc0450b1a16fa76ccb071d1a2b9a76bc2cd1079066664481989dab15443564ed3835a08ea768ce0b0d593b3e27a85769d9b11bc3854ec187860f241e58ec09d9711bc2d54ec98b1a01342df4ec19c7a2c1c57386631d813b1e23485aa9d8b24ec07b4ec3800200142c94ec192822b9c5d281730d593afe0a086a89d7b08e465b4b938ce22e4a75dc5350b793ae63388bbe9d1b198c746444b9236112c5734199833227fa48ec6311126225c48e8cf49d6f375c3534eb58f62224a759ca130fa62842758c897112a1f3458d406592362b9c753859b0b32115c227890f00ca23ea757c91b15ce3abc753859a9d5f01ac031844b921e112c47d48fd9d5a212c37a82df11f93ab636e86db11f53aae32f8e809d531edc3824199833228c2753c5850b0e23ea751c1a704a5383e1e58e0e9d2b240461b4e879c7a39ec43b81ad12023a541e583c9114e08020ccc1991d463a1a752c27516353a8e43b8a329d0f3a1c5194d8f86da363a750c581152d07f60fe87169d2311542ce42019d2205cc354419b85b20bec03680671c7a39ec45588ad0cca198c7508e9312362b9c484893f12c2243c49b817301ee1abc1ab85570ab6066c00b82b904013a861428289051a08041ab820301ee1d4449c8e9f921a005a74ec4550e9216644228b529d370a141468202920322b43318665115639ec0d682d9163e24042c28599086310c44254901920223fc49d891f01ee0a241ab4e8f9d1e226274cc0eb06a53a5e48d890f08ae168274ace7b115222ac332866307923a4e48d891f121e112c47f8b1f8b0e2c7a225c58508961662748c93f12363a365d286a69d0f263474382d91b6e194c4538e8d17c2225c747c36b06a603ac30f4e8d868e22544498637076209ac65b4e8b88aa1be2744c7d314b138b652b8e2d0ece1f4c52d4e87931a) (ReplayFast.packedGroup 6 0x3e2475b88a896d30f0c5b4863b0c7e2dac5274f8d9462237c7bc8f8b8c82355a7c4ca7d153617545cbc669151923f61e1819f1e6a2e5c47e8acb182f297446f8b0491fb23f451882d9063a0dac6128e110786305c46f8a5713aa0ea45b5818719c63dfe2b986d6982f237c1a387c116d218fc315813716d60ec413582751cde1e543c88545087e305a5b4c7c1188123f618e88fd1c2228c45b48a2891fb28c443b880107920f0c1b98f89063a0b640db874705f6019c2cb88fd1096254c4b186dd0db23dfa7c4c8df07862da45828a569f0f160c3064b978786067c5cb8acb15062dec52e4f8580ae022a5cbc19f1e6a2e5c54288df07862c145274b97863a0f0c5cb8e111f0a28c25cbc36b172d3e1646f863b11262dec3e08a56972f2e5c5184f83859a20e275bc8770b1216fc2de8eb70a6a3bca5cbc8df172d3e0633d8be89eff079c15c82029ef3237c44b425784ae0d427bbc73f13e502de03680b69ee3019c47f4f23922e3c8a0cfcc89033d3cbe07980ed00e5067e0cf89e29e3f0ab41fa4efd830e1b4277ac58113d53bc6260843d08e93a7e31385ae9c2f01b47484925924a19d20cfc19f1e3d2d6e22085410945067e0cf8f3516b628c260dc48714c52d6e4748b04833f21dc16c819f13f627e44fb8c1b13ce0f0c1b688ad16fa22ac5cc87d116b627cc3db8efc96b70db416c8c3706a20d4c0d881b916b5306e0cf89fb1e6a2e964718b059c2e19047c0499f8d0e1a0c020428980be16720cfce9f05123bd45168a311e6a3ddc517819f063a1d347ba8b7d10ee33445828c1b11560f2c5108e3f063a21dc3518e7b133e2e9429984b508aa28a260dc31d19a22df471f86a30a6e306c3378ef1063a1d3471f8a7d1c222b9c1ba8b070f3a114c67b4c1b99a2194c7978f7118362a6a7b8c65317d13cbe5f48a78960b0b645358b0514c53bc673d899e96fb21dc1e4898b8fb622aa44cc7cb16f9067e7ba86a3033e334433488991316306e0db8e9c9317263454d4899931a29e20cfc669063a0b641a38a6714d624740db8a6305f601b40cf444b8c7616ba144cef51e6a112c7978289158e3bc452f42899e5e0a247978899158a3bc452e48999e5e21dc7b88ef10e9a38fc45688a90fa21f4c3ec8a591e16295c708836b06ea39947248f79149d112e77a8f351efe194c44c844b1596262c60d8a9297d318ac67a498b8cd22634550444b94620c7416c874d10ee3cd4225898b17d23e0c582c1b71ef20bec2cb8b0510953e0e3298a8d1837177460d8f819c2e355c7b6c3a919c52fa67ba8f3493170c74329898b1c220dac5cb8a770bba306c6ab4b978c76225a4c5cf7519a229f2225c653095a1a8c334844b13152c1636d86dd1609112e617819f8cd219c4339831d1c7e1d3443b844b11561f6c0cf498b863a262c5f48a7914fa18ac5cb4be98bca18ec366856f16d6225a4c5c98b181229e24c5c5e51836262a44cc877158a2b1c44c8a91063a0fac25682d91c7e2fa45408f75156a06dc3a382fb00da165c03388fd1216258c00b8c718412081414082b897d318ec5f48f3f10ae2ad42228c711579226618e887705b20d1c3348f6d153e18ac48e8c0915022ad40db87471c220dac44c884b0f321b6c36e8cf708ae2c127bfcef5145a3ddc5184f7d8c5619ec3684f779e6a3ddc5174f7b8abe38f60148994960b0b6471e8e7b05f62c144874f7988ae1e7467b4f7790ee0b6418e874d115a22a43ec8cd114423dd451481b705f6165c033887711fa3bca7bacb630756262a5cbcb971c213db62c085891502247454f4ef59e6a3db474fcf2f1b6e3a7c77a499f922a2b9c4cf86750b062c1c7b9c4510b312d6e0a48b5a9deb3cbc43b82d9158a296c1e1836d1c7a3bd461b4ef187863bc27b8c8771c62296a797c31d062a2972144c2891d3f33e47788a1c833f247c74f819e9deb0d4c79783509de30db47254be98bba18ec765428990ee0b643518ac514b60c741e1836d17d20be41a98351173222ac1fb811f02920a247784be9958a0c7452d836d1c222ad416c82f91e56017c54085e517d1067e573895b126e38fc18e82d90b0239ec154884b18aa0b6417a8067040a03dc0cf8ef4889719a433882d91cf62c7c2254f6f8bca189c7654f6d91c628c27b5c4871ed31c4c42285bc9ecf3d747b2cf61121e3d8e3d088809ec30dec4424f5f99de39444874f5d86f23d6e3d188829eb3081c102825b05713d5e3cf880a9eab1b840ef87149e171edc3ab8f0b0f213d4e2d58f51887e143c23a4f4f8c3e3d3612c85b29e6b3cd44ff4f4b8eae2eea7a4c48709693d1635381430d5d35466a88f449e8f156c28588089e8b1c2438288190ed22b942394f438b06166223fc47f1e4d3b760b786a89247248c47c847f1db93d062378f3f8bae16aa79ec6d915853cee3188f009e73176c2d74f378506081a79ac11914653cce31885ae9e63052c02a4ef19de205d2797cb99115606b40a4828916b53cb638287090eda11ca795c31b18493ca623785b09e4f162c2de4f25855e1e8c405411999120462791c9af0f5106664278a2a8233278c08c81991462237446c8f1e9e4310dc2474f1f945a28741e18e289b6f21dc6db4f1d8f1e222c30e4e2986da38a278dc6591b713c6629d857a9e2f17ac765419b8336187278ac7af0e053c4e13587909e2323ec77941199912)) (q (ReplayFast.packedGroup 6 0xa8c3c8510da21a093c888861b09f60d8c889c163008144463c786230a96443e0848040a21b0d9c30d879493170a0c4c5510b86c60da409b826b00613f767b485bd0b861f74422858b0b1a3f72884c33106660072883c5fb220b007426e51039f2e28ca880c51f026e00c271dc58f1c7543fe43a865921fb32bc2cc845708aa3e1c4568e8d0d4e051c1478af6a1f743dc3208ce3174643e61cf8894a1ef225c44983a1174543d657a83af112d43ce2d98701061d43c62ba85e50d9931163d28c44a1df05e401850ed86ee0e1c1e68959121d43ae72886a70d5215440908b08a1d32384167883ca1cf22ac5cc9065050a2b9a872c75f0f9d438e2ba88eb0dad438618c8bdf0702429c58f884319ce41d473c826315f6437e2858f229fab3f5430f50dd8ab642aa86dc133011543662688c14a1af21e442550d585622c22847c1b9211d434e2158f26a1a304dc0958364a19f3f6c62a50cd8a3a11d2865c8750cd222a2864c5ed0115431e2f680e0a18b237466850c38a1e13fa7f6c3251fd94306094810ca17f09ac3ca50bd875a339285dc1350c9216a42d284daa17309a412950b784d20c3a85ac12d084942ce098818aa16304ac0874f8f8a523e3a857c30b061e0cc40eb50ad8ce60f1c45850ab8cbe1a9a854c8cf1125429e1c0888895f7115c2278afaa1471f8c393509d8db2427c84e90a1214542962e085330b7d42765a889972139428e72b8ae70406097c58350a183c23a6c38a509f836a42760d78afca1370994489509983620b6c17d509780da1d2284ac77510d9424e3fc8ffca0b7004c736905b096d4246441883f0de5423e7cf838719cd41ee40a86d28e931d2483d508d86fa06e417f508b890e42262c486550b79421e04b866b1d01421637890838a0a13a2840c731090e11544ed5073802641ca83fc66f115941f6211841f105e23b283bc58920ed41ee0db9037108e2d4a83cc4490db61bd283bc6690b7d41d64208598a0e7120425b5071878e2c22837c8750cd222b2836c5890caa16fa835c549119141a630e90678a961e3a832c141028622b2831c8731105418616e884aa0bb0a2c82e505f833a065417b505d85020fd282dc5270ac5416635785290ac1415e2238afc9fc711547f18c2c900f201c1fd5055873a0c3a829c87111094146159904f8aba20320d9c37d036541361be82f72097096c1fa504980ce0152823c37f02de0fda822c5db0b61410e2998712a083093c3cb503f85460f9a81ec24f07ba0da273cc37f1cf140ee33884830b7930961c08c24a073239c3b9886ca06f06dc17d50359d4e2b9a819c7a5110140c602380f4a05f0e1c7ad502d8c6216ca815c65910ea22b4814c60d077a03ac1b15027871a25ae482896a97eb23845fa43fd861a0ff41875025930a123a75fc6611d7d408e482896b0715408634a861c9ecf21cc7b3501f872e0d8280ec39106c139fe1e08e7ea03721dc1e58d4aa0330c7c61250178b06166a5dec7d9177940563ec86711161404e1fc812107e940462838c5aa01f40341fb811f18a940360918c54a01720341f886aea0131f6433188a8a00f06c47534b918ce22e42802c65518d5400e1bb8882a00306e41be82f69fff21d46dc4ffd849e1e4264ec87719393fee440884b0dd216627fcc2fb0dde16827fbc16d0d5d3fd64378bde9fe7061c2134ff18e8e06dc3794fef82c605741b24fed82e20fda7f5ce53129206ea7f4c6db0dba23e27f3c03d09493f963e9880a9fc721142ce4fe18da6219c367418d81d203940a9818c9fbf1ec43c74f1989be3c642714fdd8e2e025c72b4fdb963e06e40d88fd980de3f5e22b844f15f93f562a186229fa7056c1f04de38cbe378a7e8c7a7070622227e7c5d50b5d3f363dd87b900613f2e043830a9f930dac1874fc78ee6138a7e2c48909162ba27e1c3ad075e00c25aac89511260eb41d78b5497cb22544498705026e2f927e0c39f07423394018851d11253efe08186229f7b15d42704fbb887a12aa7dcc5750dad3ede09583669f6b0d8c13583689f6705443674fb183a21c127d7c2b30e9a20327d6c6f31f57211c17b4fa99d3e189c12c861f136a188a7d3c1570311140e28184589f4b07447d1c7bb0f720c241868fa1826600c257dc1b115f53e7e1c387a711053e6636e82db10953e5e5db886f0fa622a42998f9911563e5c0a7872b0db21e6c404891b120e26444c386f10a6610ac283848d0cbe157a7cecb071f213e6e2ea85aa9f331f4c39586d90f36202425786f09f2f0a2c5d74f9586562f3a7c9c15901493e462998f8f829e2b9a7c6c06105ba0be27c4c5af0b6204dc5c34efb8ee2006c26f4eb78dfa1bfc2904e3f88d63cfa708c5f30bca2732707c66d177d23f664488fc982f0b345fbc63d0c7200c2582c56d17ed248e163804091fb067c79a88fd146233e44728b0491fb067c79a88fd1f1a28c41e18923182d2da62388c949247237c1b583c307960b6418e8e3f1c220bdc17c81ad16d23bec03680671c1e295c4ea83a916d617cc2f0818719c614042b98a6b151a1b4c48786531245383e18e82d906d60be45b4806700da0bdc0d583c310ee1f047348eb714b227242f985e1149a29442c084871d72383c2e04eb78f82237c1d48ce311252da61b5831d05b20bdc0d68e1111be0f0c43b834716d2295c53e85d50bd2247454689d51536) (ReplayFast.packedGroup 6 0x42c2949c58110954a4617b82fb0dea048c2858912a51f1cb40dc8b5104ca0bda946c6d90e5a1bc2945c7b10f254a26319862f00614a1e18681c3001d4a1613a81da862f0c5c7c6528384ee0c3a88cc1d122314a0636886d50a2e15e293fc08306560c2a93ec65f0b02330c4378d4d0d52309c74688ad20ca0a3c77b507b95ea1e421adc3a1073e0d6c0188b1b09ea1882409c81320f549ee09591f8814b015c0524d5f82c6357a93cc00b001211e401781daa4ef16bc2d985e508e949c63178622a4d749ac5678871154949ae43788751545499687a926724e21e643db87b111222bd43df812b026a1904935926506ce289c18782510356075c8578329065e49dc93c927d24f62b2443a8a9ea4fb2a8443a8acca4f720fc57c527994ae2a6c55d8ce113a949de51387b10f6e1e6493b885315a549de41f88550de6295c54d89d5151a49d632a8c60a4d749ac50d52738f2a1e3c14e8252a4e349ac44a839d14353d5e1588f56a4df230c3c7526d8536094a935c87924d343d451292678c6a18dc7e18d56a1eb43d44495265873a355c44b9263826a0c2a930c8dd1319497e2378ecb0e061c1c6d2851f24bb09dc0185095866e239c84a525b8a82110427f525989ea00c4316925781fa187a92ac1c51b91494e36886d30bba15e287fccaf0b061f4c87f51f982b247e2928c6d110521b3a927c6d9185949360968188a4971d1422a84b4a493040c1b3524784921e42922c72d1421478e3bb91e2a48723ac8945241870a222291fc1870da948f626c84dd2477006c2fe50318c2218240a49030a47301fc02e52378eee20f291ac23904f548ce0ee9188a4630f6c664522f859a10a2916c1630da548ae051800ea453057c02e52279076153c3535191a3224896112801ca4470cec6b552218a723ba290fc09d001d48760bf8040a437099c16852198d7a06146ac883880a7014c07a521782d6375a90ac1eb0465484e2a38baaa42309d41b045c58ce622b40a585c4a41f13f427a8103021600c4588800ea41b458c500520b915a22a4304828f0a623082904c7730aea17c481c86cd06720cdc00e8fc709c210f460952078ee617c426c52058caa1a9a901ca41036e27924dec9bd13c548060af83e0a3ff189430e812b021947f60158650a3f729143cd8a40a3f3016c0864ca58e82115465251f78e5e1cac5374cbf8db232fa8fac5170ca147ce29c850d0af547c61da86250c3a04ac28d8650a3df04cc1dd51ed895647ae26f84e10a2a11e28f4c2950469479e22284dea3cb006c11b51e3803608d2896c2a10081381e4228e06a1db0e0487648fd85ca23f20cfc1f9033d192e44f912c82330b9408c46478c8e00b43254dfd8b1237f276cc86f1db143b61c490ec91fb07e447e419f913e067a896c2e5033d35463d78d508233227c08c44eb89d644b28f0c8771c61309618b8c2483670c540d94f5d90e63d825b4c7c316d138164398f5c9bdf21e46f749978e62265a21cc4391c09370e2a58dc29b9f1d446e74eef8e623bba707c8751c1d477e2ea844a8a0710b428151dd909a28ca751c2991d4546062a09180a173069485c4f9380b63e4a8edc44509b1476626f853b09c5475e3fa8790a3ab01ec02e51d3950a2b3c7558a94a3a3075438451cfa0ea22128e6c397112d472e02f830aa39300240e58cd8a38f017c2d051c5890a2b9a61ec16b1879470e32c86a680c3018417d517f931645fa8e0c319237f0e046738bdea37b002404551bb8bc6138a801c873200546e63318bbea36f021c8dac32f061946ce0e88329061146c60d181f0a35f06940eb438f92d60e3a5d4cba909b546b62f684daa35717b42d751a980be0c428d3c2510f21469641f86f0a347021c1875091870206dc84851a1801202428cfc32f0bda021c6b5519d91a22f0269ecd3d0b31466e0068478a3331b740ca86f2a32f1f7c6ca828b2311409e2859026a32b002c045519382e22f328c8cfc71f7613828c7c25f04ca0fea8c6c5090d5d462e12e82b69dab198c76a51898db21c528c3c79f121d46163d8889aa30708dc11a81a303b5460622084a4a2ff1f6c4064c7d8bd231f28bec58922f719a46144d9b88d2366a8bcc8ad22ef052c2df51758fa245ce1de8d94a2e30e1444250d5855a43528b7c7030e1208843c1516d8c12220427287990f1d45ae7fd845aa2d3439c1fb4f5b87063d6a8b3c0970ce616fa75dc5371d7545960e5830e97df11145f7516390e60dc444151618a5214dc404515f89fa18728aec74516a5456e40386aca2b305a4354515784be0fd28aac8cf112d454e3cc880511360dac1fa4c418f6231028a8c10b06cd453e1bb82f8a29b07dc116514b80f618028a4c11f1c7b38f42b051478e6a31228a2c10b0c453c1616d8f04a28740ec3ec8841115145062228702a27f11145f78880a27b039c0748057015544ee04385aea2731bd489bc84705f544d62708fbb09c544ce25584410f1d44c601c912f92ae0792896c7b908ce1e3c2a48442a2570dc450d5129859e20d2872c75921c9449e1ce8360a24b04d460a800b0119448e1288794a2370c34184813322354486184911f87320e6c018511d861a0c2438287070266147488dc279006144667d28704a22f197c45485bd0a6a123a588c78704ee2c446815115849e1ff43c8510da21a187430f84fb02120104888c24f06c2)))) (q (q (ReplayFast.packedGroup 6 0x4fb42d48461280e505c9449401007a00ec0af815b28123a0c38d87fe9b0f091c6c38040a82f1dcc3ae8858a8273cd450d540796824fac9f684610b52133428d8ef128260f6c1ec8b0b280d50564398c80a8274a24a05c8c328155046a088a49155e297c5658a1713ba0db47f65411a81e28fc51a89c7148e28041c08feca81f21cc442940d86ee0dc4501540b9d0649bc9c986192402502602e800ea80f35bc020540590e6286aa01ca411706295a9f5c51b27d54ffe42a8b4127fe058c30a939107d14ffe5a0851b1de24ffc26885d302be50069c983e8a7ff146c23d8f510c66168c9fc53fd969a0c2a986c2a326194fae7a893eb08e94fee4738f82a7f3174c8fc8624a7ef00fc1f453ed98260ed49f5c00b26c34d8431253e9950a316c54a53618256056c0864b41a6c24fa49f59393168211a49ce93ed27eb4f5c00753f3918a4b7c9f2c24911861e425a0d3eb27264fa49b093e502c64f5c5a093f188c6003a5a0d3e527a62d029f7d11f061d4fae9f5939d27d24f949c993d726c24fbc230800ea7df3d445a053ed9666003a9f1cb3327c54fae9f483b5168218841af8794a7d34e4c9b093e527cf058c6e18040a7cb4e4c9cd8d899b1201029ecd3d327b211ca9f1d15f001d4f865798040a7bf187430f8f5127524e0a9eec2f914014f6e5258a1905b20be29ecc02f24e54f5e020854322894f565a68c788197032c11653d38a1e10fc23953d194861f4c52253cf948e2b343258a14a79b2924567864b142d4f2e51d864b14114f2603e805ca78f0b641b68352a78b3cd452553c3807e0f829e0c8f110721dea9dfd20314014ef62438bb4a777020400753b98d6a1adc41c53b7887a128a9dad3b11072219c47853b3865e0c2a9d8c4cd0a2a15da9d7c1d904f52b7e56f8a2ea75b238441c53ab825247e29d4c05927114e9e02d8f93271203a29d2c4cd0a2a11ea9d1c4c1087a11da9d0ca570702283a9cfc1c704f5171e2e384a2a73b058c9cd424b849606a29b0d361272601040b1939300824e6e0ad861ea73336bc43b8a48a72f22b445593670fa64da29caca47147240644e3539385460a6c3c84b4196821e3a9c8c2a30f1d4e3e4758838a71b058c0ad8620a7174e1c79a8a4b1482290c7cb8a44a713049c0865361807a4d8401f8af307d14e1e79a8a48a70b070c0d4538389a216ba9c0c6f114814dfe4fa8a4314b238a45084d8f948a296c5098aab1b1e27629bec58114454dee540858115214de65b5889aa6ef28ec2c08a38a6eb10242028838a6e70cac7e5537185a223c441c527d87de49f29b7c33125994db61988308a6d72b3c54a865f155d4d769ae8a8ca6d32aa432f8a8ea6cf2b24548865f15554d960fa81a8a6c72a5c62d8a86a6c313ec891535f9136224c1cb88f2a6bb197c553535b86120c3c197808ca6b3143c8915357874200c29aac51508e54d4e3488040a6a300c49a7c4f51b894d363c887b31ab2492688f9248a6970a7c1f3534982b2016c055534791d648fa9a2c72d23114d0e0e8832906213dfe4758f7ea683145428d86d6a67f1e6c379533d859e1d7c11a533b875a1f2444a53398b664cde02f82f8a66b18c4999c7b711254cc641c88330522099c3b582d0a65f117c26e932d8a1a110a971c031169a4b8a995c1c324294ca628d8b4c97f715d45fd532785c2212a992c1c516912fbe4048bef09694c8e2ed931d010e16bc28d8ce51f864c860e68310a63f028402052178bb644ea1e8c97507a138ce90b83f881db03b47194e4b8646392a98ec08720894c6e1da84dca633233496b5317805226c43d653158bae497a989c93501e92d965b2889707562262045c5b11b4a022a359c6b70d6616aa988c2c304594c3e6c789d689431284007530d852a20e25e8c89317a23de25a0c54b02c62d02985c7f926131fdc0205307907620cc13982d0a60b253448947eb8fd62354464530389fa49ca980c26f06114bfe1b88a50a5fb1d344fa52fb826a023216ac235046609bc16a52f9806211c42d552f799b2023401581d6a5eb0c9c0098204a5e709bc169453b8a76128a978c5e917ee16ba977c1d322361c22976c4990ba549663409258a5d70b1441b52e985260b4a972c51f11ba4b94212813100624b9e1368360a5cb147c139803121a20a443d882d28b8316042e052e381060c2a1f7c65f10de22141f78baca5c320bc411827aa5bf187c30e8103161d4b761cf8d54a2ab18ec8aa52db938a4b661928a1c9f4f1b5c7d386cca5af307c5e890bd912a42f444952d58e9a2022969c1c50e0d4b4631e8d58a59f2a443e98a8ea59b070c18452cb912e2f4444952c783961c227b2c87916fa4b1c7b292c98fb219b44544f658796381443c8f64a58f2df47028879115a2e643378f6592363d92962c7fd00814b0e1268040a58318ec85452bf91a2334295ec3c306a14aee1288368a57320b436852b786ce056c08752b5872a0e4c01852b3962e226a958c89711260e8444c52ad919a4ab460f839f19c94abe128800ea55b233487b52ab861231dc18750fb91be43ea954c8ab173230828abc26522ad412e130904aa54f043c018815b073e09141b052a58a960102951c7e725431fa4020529f8fce010294ec6051b46221294dc07b23554a6694c89f30e762aca94cc72d0e8e27d294bcab90e8e27ea94ac265204542c61b3836102b6) (q (ReplayFast.packedGroup 6 0x502aa4cd46f1d06003c9ea949784d21e42a3dc51b169a304c94482cd067e0b5ca3d8819084a108419590b2a8f7304c9448e8328f613eca4ad4770f21524e0549408a8f7377c6e05473a76a517c222947b033613d41da8f511fce13443ae9473103a1e34a48946f291e16baa48c17f21c5523e0448081169a00c49cf800ea8e751ec0cd8f510eba134427a8fe7076a517c22294850c3e16bc340947328dd51eea3d8fe70eee00b4017850f28a652363118db5001249caa44c37713fd521e02b800ea8f316bca3884fb28f250a69618790a76b517c22293b50a36304c2d49289067e11d47f384cd0eba50a401d9487291218643c6946f291a003c02e89b9013a0d12a46c1c726c95226a44800f020e1894a45c16100b952261238794a90f23c4a40cd9d107150a647892a31072099c1609428a76b517ca408fe70eee00b4017850f08ee514c3119471033636d400492a30f26094c2d7803f058a4ee49da548581fa041ca335481a8be51b43ae84c109a251ec0cd83b50b5e5204a41c69110b1520630f812723f2502aa3dd2a328da1344a3f846b0b5e51c427d947aa8ff0ed43c7547d9e6a29245258daf1151312e5308a5114aa4e64625546f9e6a51baa3dc791258651e6a3a947784860102a3ad461006151ce044808128cf519c01854718c3a5164311546d9ea21e043f1878ea8bf517c518851b10a61f9460992891fce16a4222879104d209ac1879471145d517e3f282d715e6517c266946d11aa232441c8695124551c66f489bd28df29044f293bf1dc2290aa36d45f0eee133426887e50f1e1e4427a83b50b5e51a445b946b90720a4490d54698c3e2b4402c94679d06003aa32d3bb0b5d518e9d4830ea8c301fc007545f8fca3d443c7545d952a2b046148a729997332c4ff545b836e278aa2cc15d27512b7e56f89fea8af134426686cca8ab29041e18a56a8a73d4423a94518a361872a27ca490786297aa26c1b7142d51263188c12a8870b1c41c433f8c4e304a16bc33f254a0b5a5a0c32d06150b5e16b833f1682146ca2394430dfe1d547969289109a50aaa21cb410a360b5ca23833f1de211e423a9289099a1d84a21942a97932f2400754478ece1dcc23a42d7867e4a9416b544585360a5413d52a5887e1e549c98ae506be18940b192a4a88309243ca4d878a9a010216bc33f1682146c16b92892882361c7f394450eb250aaa22cb4105ae510428d8d871fce0cfc23a876528564a229f3c86f1461323655d8ac9191a2b3a7f3c76b0eee11d26c3cd8716820b5c944833f27ce11bc7f38782a7cf2d0419f82d72512361c3be8fe784921c6c3c84d8796820b5c944833f1b0e1bfc7f38393059a4f9a7f3cb4105ae18c46c3875308de189ca2090d911e2511442c94471fce0f9aa22c03f27624c326c3cb4105ae4a242d4833f0a3651241e983d507260b34a2282491b0e4ebaa25cf930ba551265a0851b08ea1d742668ef128820b5c318862721b223c49868859288f0f9c0af81630ba551169f78269038e50faa20cb4105ae189c19f851b07ba0f7ca22846f288e1d643b5857f10aa129ca20544785ae5114237944710a61e0aa23cb4105ae0cfca189288a88b2d0419f851b1de211d4266944387be0f74a20c0411adf1a4c3fd8d6ea87f0d9ca19c10b001d50a6a148792a8630924591c7e50f210b5e5a090d9067e304c60a84c10eae1da416b8b22a8574e4c12487910f2a13ec3ff53e5a246003a591d393286a2c8c27d879506be1892591d39310b2174c0af8040918f2c6c1cf8eb085af2d046098c150ed21dc437f833f0a360b5c31693e500610b5e1ee83d705ae231c5918b1b06b64f9e124827a96470f7c1ee8651020650aa19fcb410a362c8c37f9393067e4f9ca18876f1e5a189c2d483e307fa504a9f3c00d27ce4d82a18cb41067e4e4ca1886272866058c1f454319682436419f8b232726305426087570ed250d4a18543d98b650ee9e58a96a86b18543c7854b0ffd43662d190d8a8670cfc59193930dfe2d041de943308de16a42d1863107c64fdc1f4815f07fa504c3ac876b094a174ca1a94391492292c6d79396a87332245185437998628eaa1aca1927324e5aa19cc1521b213043ab943187d2057ca05c5d310b10cfe5a088c7109a0cfa463c615118e1e3a19fcb41088a215419f86270c56502c1ed942f94624ffca0e94259706293aa05d393285e0f8219fcb4126c22c8c9c9942508de16a42d186312512502c429833f282250be93784fb246150461de83e1240250440aa80e10456038a19fd393077a1e0c01087e50f1e1e4427d8267276220e446a9411067e4804072540b96824d84a1292890b522c8c237851b10a650bc3c19401281550be59186ff0fca1e44a13c26b061d509642a8b230dfe2d0428d8c150ee21da4a1293930a36509c1ed93910ca250b6095942b8c4a50a627d8040a84f0ef4222941d147227ac5408a4f1c52281aa12c8b9280e499c3285361801613f49b0542391ba3022795c9fd14323cac4ef542194c629ec6358a80a83f18b4018541d98b6288aa0dcb8314a1506654285811529505e33d8651280f04d409b830ea7ef00f49fb5401969a4d0a9ffca3926ee1662203c40708121b529f6c1a9001d4fae51c8a870c96281a9c8c8d1181148fe46b923e96472d049f586152722058c1f4816316454fae9ff8b4127d6) (ReplayFast.packedGroup 6 0x4f44a3e551386120c3c1a2808300f200c4020824329dd016e23694f70982134437f861f0ba6016ca785457819623bca2b95118cf62162833c4fb20cd543e51f865f14753a267448a5aaa1b52e49d4550b8062090c15e827aa93f23bc30f86d3024a527aa84c0cb2a0f0daca7d8a30aa0b534c5618a971ed629d29d5c67b0baa4eaa646d3d308e64f643c78795053a00b40048c8d007a1ffaa81c6e11f89540633d93aaa9ff36bca7c54fda5e20d12a7dcdaf110953e66dc8a32a757187c9d585d2a9ef00f4a5c86910c3d53d6a7986812972187aa79c4fb0cfa1872a78d4ef2586003aa77c791225a4fb2a76d36327324e5ca7583c3149228fc1f78a3aa9d7293c62d8a508197032c44988b70196226c449861f0c3a04a4287803104d622d483d54e9946e28fc6538a42a9cf28145068ca7142151a600f83410459473ea6f8a2ca043203412f8808850f0d541438352842703f401840cb81961a543c291cf10a600ec01e86ff088a1ca4810861f0a1e03f40a88107290a00c400787d10f1a215445a81a926ca0774109877104f615e41b586d328d253965638aaf15822a546538a72a8d351a451b8a431476121c38c540fa81e286aa60ca0918b6281a8e7c6952042187c28787e52909032e3c291cf08e2032c33f861f15e65304a71c041020236a6a56803098cf0e0451a42298fca2322065c785239e11bc23886ff05ae2bcca71885310aa32143c18c67045201043fe94ad294a0b0c3c880310b5e36a408080ca84530b5c3c286ff239e11bca718855190a214c3c18c6715e602ac114861f118252fa114d3a9021a16bc094812504521802633caf311ea530402087fd295a52943c888c91d4616bc4bb861b0197180463380cb00b9537e50f8a2714461574a6f54e3a39e2bcc9d887850dfe1f94a14879129c6187c45b883926620b341638252a9c71f94a148e85298a372a6b2c1291ac908a619a80df0452107aa70ca1f185228aaa6fca1f1e9228aa9eeca7f14ee30a453151cf8f0a0b5c222885515e64f6c2368c8527ba194c45b88c10c3650a43c8800f008252b41488031285e42d402e8093239e53765428e81152942d609990b4a39f36f40c0842506d6473c51054db80fa2d3a9eecaf327b611b430f93dd116a5326a148e8529915366036859ca91b286ca34c87311094f7657982d7258a2322642cc850c394f6e9e993b5853a0102982c421084a0cd468950b7a72a28027d9d30503751e163c29449276a42dc0cd84f51ea2226c5b584d1099a224c9ed88f30d023ecc30f53db8f0a512485b819b076a3d442688f33112613d434a88b528d142de3c29449276a523485b94db1136224c9ef836b0d6e194c33e8e9f00be51c409984f51ea200c47e184d504e209d413594d90efa41ec3e8912d045a0c4c9ed88a9108621dc9ee54d98f0a5124a6d948d27be224c35b8e9f28e213d433e94d8a9b7523485b878528920ed430e8653174a51caa51cdb7146552363c29449276a528c3bd84d1291a226c2358f3311264f7c9bc8fc3026623cc1d888bb298709ac83d548da8920ed4a46861ca2b705c48ad54a38f0a51246b894a327be215c429869e9e7b0d144dc4c8d821a4b0c2a586208f0b3cf419f87850d02514c30f84d1099a3eca3c2d3b51e7a42dc39494c30f0a194c2228c8ca94b0a7427a94290f22090ca3a429d8f1e0a743ca47859e7a530c33e93b5067e528ca52878509a211aca6cc04129af1fe4a148791048651d42d754c39e7a0cfc30e93df0769529e18f89c4a16f0cfc33f94530c3a187c26884cd076a1b3c0a893de9e7b4ed42228729216e5294a5386532986323679e8c8d29ab28ac3e98a2c9e7b534c646cabb1e7a3232a69d3991151534612194c7001d533e3c9803f04a5530e9da90b7294a1deca5384c1099a35bca46869529864a24a66c6150082532e3fe8ddea9874ed485b94a50ef6134426084cd1ade529c34a948d08d616bca6194c9a98a00c2a63c1e903515316a568040a98701fca60c0410ffa52fea14800ea91b304c23c83b5005a00bca4654bd838206a2a5dca4919f62b3aa5cc03b0ffe5212a5bc61d09f616bc9ef9469296b00ec3ff54a7a76a42dc8f884450e52529c2d49289296a46968d28a30a96b073418794b386d628c4a58c889110a21cc8fd51a5a95e3664520879b234a3202a57ca451912284aa56c7fd2957090c3c854a9820e003aa53c61f0c3a42dca5293b50ef613448f8846b088a1ca42d7946915a201643e8878d001e07040d481dd042609ec1b594a7156e462455f54a7a94e2ae49a28ac0a94f529c51493450f362af2a53c883107e21cc9c054a58eca35c4a518f5108ea514c3c792710ff2057402050b7a76a11143be94a3294e16a494488530efa1ca4a52871b0f2209ac85b54a7a76a1e143be84d1294611ac222872910a652942d7808101121c6ca3354a5a79a3cd48fd8a41277e1be2a51cd71182611e41da802f0f2a066c9619272a9430734184549f91de1b4c0a88188a93b28a4a4dcf97145952667cb8a5aa8ff400c506545f8616088418753b5a76a5124626945f0eee11dca298b7b28f7194ca39ca3328df36dc50d545fa8da4ed4a248c4d1d6a226c40c88df28fe11aca05cfc328254ed616b844528be4ed4a39851b21b2304c944833f1de211d47f382cd0eba51bc5a6947b293220642128c0302ae))) (q (q (ReplayFast.packedGroup 6 0x13ec2bc886310a2217443285af22760c24044950d076e3e9c30f826b1b661e42646c05b0eda1d543b38cff182a323267fc84d00b51e1655989f514b226ac50841fd90e653a2062c30f06120ccc046405b8f0a1bfc02d80c50c6230543b8876903fa18aca09862b0c62146c2228b55276223ca0fec05b018a111442a8631019503160fe8785018a1d4c02d8757182a189c2d487590a361bfc67f8b4f1e6a4f1451b8a3f148a31ac32f8857147533fe3a987592982189c3ac885719fe36bc63192aa83fb214c062c1fd00b6146c3c286ff018a1da43b58c150b52189c83e8b4f282541f683e90d99e6a50f4524507daa0e0c3a67fca49159e2a5452f8aaf196f21dc71a40c583fa016c86c851b0f0a1bfc16b84450e52031460a87830c6616a4944862703f209544768cb7282e0fac164907d06d653ec5248acf15822b1c5578a730fa631ac2ae86630cca20345be8cfea0fb41f421083350316373401e8c03094a174aa0bd417287a29245678ac1158e297ca5dc7d31939505e5199399061e09ac3c88c630fa252ea65bccb7280253946d78885295e539c51d9439141132dea728cb713770c3ca1e40c5a1b2146c37f8445098211bc3b889bb018a5474a0b8b4d2a32174c09a805706120304046551da79a286c644951ba8ae2862a8cc51b169d031626684c121b2146c47794c1282e03142e9813500ae194404680bd0da953069e6943d9b5e2214a068a4b140250767fa8a34818b133426090d90a36505c2e99407061a19441a280c50da926ee9f489bb27fe2e0ca7593b1969e017c2d08a20937750f49f541fd945e0b5c02d8785283a53042378855251216a437f84450e5226ec3b581fd0fca4ec2a8ac17b06854ec646a8f83119214f49d841fd946232dc18794e9107e21cc51b89e51486280451a8a3b090e47040fe84b6a9d32214a068a0117be28d24ddc2d700b61e14a0e94c108de21542d4851b0dfe1114394878313765004a7294af2a2a539c51d8c891411539ea73837729d15456a8088851112200c4398a3714863d2451d4cb786d609ac65b9500937723d4944951529ca5464460c8c11375546646487d1061e5404a8bd40d18ce2802a8ac36b04d61e5430a88c90fa228c4a80c885107e21cc51b8a4317b228eaa60c51b0dfe1114328885527fe4fa464494072981507602d88550c4e4dfe22280ca9adb29145c18a5a81975074510405b945e4dfc3c287590ea6032c02d8893113635b4a8088f326f2143c38d878eaa03226c1b5889311c654042388fc31466544ea3c8a1b0c96280c4f083c31c9554069e9878f0fa228cc9d5ccfb14354dfe3c280cb00b6224c44d8d6d26fe1dac64684711126226c5b588f31b0612949d58858a81721dc8f08e8911514dfe449889b1ada1e0c46f8db10a1e502a6b6c36b088a134426084cd08de1d5c3b8846d0ed23f0c5b588f32a024f3c9f58d6d28f2544c3e993ed26fd544ea898c5b1475544e3259509993a280a6b6cdeb27d6292c5648ac313fa2a5c7508a1914c238a42ce8cc505660f041df8067035a0fec7e281671ada16f2a82ca3707862932a6bc5e92275529633d861ca8fb0c34208830ea8f329143258a12a7db290c1e18a58a54305840ac86209d433a845435069a9aa22a202dc0cb0f0a1bfc16b805b20d211c46c193ed28fa4a843c89429294a187ca6b8d830d3e4a843c885c928f1535e47594d6a8fb4fb43c290691b06032c02d86ff28fa4ec4a8453ed8f0a41a423880cb00b61d4c3b587690dfe4fb4a4294830c3d4fb601d81f503361ca43e8878d27da187c32986912a094fb608393ecaa134a84a78c8f127b5535ea6b8f8304d60b3435ec6bd0849535e1299475058e4ee42d7547d9b064a84a3e54a59d0a51dc6e5547d9b0650a43c88041001e529414882430b5e4ee46e594378202187a9edd3310f21312e6258c9d149250dc51f53d98d02187ca4281511032206c36950698f0a016c3b493d327b21e3c3ca87e703364b0a02dc0cb0f0a1bfca84805b0eae1d646b8906908e215e49ed947d29ae215c38d869f285253c430f55118ff20102a6bcd710af24f6c38d942929e2187c02094d729da529435c8139006153c6742803129da0102a5cd3d5001d51f63c286ff0196542402d87591ae20b5c3ab906908e215e49ed94b911da1c6c01d948528f952e6340861f0e365212a2bc64b13fd4f6e95593cd2826515c32994fea0d34f4c0cd93da80b7032ca8487850dfe0b5c02d8783191a11c46c194b920d253c4476907d10b2544430f85c90b5e04b40188dcd05920cd42105511a7523ce4689507da0fa089c21254f19b0652e483494f129ef544430f54f1a752500451894fb2912286aa5cd069297253dca78869eaa1702142d754f1a9e2172402085af053a01fca5280310f1a0a5c13d54f7a0d2187ca7880410202542aa5cd4f30af25444a2b549f80620214978545791de527c2f486cca0d353dc42c405b80b6360e27d906880b70b5c3c286ff019654243b88d8328ae23b423694b900b61a7c2e794f100820a7430d805d29da00c4a6d8077025a0d0c83e54ed84860afc13d54b9807a00eca5c87ff28fb368421281570c3d515e065951129e6016e3c280cb00b621626c1c78508de032c222945729da51f427d8d82a8fb032c3c2846d088a11bc3b8945729da53dca8486ff00b6194ca8993c51e6a) (ReplayFast.packedGroup 6 0x1114a17481da1c2323421f87550c4a002c9fa812b021a00f498090e1191a10fc3aa862500164fd4095810d02a2176428d86510062118c37f82d7088a35445728b011036207413586d5084a50bc28d812b0ca2178489289bb14614ffe540937b0b314fe688f80c4a1c34fd428d82d721c200c40818b36a76b13f400750e1a7ea0b5c77850d9a88200c27f3ca9314ee28248708a508bb31764426875527ea3f9c31990d900b6002c21f8625021a00f498050d9a7ea0b5c8c94fe78bb21d9c3b98f510eaa18949fa851b0eea511c3138631251216a416b8ae516020a74a2087e7103a09ac134804102a254f418790d88bb34fd428d82d72a7217643bd8461276917662ec8fe727d31f9457253b580b64ffc94445d9a7ea0b5c2ec95390ef611849f44ef1a76a51022ecd3f5251218cc2d187550a361764a9c8ef11fce10fca2093f8a7ff510430c910a8bb34fd43188627251217647f3843f15ca51043e893fe9fcf4fd416b93e88bb34fd4a9c862725121d5416b85d9087e11843128781059a2c046d8826b26091766a9c93f52512146c16b805b0bb23f9c95a82491a3607649c55539a7ea0b5ca9ac46927d3016c8c9d19325121e549dac6191f694e2e16692b504f5464e12492888eab4fa4428875498974ad41b24763946e28e46328a428eab4fd43aa86950d2618549da4761a5121a5434994cc8eab54d49f493f50a361d8c31586310d361d543b04763aa6a4fa49fa851b0eaa4e2c34d87630ec311ec3b094348ec74e2c9fa92892a7211849f4953b0ec600842d485a32a6a194c16b8ae51602419c3e8824904d6099c34f816102ae0384a9e8c4b15922ac453a8a612326277aa9ec42510d2107aa9dd38b27ea4a24a9a8db32a7554e69fa861705ae54e2a9dd3f50c2a2b943c9824900b54e2e9fa8615053a54823aad53527d24fd430a8755271636cc3c755399f6a016a9c5d3e90eaa54d49fa8615271554d69f4884d10a24fd49f487670a361dcc23d86270c624a24a23861505ae2b9458090671b621f4440e824904d61a7c0ab94d3884a4ffe6258a328283050487553e9aa6a4fd430a844515ca2c04833829d0fa24d4c020869529a64fa4329844526c64ffc43b88a8aa6f36c444a53e98d2a194c1248b1b26c64fa4a7fc86f1151534ea9a93f50c2a0a7483380410d2a055ca908b010ca60b5c9448631049209ac13394d311da109451993991b71534ea9a93f50c2a0a7483380410d2a18c4580928904ce09ac124815715ca1f4432982d71b621094a7f94d3159d54d69fa82d700b6146ca99c617221554c62f392b8a6a71a349a9552f9476400c50455218cfa5482a96c391065a54a61b082910841518e1638424a1834304a3152b9a5721b3aa77c2c3083e085c152548b940e06dc4f54b159136119458a53f5a7ea10fc6c1c19b1b064ed29fac05b05ae53bc9fa82d700b653bca45951f05ae016ca9494eea917448c30d92ba9b6b36d430d92bb06d2092412780310266003ca4593d6aa574c04a94c61b06c54fd66da850f0c364aec6da861b06d24fd41248161001e00c4099805ca7eb36d430d8369049e4fd26dacdb50c45549e34a810b207a4f5aa77c05b05ae187430f92df09f609241b0824902122ccc13a94eeaa4b07a415254438fe62354a2153598eba4d62a91c39f113554863408040aa3f4514007421184220a92a26d44d13f535ee4758d7a99ff538451145d980b60b5c2ec8cff0a3616a49448d1fa23e347c9f7546d87224dca67fc5d900b633fc26885a728da3d4483e551d8fa222a2a36c6ff08e24fba9acc75f28d933fe2ec85af0102003c02d85d905ae16bc0449359223e355401845d980b60b5c67f8c130bb23052a8cd093008154368cb8b08a9cf042434086208497092c02054cf8fca4d429c5c67d26031e3c14e87fe99ff016c16b8cff20fb45149f24db586ba1e522ecc6ff08da447c2ec4cff8a1e0ed488f86ff0bb30d841b193ef04922b4202dc05b19fe32342ec94491126226c46d88dd1b6a337423a8779282536d602d85d9191a5124449886711363f0c2878db528e23cca6dac5d9191a512402d889b1f86143c67f950d08ed176602d884f2602016c83e8c8d19fe4e2c3b994471ea200b4017851b282e176430e8623033636d434f8009007e1f9ca73469b807e1a6a9c5d30100b641f46468cff27163d4423a802d005e146ca0b85d90c3a188c0cd8db31b6a1a7c00494cea9cf094c3c95417a8e216ba9c5c05b0ef233fc9808c8d2716016c83e94170b524a24a5bc86529ce09d41855417a0fa11ac02d84d10b5e022401880812602323467f94b710a2003c6d98e82a603016c83e85e71d3e323419f93010ee6505a980c05b20fa179c74f8c8d067e4c04a0bcf5128e14c0602d8cff0ef2505c83e846b00b6179c74f82d7011200c4a8c832d169a23a49808420aa33016c83e85e71d3e0224646833f2276133442e8fa6aa1b1d843b98c7ea0fb016c64684770ec21dcc6098cff076a31fa646c05b20fa323442e93349c5328b44f18e29143941f602d86ff19fe323483e85a929ce1d9c313876f13fe53049e254e790ca0c32a60c64b143541f683e805b0ede1d9c67f941793fe286c3258a32a0fb3234238805b0dfe41f419693b1969a0c2283ec05b0eaa1d9c67f907d18ff0a746c18c7ea0fb016c67f86ff0ece1d543b68c8d08e2)) (q (ReplayFast.packedGroup 6 0x173cab98acd1812238c3db8db50e1253dc9e281cf038a2c6c93984f526f12b367528acd0b9e55cc53087b71b6a1c2452581ab29ee30dc50c5513810216caa7bd5832b093a962e795731d4a55b43db870929ee2afc5628a470fa655e40e281cf24e62c6c27a93792a2555e65239579174a561c79a5579948e544e64e8a5ca9ef55cc2e787b70e123a94ab69513038a073c9398b1b09ea3c04449937911e613d40188129163653daa89d5730b9e1edc3848ea52ada544cabc9587874e56160e98b1b1e0155e65d29412aa271edcabc836b2a26560e13a87b703963f0c27a9272ab03074cabfcb1b113555f651c957b993a293aa84d509140155e644d8eb10c5623caabbca2d13c6392c50e556d8b9e1edc6da4ea58b9e55cc3e08db51d4a1c240e981cb163649cc78084f51f853a962e795730f821c24a6f88931d4a3ac22e7c5cf1465554633d85dd0ba53e963cc87a30f421c2458381c5039e045c58792729e4b13f4aaa915f0c4a04ac7e64ae38bda2b8a47ec1d11f4a1c222e7c8fd2ada173cab987292aa21dc47928a1a9f471bf47d14f25a73228c4a6a88ab1152278c5168a2b07923c947aa8cbd145628b43cc87a12aaa1c240e981cb24e6003c27a80430062045c4898f9d11fe55d636f8712aaa323f42e795730f0628c40e8870925eb1e6465e48fd91fa28c467ccc8913fd23f6ab68a1a8b9f28cc517957311fa1ebc38481d32ada072c3b4876b0e5221644f18a2b24e613d427e81ab1436173c67c8a1e9d5f0224aa84cf9a4e613d401884fd03564e6451888ab115a2e643ef86531d0a003caae861f00fa507c02e94fb013e0de44e28a21144e4bd480d81df1d5d173e0189399146233e41e483cb169a287c007810100fa0c2c02e832b0b96173c4e28da50c3e2884a0f92f529f6289c0ef83791d1a3aba2b1c907132a158a75ec3511d7a22aa47ed56d0f5e1dacab988fc9e6f0c7419389c29833078479b48fda732286c60c88ab13c623f44ff4c198fa230622b1c4b70972141c2b155738df61762ab6d56d1b6955c695a956faad6188aab6c7992ad155ae3c58366aad328cc65e8a30aacf4f9c83455658fa628aa2e4c6170b9216aaab1c39325cd5586210842503020d0aaafc08306895576944861eaab716045105559a7ae2ccaaabc7f3058e0a92a95c7f1107141f62b388389b6b016c6da870923fa231ca6f95551de22c6c78083a1006213d483e4ef184ea50ac7788f00a9bf1dac40c89990f21231e4638892a3fb2f1c0e98b1aa1a3447c1b14db5a3fa43448338db52726444a6dad067260213f430a84f51b6a54aa868c05b23fa1c24aaa94df27ca555c27a84fb04a207243c892df00621ffc9c990d0a9bf042caa58b330c4a50ac9c984f509f600c4a6f8040aaaf016c007955589fa110c3c785492601554e8918251035213ec3c882a10ffd554694485b2aa9f1254221554d8c3e187408184f10061552e0858b331f6a0d8c3129289283e04dcaa4c5110ca1551ea0f9482aa87016c38454838da6135c36851fda3fa28ca3aac9990eaa07528fed1fd2906550aaa2c10307360d8aa9fc32b25c5537e0af953ea3fb1da402d91fd0e12074ca6f5543a9e25506a9a8040a9bf537c518553f826a0172a9ec581192d54ee3e88e82a9e31fa47fe54dfa5be507ca9a886f110a0dac8888041021218941b1836709ea0f543c6857729e1507e314941ea3fb1dac02d91fd29bd54e62f09346a3fb54d438489990f221f443f491fd077a3654518553787aa01028fec999221e47f2a6fc76b00b6537c3848a312a6a26643c887950fa21fa427a8d95077a0104084861f06ca312c6c65211a4220752a6fd4df146154d627d87e70f1d537e38489990f221e543e885450fd236541de804102121d5492c4141a512221435482550281534e1e99462a88f189c2d553ff870e22129fac5ab0b66021c30053a583a64fba9bfcfb525114d6648d8961057147f630f836504ea4a220d6c1ad05b6077c0d05193805e47f2892cf830061436613a83ba903b15b4203475584ea0d9202dc5d9109e1764429805a85af2d3413d40cb80820424312405b8bb24fd402d86310195016e2ec875527ea146c16b881d21b2016c005843f0c4a04ac086803102a2215c5728b0126b21f44135826726fe189c47694d2a1b34fd416b9193103a4fd428d90d8903b4fd416b953510394386a209288903b1764065c44510ae032a2ecc5d9103a4fd428d847921c22c6c8928ae5160209ac59351258bb220741da93f50a3611e43aa90e10c4a18dc0059125021a00f498085d9103a0ed49fa851b08f2438458d8b0104d654da892c5d9103a0ed49fa90e128822c6a870c5d9103a4fd428d8479001611ec26893a5076a1d5422291f10c4a18b4892885521c204340a886d511ae50ba892d3f50a36176440e84790eaa47c431683b50c4a002c23d84d1274a4384086803d02a21b546d89300a1c34fd428d85d9103a43661da875523e218b486c4d5190c621749404c8d8256189240ed0e1191a118c2ec93f5088a1ca440e862b1aa221549f494df27fd35468708c8d00164fd440e8637087e1d54312810d007a4c042ec93f5103a438464686ff16363544580826b112926ee67c8a32903b4384646843f001617643aa93f50a360b5c312812b021a00c43288151103a2154580826b04ce26ec46b84249377) (ReplayFast.packedGroup 6 0x1aae4f18e11036a173c3c084ad10021ca43558a8514f621bc9778cef1dde566c5df95a8ab472efc72488aca6e33d7472446aba7ce1aaa581c44f16054d3e41684da8d5706d445487d10d5600b49a75061801e2bde02c830e8d571ca42e78781095a06d470886ab15ee1b6445487df0fba22b4ad18a31115a0ef49778eef20c2568450695dd147e3d847244af78db222a43ef87dd115a568c52f8a5525de4184ad046ab9c2206d42e78781095a2004394959b15ee2a1453d886f2b964bbc5df88ad078e2b9c48d89910d552bdeacd86d9064612b44009371108221bc51392911dba379cacf83c711461c4c353852715ed567e8f088b12b3a1f74ad3537187d623c440088a92b3e1f4401787b309ea15c49b888392a3b0a443c94e118db206d42e787810aea5734a8e831306460c741938e112bb619ec340867d2bca5762708ca4f140e273470888eb169a061c8718429059a507aaecd5d911d615d445488ad0fa20ef489281851246109aaecca51008216045c9827d1d02212c456814b2bb1576e518886f0aea573445487d12b822872aecc91f009e24c404d551d8b9e1e042ba95cd036a12b4394951d0cf61a0433e95d92bca576c51051259ab24492aeecb4d2bba2bbaaf2d39910de297c02088eb256a578e3f482c707a6486421255dbab361b644548bbf115a1f441de95a314a2010447582c72432109454a9061169a2822aecc80114424f9cacfc3eb0db222b4aec8eef2b3d54762e787810aea57340da95db2bc62a14527886f2a3a5702af1d3e70e52566c36c85752b9a22a45df88ad0fa2570452f95e32b462942af1c8ad077a2efc39485752b9a12b42db90611b72280caf0d11f2bbf0d8caeec36102065652aedca2107d61ca436c85752b9a2004aed8eef2b3e5672aedc7290aea573440093e72bb30facacd86d9177e22b4171959faada4a4450b42e3a5de567a0dac5cf0f0256d417181b51455575e6078a58836b06d44f155d591561f7c573891b160e258415b9012836b06d41918c0f143906d60da8a20aba7303c52755ab82e24634357850725190c86332959b0db2198c573896f12f61eac583928d16a205bc22c842b0e261c5c45381fb07f106d6394959b2b5e1ec425688012b56008c0138997036a097c7708209089e0c84ae886630cca427448d85871212005c031859a8643265c36c887d2522455c19095cfab9e2832ad5d5af2b5557466078a54ab9f0ef41e18a3f178e3a6e96e8b1a85c70b8c51542839d363654141828b0405572648d95c9161157363d9805b2b1d0b8e17189e2ab971e9c1c18d3485c70b8cada85cf0f0220043948a312b363bbc97784ad144e21bcae255c993220484ae3c5610d5d5716331866515ce246c58389910ac2221409086aeab571ca42568a272b361b6432f86630cca5664ad5891eab8721bc331866515ce3dc68b88b0685c7173c3c095b50db231bc7b882e505c628c2acdc1e10fbe4622ab6c3bd289e447c1b08d1b06c609240eb8ad1061d0b8e2ba958f14424bbc39491971dde21bc35186530c0a56e44558b990fa2566cadb90652b820b8c1918a1c85c7194cae082e32ada2942ae0c57511d657043da8f82ab8300c40c29546ab2b0924018556d8ca655b450e42e39dde1ca436c84ad22e20fdc583890f06e2260caca8e5310960b8c024859aab7f09247418b01001d563e3d984f50c521482977c7a519793dc639486d90ca620049778a17150a513418e8f7125223fc485086f50fa21f7452f850b089e55b4ac7867315294bbe3948a2110de18143518eef2b722e6436c9593232e12b4acd906125de2822830c6d92b263bbc0db8d4d0dea2c1c4878913089e260caca8e5320c223fa977d19710de1b6497795bd943a56ee7fa89feab731b64ac99197114e053c38985332b6f21bcacd8924ab6b173c51455b38f6256c4124839f160245440078d1b2a6a53c41b3815b008156c658d92deab5f18ac62055ad89ea1482ad5c9852b2955b647585750bba55b436687b5283d56a60148b07132a2b9c2b090650d59511e2f2944698df1ca42228c6f0bb11aae583856102de1aaaad3cb07071e39f457355a584d246baad1ce81252616040a5804f0b7a00e47e2897505be0f32ad0ccbd19de3bac94a8884ab3f45c4838559da2ae265a190c3230cca198c45383c51eaa566448f8997036a097c132890d04120c8400b559b8ce62b9cacb8b06a5df3bbc97a92eeab3319940325597a01a2212acac00503be123438b559388ae1e94378559182de1aba5e8c62b11be2f422dcc5330b7210d4246558d91d6562e0c38bfa96070c743d589a9135e245c0378f0516060bea7b8c1b7063a1bd422790a11fe23d54ac58843251e3dc2948c1b7063a1bd42278ff10a16428494887dd2b1e0f1c8ab958d0f56210c4d78e79122d563e18e891b13521eac011928f05ba4272ac6d1570f5626a44d7891b122e41941bf83f6a52306dc18e86f5089e42847f88f552b16210c0d98f71a5223dc417d558b9eaa1c4c38a88a9115614cc0a78f911cae3a9c830558982a2561e0928188ab0b15d42ee86ccab07189c878557991521c4c6ca8f91085625ec22c52efaada1f44977556d91d615d42ee867b1f06507c36652ef91521c4c7aa8d950a66053c0324e138fba384a752c495001d36d601792ee981315cc0184acd86460c944e045cf9d4a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc5ef888514b24e2e1b595a92715576e3298e130492576c74195ed2979576e3298e132af20b2c124802f2be6003c085954b22a218941c9827509f623c42bb930d245201ec0fb9468ab3b3534a8652498ca6189c5b794f30212576a2cbc729036a1ddc329959d0b2e492496f55f9877a0da2924c6532be649245e4c251049e57e432884f5179157e609a81030c4a13ec0079229aa9648a40205249abee492432855f7820604dc1b355f5a49248caaf9c4fd2a6a53c406555f1a4c600c2af7d23322a2571627a93e4a49313d43ca5233a49200c22cbd1932af2457c599923314da29fc5608a1108aa2cb42cc88850b420bd42cb52338492003c74194bd0fa248caaceca2b00b6194c0da87770e525674ad395c52ba3507c96f55c58db2563c12482cb16025744ae255ed8fa207749a255dba9e20102ae2c24916025712ae8d2b52b7d5716ae2825503f229cc5428a5f142e457422a95bf063206c42cc836b1092394c69e8e792032242448795c9802a142425d55c590de318cadfc27b2b5345440e0800eab4f016cac79579223e00c4ad3818516e9563e2b9958eab4f4e6c10f8227224155e61cc82cb2af156763298819248e507cadf539babc2447cabc8031283e040c1b3829b27360f9aabcc249039a09eaab7d11f2add55c61248e83160250fa777cdd91ddd55b6085954b17020da4348948b849e0102629d1231a3613d495a499580522c1c4ca8c52a7cf1f74245871298a72b9c2b08c52a73f158435341b5836a28ba9c3c3d32a6d38c689194329c274a2496f41b5836a56d24f0c247273d0c8627e954e836b173c3c081b516060c8431887b11d6a016c44d95d90b66237c0998031073e504a190c5cf0f0206d458188010e520c8470987990f6a208c4128d59251238c49c18f3513c227d45608a11148642449c38a5893c3173c3c093831e6a4a243cc86d9275e4e1c63789e0a75f28047f889e4a70f040cab85383a5123abc04493829c63179436b812d1d3d384e51593e70e52173c4008781036a2c0c190805b1c26278471889fb13e24ebc79a89e5115a0ef49c353af895a33bc9779197177e56a412a8eaf006138c62e788010f0206d41908e131c614e1e5818f71a56a577a777d3b50f1d38c625687292b3628c45138eef25de2efc67795a893c338c44fd89f113ce31844e08ae31fea2782718d387095a38c445487dd0fbe3dc452a8a0314be35348198f9f2b513dc645683c715ce28c49778eef1ee138c69c38ae3177e22b41de956d2bc24bbc7778e3126e228d2718ce31147e31844e35387908621bc51389fb14be4e1c50b944d2b4d4e1e52f8ae318c22772709c05b0b9e511c3c043218b9e1e040da8b03064228aa581c7b309ea15c4235862f0a410c860da865306421ed4944955d15a21b6463785b286434f9c02d85cf0f0206d43298b030e520c844fd89f11c26197c4f685d70cca198c977919715ce00e44ba938713ca3d745838da504aa00c29c3c3eb068e4ebc3e883cd1155384e4f392ef2b96465cae1432180b61b642e78781036a194c58188010e52566c19083eb2916384c453871314623bbc9778533029e00e44ba93710799384e45595791e6a4e1c5008a3f1dde35343328e12aaf322ac3e8959b0ca64e24944825514622e6425692ef110a289c33295c8a9174ad49d787d12bb622aa9d7d2b50ca65744a4592df059a092474193aea9174ad4a4543218e52566c2e78781036a194c58184ad10020c8452f8a551dde4bbcae2432180b6173c3c081b50ca62c0c40087292af20c841e18a1a86430c8cace83211e6a4e1c7fa8a00864316542568ae306414e2630f915f2a2616cca42938886430c8cacd95ed155e2774ad58320abdb4bbc5c195c3147d57ae88f95db877a577aabcc7292b361b642e78781036a194c5818595095a576c1de88a72bbe447c5188eef25de55e4ae18ee1036e2832aedc1b50ca622ac3e895bf2ba7491c94455d18ca6447ca4595bf966656fc96f548ba5120924ae88792960717943138b6f21e24ae4a79915f10462064475812502a2016c0c494290b5a1aae03d800e836b28ac0da85cf0f021aac5818a28a30b2c5c8c251499e6a2902581c7b100b657a425688010e5256bc58189eb13e2522c420884310ee379c4f2914913c2574c60789e6aba721f44008edd06324a3c48b89af0f564a345a895cf963e2beaa45c9f10db222a45df87df2bcd2c0ead787b100b657a443e84ad10021ca4ae7884310ee2c0c51c9149140e522cae995a78db23fc419182f703663b841bf92918a16398a8a4c7b11f8657649328b1b10320924ae8928a9607289c42188410db21ec44008de725222c0c8a486a70fba567e2938712960721f440095d91c8e1b646f58a03251e06dc7f88b030de9452658d859b0d521a9c12a9148a523566c36c88411bce21f419192911dba567c45183c72bb61c4cad385270d4d573eae78a20aba318641b355cf895a573c45487df2ba1573e45487df2b9d57a63d884f50ae218d429055d1977e1b6440095e72ba1391e4708e46abcf1aa43539065123626442b084570a121bc2ae7c8ad177e1b643d8887d095a20041e392912b9e569caed95e589ea15c429055dbabb227fa9abd5df25ba4d5aaeccfc31135569e48d890906462c6c3548c6104aa0fc400b8065035e0822355c5cf0d5628a2708c06d02e9) (q (ReplayFast.packedGroup 6 0x22b43ef83bd2c0e582451c91e1149d582636c92ef185a1e9c7249608ac0309549cc8bbf115222b43ef83bd2c025824977960d9c92582e1bd94faac130b8c51a560185965802b02c6d92bd64e6417282d7036a1ddc3948a372c0a57348f088ad149a0ef4b03c2cf065223ac5a68420ab9b15ccae6560594c629a45c195932b41580619483a311d61082af5c5cf036a1ddcb008ab914e62a1459685cf036a1ddcb008a73150a2ae45e48ac10db2457413182d710022efc45495eb0fbe2abc72887ab1352246cb01d0650d5158060da957905ae21bc45488ad0fa20ef4af0802d26a157ae63788ad2b1e57aaaf3d5e714d157feabc8e1285af0b5c51755fba3120a2c4554b218b4216640378b20aaf31ed4abc55bf849256fa718ce310c4957160be93a8a9570e64a504ec58f4e0de469a4597a0be079216bc5cf05ae1e642cb8cbd1571165e16b8d590f6a1e642cb93990ca6173c0da87771d8a4a24aae861d291f049ca1bcf510b653b164408bc8961f507c36981250c3d0b5e2cb865305ae4c0c5879289286e5572587c5970b9e2c3c5208ab929562c3c2cb82d72606194c762861f286f187427a803101fa04047f5d50d001d3b160da85cf1572500c1949399110a0dacafd9303001e070c18881352b4d2c3e16b805b0b2e4e6432981b50eee07e44008729286e2c3c5608a73150a1b648ae8bc904c63b1417289ac9d8b2a145398ac10db245745e4826308aa2924302948f155e198c33285991092161c7f58195032e462445387df06ae0d4448a811d1d89523e5428a7315821b648ae82630c0a1a8cae25437a512557430e84f515a216ca587c59705ae4e643948b0f286e221465e8265291d50de981805b0ca6563ca0f8031286e194caff800eab931b645154b0f85ae165c32981b52b92580430f861d02022c3ab00c65326064e64442836b001e569caffd2572a1b54d4a8655c9836a165c9cc82d72606194cae4888506d657eeafd84f5006257de09a95f7280d57ee312805928bd57de110830aa35306ac8d45303801a4c0aae4c597273222140da836b001e070ca0395a783864d6aa9dce530b3153ae5c194eb27161154527550d80821fa4a1453d991d62dd2181d437001d0b5e02d85972732194c2e781b50eee0b2c1818ab914824f649ae82d729564c7400f81cd18c6500cafe94ed0652453216bc5cf14822ae416b94aaa7b329049ec94ab9912283a9ecca4105964f648af95fb2a76295a9eccc6328064f0647595ef16e90c0e1818a30894b13f42218c591b890c0e2e786530b2e12949e0805b036a1ddc39493d90c3e0c0ca5580590b6552ae30f915f059600ac017805b021a003ca42815b02a257f440c83b3084e0cd486d85b2a91f52ac44243038c3a457c165802f271207349fa87d10f1a16cc98e827b0606007ca4795c904594f662e786530b2e12949e08255273206d439493d929f652ae65e87a52b3a198c33294ab19120deca868a10ab3b28fc6448a0ca9572804ace8a42a7b307346318c790b9e4f04165802b00b61ca463195a709fa4d842218db10c4a371423e93050fa22ed4adc53c1805e189c5b7915f27b24ea493b44a58b2e194c2528a31036a464c8af93992782003c30f8107254652ac6c4537da6fa28829e0c2cb18c657f216bd19322be06d4165802f0b9e1ddc0e695f70c3e187408384fb254636242bb824305ae4f02afbd3992b4f318caff44a58b2e194c0da84a52bee09543bb81f910021ca44d68a4922be57ec52f953bab4e3274a9d800eabef12942cb81b52bee194cad3865322be0b2cb0088eb001e3a0ca9a881b0fd248743695601876657fe00795fd8382091c13d55f78ca657dcafdc1cd005e2d34ad494ed1b1157de329915f0e52569c00782471d0652f43e895c983ba36548c493ecab4f187ca79810700824a8ca5544a584aa165c9cc81b50eee07e440087292b4e12944d6cac114e62a1450b86d908aa45742cc81b10b0e161447f8e531a7a26b448485a10f5601b4ae444a58596194c302943d29f623ac1b584a509fa4d84a9a829d243a1092252d43d059657bc165943d11d653ec1b595ed0d46194c3bb8729084a10a41de82211b2a2e64a768ccb07d24fdc3e8813b180612949c786c10ba657dc5478a7f142230bc4eb55f78db2465c4259377124a32242c08a06abdf05fc36292a3271d57b619a81870851576e27e89a0ab4f181439481b503f21ddc2cb939904aa1a8c17295c5039a0b2c631827b048654d4ad355c5958229cc5428a490db211548ae8c5b0b3221247f58195032e462445385370fbe0d5c0a48924ab4f010409d95a92b4e56e652195b797062962ad4c8eb02fe2dd2ad3d5a7284a28e2ad3d197197a1e94adb95b917314e2e51b924f970629322cbc6530b9e06d43bb85970f321ed470992f524932ae45e4cac114e6493c5424b81825e1b4a2cbc6530b9e06d4af98597157221bc5c08e132af249245074b818b9e165c55c886f036a194caf9805b1702283c9c5888506d6492496f8bc92bee4544ae28650a73713d48915249805e49229c5cab92b1e574443795f3249309245ef88852716295a5c0cab910de194caf9957924924d74442836b25be57bc128824f001e042c3128b81245213d409a8030a493016cac795a7105e23ac9cd45978ca657cc0da87770b2e492470982492af2576c5608a1110de) (ReplayFast.packedGroup 6 0x56be01684f5094a547a9ebc78f09fa003c9eb824f162e4542ad1d5a1165a287aad0c7b100b622b41de93572adb13d4290882d1125451658b889c9ebf1ec458d86310c2a51042e488ad181e3d7c9f6435b832a01440da85cf06b656cc4d9ca4123c245121adc4810eee1ca44d9956d06b655be52191e12bad55b63948777090226ccad7956d108221dc1ad8a37165628e21adc7b11126226c40c835b24e155b64d988a90fa222b41de927122be1ec430f861d09ea13ecaec9485144241c62bb88ad11521f7c3e88bbf0db221f440090711de624a44b790070b26287a803ca69141a3efc22a9006a0e328dc0208c2d22ba0b1413193ad20e149c68af8b332473376400749b3945626cc2e48f5f8c562c6c12a887d100222a44568bbf0fbe303ca82907123c23bcc52a8f5f149d41c651f8a351ca23b748384195832a28ba803c84b200e1bd20cac5cf00a206d40ca8a28a46b03ac9e35145981e295a2abc36d06320fd20cac653032a12063d8805b0c62187c30e889b22be224c2d984f510322b44a42839f2751065639487770f62016c0ca84812b5e4da2240c7290eee56bc7cd8481108222849de8b2b14ed1206ad787290eee12042ab50eb94760b645044fbf947e0b645064f9b94ca197c53445578db2194c3d8887d100218742ab8a1f09ea22ac3899189277a5764510828b14122a2c8ae8f9103723d7e494896f1ebd1206ad787b100b61ddc3948481143e197c53d8eef88aa316a0cac6530f620654318861f0c3a16ac2d984f50bb6576412c4195832a28aa747d4850081065632989b3032a172643b8a37165a28e20cac6530db216dc2e48a1f090206542abc6530c3a13d427d85770f62576430f80eb22be287c36c89b310fa20043e888a70a6e1f7ca4285570cca3a3c8ae8c2d04c624544838ae7125a26c47af4e8f8c3e03ac51c8a0705b24f1c74788e1149d164e36c915d185a098c7af4557947e283402093c7058a4eb452a4481943e194c36c89b30c6e1294240819591561c4c8c4814f051614cc510845522ba16640ca903489032c6c16586d90f6218143e888a70a6e1f7c7418eef0cca2c6c12a86d910fa20043028915120e2b9c49689b11ebe28e400780431f36281c16c884b0b26112424086f1096a155c3d54f9b9636095431a81f910023f0c0e68c0f0612293c189832f2baa56ac4e64f5f8db211548ae8c2d0b3216843d585871d4e00942ab918d036212ec05a80709ddf28fc53d892508aa45740a48599035621241a9835706d648d25e4c907130e16e24d9c7b12be656c41cf82cb2b7d172631588df19e914ae43786d9177e22b4622937085af3764777800f0f6a356427e92891f7d014651785cf145201449cc82d7145628c45df88ad25de4dc450d42e39912286a0a0ca0123c2280a028ca3100a214ac5e482e305ae173c0da87770e5221bc45488ad0fa20ef42e490eb1f3626cc515886f11521f4445683bd0b92376414786d9177e05047cf8f5e93671ddc16789b30b56180419a92b5083e034c2d94f5f90de41047af891b078e052c6788a50a0833fd452a4141877a0504504810b228a33c47da84f5012648e40184f9b90de22a43e888ad077a17246ec956d001e13f48af904126a526ce3d984f524e214843c9835d105a4c122e4d2890f6a574a0a0ca0d001e050427e8fbf094914ae17181b50eee173cabc95ff0a564a2427a927121d617249fa405197920b8c16b85cf036a573429587770c4e43ac4d995cd0e5255bc5608051108251724d9c6271f35014650b86270d46200445488ad177e1f443ef83bd0b5617542f489b3152a277452f848719e20c7c1e385bd0ac6014448f847f0162426447f556f8eee189c87595cd10de22a445687d1077a16ac4d995bca4973fd450e50eb8bb23d447df8d588a5755e42954bc9836a1ddc50f49b3859e23ac95a84250d920614892452ba5125784919803106be3abcab785d885c728bc16b85cf036a1ddc0fc88010e522f2429582e3145214ac36c95a1273226cc8758a391912281a875c6d927322efc22a915d25de30b445687a721d6583450049b3946e28149778ec51a9a568a295ca6d156629fc5608a1110de3e7c6a688a9115a0a3caf5890f13661f8429a852b249557ae62288451ee50b8e3bb82e314d62ae453e886f115222b43e883bd1bb23194546956d001e13f4af3d2f50f1d0b8e3bb81f910021ca436c82e32b4329cc5428a1722ba06e44d642e38db21ddc400872910de57ac8cb8bbf2bce288443788ad177e4bbc36c845522ba30b413182e321d6568450655e7abce298aaf5c86f0eee1ca4ae69197177e22a44568a1f0fa228841de92ef10de1b6422a915d185a098c3cc82e321d6280c16792b511d64e3c3c884250ada093c90e50eb9a9a06c44878e5310960bb6176859c97930b5c2e781b50eee2004af5939921d62b0455c8a73150a2f2452486d9177e457413188ad077a513c779960512de2abc72887aaa1d757ac9cc82d70b9e06d43bb96092c0229b45218ec5115222b41de828f27da0f2cb028aa921d653eab04c2e50eee29ac52088ad23c20ef4a2a9605154e3944ad05605ab9a581ab00d5eb27320b9416b87292c0a2efcb0092ef232e22b4b048a3926e33b149b85609915a4bbc36c8c2d0f4e0b8cad0960d147d5806b0295eb27320b5c0da95cd2c0200c408b8bbf1152))) (q (q (ReplayFast.packedGroup 6 0x55eab08cbc902815666acc8a7b149e3be451c5599985e289c5288ef9147538568f9857b0a7e1e3a4bdd5af1636095431586350c621b6402d86bb0606173c028877b0efa1ca42db83211c2a2dac1648f7d0fa656fc4bd88a9108221dc50089c7184e28e24bdcbaf0fa62edc36c84ad03f214cc5e4897b0362288450d8b7d2b32289a4bdcbb70a661f4c5d786d9095a2d4437a879d085612344c1898712f62c1c22c806f163e166c47d884103c622ac0a78906979314cc5068a010cca21dc5be8bc92b6556fe16495beac1f42dc0074f7d94262a0458f8f7cac13280418f89c6a16f09248a84f7d94262764540831f00da309c420884906b616840d58afb04f630ec1248a449c2b1ca402883032b5e18c431588f31a1e3a643e986bb112a332c1b58cfb216d343e31a8b1711292ea614c81a703ed1aee51596090b9e01443be877b2b5e1aec7be833500360c0c3948ba909ae17b426885e3175e077468787991c2a2dac31a95ac9c2b2ebc0ee86d91c2a226a687c7d31a1e2d4270ac33507d602b458d82550f7e0b24afe822d1a4e2c045118a211c2a197c7558c550d52047c7044e15801e2a2c50691510b024fb451f4ba98b9e01443bd95af0d762ea45b58e150c6a13d402d85212c1b15949804ba9ac12173c028877d0ef6006c5d487992bfd2ea65d4889b2b5d2ea6b0485cf00a21df43bd95af0d763df419a801b060618d458d87bf05922ebc5d481dd23e615ec116853f1a4e1e4ab04c05114594fb643b8e0ca57b027c0074f7d866a006c31588e3030e17cca418f7d0d0244f25f1c5ed0b551aee35d8a2e911b18d444946bb860656bc2e780510ef618145f186bb06d622349f68af5163204cc8d592bca7db01449f688f317c6224cad753ed911a1aec1b583032b5e173c028877b0c0a17ccb06879915ea2c64b02960927d958362e780510ef6223435d836b17c60c0cad7860500b657ac58b9447257b4af49f6ca59142229fc9f68a43063221dc16c82f900de32744568b9905514af63e993aa911b1aec5f183032b5e173c028877b0e522af450986d918de2234479889315ea2c6409985b31d3122362f99169111a2bd458c8183148a1b44329940aa2d3296caf58b1726ae291235dcbe32b5e014435d88f3112d3a6652d8a1322d20db452246bb97c60c0cad785cf00a21dec3be92bd1cb2060c44d87990d76582452c8a1127da290c18c836d05b221dc17c805f1d3204e2b04c5cf00a21dec2f9877d003657fab02c0851d3d57fe3e987291012153c5d446bb805617cc00d92df112e1aec5158ba98e521b643e98c6f17514af63028a5b14260c6472c8117257a291443b83c306da0b6464e940b17320d4c154865301d62dbc54052bd830600ac08192df027219ec02f8085152231545404be3860656bc02887290c622c6c31b8be306d60e7c95e93aaabaf296418c8a10a57b4af48b4cabd14b6284c5408a450db20c6443b83c305b20d6c42581b11d4e45a42ab4be380a256bc31588f317c50af63df8977057a41ec3ca85450ffd4af63e88e890fa63acc83d8a43047221dc1b682d925794d5e43b83c306da0b6475e4303ab5e0c0c2e780510efa4d5c19495ff0386575c5fc55ff874e0c22aebc3a711361ef457a87bf1ad251ce03e93b528e135a60818d6924654d5e19483a729422c6a181d5af00a2575c2e7872900a21df43bd95af0c5657fc01695d90f324d5ca3981ab03861bcc5a8883f27da22b4329915f060551cea39865322be00b4aec83af06120c3c10b807d024e003c310878b03514d5e315802d00564d5c91992df05365482affc62b15ea016caff889aac0317cc1978083030635aaaffc62b21ea3f0c44695eb8ade56b2aebc8f324cf499c87a55519f265542aeac9a11c25574e3cd8c81267e21042cd82f5111156bead78a32ab6b3e5c5555329a63a4d4c9949372ab5f56d4ad78a2a899b1b3c2669446a62307a498855afab5e28c2ad9c8ab10960a2c0ce9130ab5f0144a4d55a384a206a2ad0c7a1197955be096812f061552ee4e389c929762762ab6c6290ade1b32a82ca811f2e2a129eeca911f2e2a52025c04b00e53ba641c8ee90f254f5e2c38070a737238444e842903022e8a9a9c5ed22754c9e729932711f14cde3d9939aa30b075c0d295f4a0e3237c628405180a228ca1aac00105be065c1a88355078203da803cd592a192e064128b8117453d7e9c383629ce70a6c1b1481189da20442904e47858e1fa490c481190221532620c24106c126ce16795cd2c0a4f64ad48bab030a0654018496f8c623ad2494cd590fd2377a2c9d2b507a610921adce73109506d6004808c832b0ca40e6822c80a328bc0ca8051036a173c1ad859313661ec402d85c9230a00b401795ad10364d422e4cb1b0c2a51022c9c7770e523d7c2c98a6d2ade1ec402d8bc7142256844218b2d14fe2dec44d8a590b660dac18c93368b271ca43bb8f5f0f62016c2c98b7b1136224c2d9836b105a04ccad695d900620e7c0a08db9108621dc99c83191469164e3bb93530b921ddc9a987291ebe1ec402d8c412ada1ec42c98a3923c2391c52745938f62576445487d11af222a43ef87d1177e22b436c887d100241c42bb813b15ce24a44b790070b26541416793ac98831ddc3948f5f18814d4e36c87291ebe1ec402d95a11082568c9ee86912a1a56bc9eb87e926a5) (ReplayFast.packedGroup 6 0x313a0ecc0190f023c4c8c981d9190b1f940178c852a6a1e44a5684fd27164ed402041d980321e04789919315ee0ecc3f28e8303b200bc97082430fca22dca9a915f1d1e187a789c7e511a615d4a404af7a86200621a8c01906a22bdc6ac87b510aa18cc044912f270616bc7a887810c461874094867f29ea180257bc35100b62bdc789912f80563aba789c0191e263e3601794ce9e2700c4abc87e5225e3c4c1b5948d14613c4e0e68e830f1e0c3c27e93ba95ef016c1a880190fca1e04581944715c63c4c0158af711aa52ec5a682cd1f06062c2b58cc908493c4e9c1803095ef00641a887e51e261e4413492aa86a300641a887990f662bdc7c691aea5ff0f64aab4f8d87ae578257bc019225e1f941a888550f661ed46ac8825104e1e6457b877729b63e34924888906d651cc00684a71ade070c187911b28e2049c10b878b25fd51cea39945ea9eb020c9d94f8d9f1a3562a6dc39b2bc22314afb92de95ef006489783510f322bdc7a252ff8c3e1a5446282a5008146be8978f459462306ea02888095ef1ecc3da8d59073648cc8d7911b2abe0c3a1a8c35100321f947a28c1b11aa52eca8692ff0eee0b3c41c8af7005a2bcc2bb54bb87b64ed634a88c8a5ff006460d805b1e8a1e04af293b525fe00ac98181d729b6003a97fc3d72bba13d46424c1b9e8a006489787e525fe52ec016802b260653d43bb9571001e01f4742800f0c3e0174329868f0126542474085c3183629faa84d551152953d600c87e50f224bfca5d802b260646bca7a950900120d1466c5509aa12003aa7ad4bb005600643f292ff260600b47a2912f29ea55c6a868695290a187aa7ac0831d0a003c30f86530d1e01740498a3129ea55465288b831475542603e8f3ca9eb3a0451054bb9e8a00649da8af7a99e1f9474181cd2a6a1e443c794ad04d62bda9dac0190fca016c7a287812bca00c474195350f221e3ca56826b04d22bde27e800f15ee4e5602086950c3d4e2e462835f0c3d4bfe7a280190fca4bfc016802b02065784919903d07be1e3c128955927694bfe00c94cf2af23d1402d80190fca1e04af28031223e55c27a2c0191e8a44be46692669e8b0d4400c8f45225e1e028b4d38b14e544be4d98f8d826e57da7c0c5fd09b53d163bb83511e8a00627beca55170628fa7a2d1930fca26cc09a81370f2246bc1874bd183ae501a587c079001d26ce8c994ce86a300643f2867f11a657344648b0f2a6a4e4c3c8835107ae2d34ae090b90f020c2411589b2961f20946ac87b5161d0d4646987e50cfe2154464926f27261e4427e835f0c3e0d44510435fa90a0d7c1f0435184720ef45e8941f04d60924134830f00be166c42088490b024ddc1a892ff15293c4604291aa98df1f5c8c4828110152f867048e8097931f5c4018f4515cd25ee3ce8b2080330064519496da8e216ca2e7c37304b6331200cc5cf003228a2181c6d906051aee57a863709ab2c6444b437589ea51c2181cb5115f61bc200cc019145d01462c093ec803328ac39485cf00a21df43bd84ad2b5e0c0c00c879903f22bd408b84d506ea1f4c4bd8b51251a202c7a38baf036206e41408917225d0dd65e480510b9e1dec3be81f92b5e0c0c35d80190f322bd408b84d50db21ca45f086f3036231bc94683750b663cfc12c813326ce2a4430f8fd50c46434c9f3869f0f163fbc522887727da4e5c2c68f1086eb1e644ec86f303720c7c57a811710fa2a041ba845715f60d1c58c89171f1a225c4b688f307d60e325e4c0510b9e1dec3be81f92b5e0c0c00c879915ea045c26a84ad0e521a8c5e4897b8fa62d449468809176e06e4283897a97931b643948c6f16a24a34a2395cf1501135636c872914263acc26a8a0d0de6202c7128baf04b646647d944d5895a1ca43518bc9140e1794a2384d52bfd2f2636c86f3251a202c4048bb708ae096c4bdc5271ef5006602d86bb060656bc2e780510ef612b43be81f912f628444eb831f00322f245478f8122d24de47be4f81abd6511c53f8b850b024acc52182d927da1bac6364bc98b9e01443be81f90ef612b4ad786bb12f60c0c50889d7063e006455e805b1e7e29fc036909917922aa47c0935f14853e0618f887705b2406c5be8c3b2012406463682611d253df65548a5911e63be444e8b1714852f267c08bc88033275c18f8631163618ac53f8255155201b461390990b423a9c72984571216243c00c816d017525ee02d85cf00a21dec4bd8f7d22d313d4b0695ac9efb1ca42e780510ef61df40fc95af06061aec02d897b1efa4de48b495eb1d3145a674c86d9288e226c1b58b17297645a43e98baf2a1253d451a8a3b26ee4e5485693e7108656caa7ac2d92af545a68b48a129efb25ecad780511efa4de427a8c7e86eb284c4ec8a81148a0c7c036887705b2212c1ad82f90b0e0dd457d85a09f03238c7c04f7d8b9e01443bd95af12f61aec5e48e9991e6224a5e4c05b064257ac33d85dd29ea187cac386cf098e55424bdc6d90d760c0cad785cf00a21dec256877d03f21ca43188635163618ac12a897b1d322dac1648f7d0fa62ebc5db8a212b322f24454884110ee3a5e5008c27138d2f262998bc92b7e2a2c4e78a3b0cca01b418f8b7d1cf63a5aadfcc2f0cbe274aaccc249160256fa74cc6d90c5618c44798d0f1d3252ec3e98baf176e5664b08557ba032)) (q (ReplayFast.packedGroup 6 0x480691888f4a3830f6c02051af948a458c52d4e8f83b200643fd84fb1d1e36447c6c51f0c393a3e27d80190ff61e3a463d4af1b3247eca018a01147228d49208302904701043f294ba87bb1fcc1ec88c883b3076400c8823118e0f7474748c78f82231a747c1d9104600643f287af222a57cc3c8953504a201045b6c3df2769231e46688c6904707643b480191f1a1a4c34a867f10461f044668c4d189e2c6c31a82710aee2db441c482380323e3433f81d90ed21a54349882317131f943d78e8f17121e44a1493db1f06510c1294f8d803226b400c8f8d104608a28a2c61f0da644960a88040a0c71094210832b1a26187c31281312a913fae1b58041084a54542104fe782a24ea2757c1d325124fd2411c1d92ae6006441187091032235442a87690f221e3ca6f8269034a13f4a67800f1d0a3abc03e805d1462024c8b495092b7254f45104f8d83b255cc00c8f458fca1ebc789d3931dd31e4485c87088c2f2c6c3e490f887bb2c94a788d59020640f216bcb250fe60f7416b86172a4d323627d8deb191a2bca767c4fb2ba926b63d889ac9bd73564a9a41d983b228ba6c6cd8d14d5185e30b937e9b1b2acc53e8c651519321653f8a77277a298a2c5c03d007e1fc41f088c886a3297c5248a1704230db418c82d92671076600c87e506a2076441188270f6235642c5821095fb19fc3168761830a1b4a2c5c01929761e642c586930ec201041ec8afd06d630d64448a3095fb10842129561024a085c311878b05492bde19a84268ec304c409b92310849162ea5d88c907b250b49f0421183b21ed400c82110b1619fcae8458b803207641088d59020640f43da87b106a2162c59292df0c4a3634ab5458b83b23564108810300321f943da86331c262bcc31186952a4e13f4020848187ba48e2108c48103b200643d8879906a20842240c48103b2356408b801910aa1ec43cc83510e521d84329858b0eee26ce4d9882f146126ce5208a430db24eba2c5c82d15822ae452f8a4914e6285ca2e8a950db21bcc946831905b24a3c2c5858d0362114c57e482d905e20b451b482fa81a418a416ca43140228d451d943115d91d8630f80fd0b5b4f7c2524481803207646ac87b10f320d44319821184221ddc6f54211a81e49220ecc2111e2600643f2821111aa52ec0ec805b1d1e120457984a50cfe16b4020944309ae16aa2d6c01911aa1f943c08b89059e20e2252cecf0c3d120600c88d51d1e1f94a5d86270c664a248928b890ad653341afd4bb19922322108c1d9042225bc1af801906a2076410884810ec21a5433f86931d1e1f9402d84a52a1a0ecc6c1800f190a16b4a6744a58f0215dc41c82c50081120600c82111d1e1f940ec8351090223249c9926f0f2213f49c586272512099c41c89b3171108460ec805b06a200643f288cd105a0d7c1d98af70f0212943498695117e54343b08d832b5a01040078211006201fc2d94211905e3e341218210894b0d7c41681d900b600643f284a522be187cad68ee8894b00644668a310e5200641a8805b03b20d7c57b87810c5e1f949448e83186a5504319882f2b72500ca7488730db2210c7a28a01146a12940d583810632003ca4282f900be01740fb809d28d13d164398f44986b0764944835f06a2006446683b31f1a06ac56f940f14be292461a8a168b5b040403f85ad027217b40c74f8d84864b82774d4851d9f4ea42d94af7803223341a8835f13671ddc8a2435f83b2006457b92892705076600c87e503b21ddc1af88d5059e20e474789b317132e2434985769d1f00b47c64b898fca232493795351d9d26ce3f288d50cfe2e2491888c886bf00641af89ad9d1e47022e4c62b1d690d7e00c87e51fd617240ec877706a20d7c4d686930d2a010416288391dd215dc12191ae935b1f9442a87770bf223249378791272613d427e938b136604d4a08435f8e5207643bb835100321f947f588550b9207e4400867f2b9a23249378791272613f41af83e12402496412a8e83001e017402f8fe7135a2ae27f3cfe728063154a174feb8b9207643bb8351003223344699169272a3fac329868f2a1252045608c6515095206adc9473a9d250c64208c289b0713f46c1542fa9d628e27f5c7e510aa54d43c7950909ea13f4a17861f290a538c7f5542f89fa13d430c8651026a04c4a17809300ba05947f5542fa85e2b04a9e8a84a85f56e4a748841192d4e5645c80188b9300643f29395119a50bc46485c9189950be74788c52b614e5600c87e5285e50c49ca88c8a8630f741ef9540a85f22e43f28791049e2c943f28dd92be64ed6aa5800e83b30d4400c878103b23c4c60793b511aa533c98187e52976543442a879124da094c74288c928860b1c00786530cfe153c85a805d01265374353959ca76b1f9446a94bb1f0615aca624f1380321f941eb8af70f1e533c27a83952bbd07661a8801903b23c4c8e0cb1b1899451651894e910e64efc7a2ca01238228d2789c3511e2628c47a294e910fe52326f5cdeb10aa28c46658f45285e53a4a0186ef10fe21cc17b8a009e270d440ec878100b6006478988cd2bd22c6c8a24f1386a2076400c8f132707533c0819382a72b1a5434987e529161e429c1d53529e24e52789c019283e363478951af805a533a789c7e52a6a1e3c59d85112bbd076600c81d91d1f00ac3f2907b04d6) (ReplayFast.packedGroup 6 0x74478083b10252187a0cbc2170032065c31588cf19e9065e10b8019129a00640cb8217069622d467a434b8032065c10b834b116a499a1a5c2170c62006443e889f0c0a2154665834b069e27fc50e8841186e28842cc8a29219e288a1a5d1c50695065e10b8019032e2536468898c8457283c36c8a10832f006410b916f03b21dec1158019042e065c8b78ccb10aa0d3e5108a2b145209fc511434b9482290c51c8a3b04ff1b6494941978032085c8b781d90ef607e40cb822b90aa08ac30f915f15e6187427a95d915ea1e2c07e8101001e01040f493848457499c00c8b1b0c6a222c44781cd00b63a0c13f803d0af644cc4d2800f061e0c2403c822b1f0109fea5688c70081065e00c821722de21f444f87290c0a471456f894d1e3a13ec27a84fd2492187c0cb80fd1fd5065e4ff80eb1086065c510834b1cf60be40338a2b14520c0c3cc94c8832f2874421836d0aae065c13f834ea4932b7c58d888b1d06003c02189ff1086210450e8c37144239e42cc8afb1451253667a8b1b0c6e530c6ab4197a40227fc8258843107e155c1b683f705f20d3c08f81970476257c4ae8951122e25344b081bd056e1e7437884571441480661b89fea38b210c4208a41148628e45008a3510f60c646f3928f1cf224128b7c6310c3e16b48af861d01fa13d47f5caf52909300e2a485450886003a26bc03d2785085e5188019238a1ff426b8217180645bcab98feb00813e967e687870c5a3e927f5d0ef1cde09bc0e99405110a503c46b83db1fd5471626b8217240247145185201aae600ec77491fb8f7643ba8e2c01909ae085c0ec8c030f0645bcab991c50f321bf47e687bb0c5a187c9d481250252551c18788d718354716384878f0f2213d427e826929924706a0f861ea2df1fec27d88c7283e18726bcc7fb1af143bea0f92590c393e9607e8620983720bc50d4c0389ae085cab984cd283e457ca79861d0c3e13d492c80310202010400781c52586531a26bca31042e306c3b884d700321ff43fd957303b222d446194050082332438490b925e62c043ca84f51f4a072c0e9800f0062041c03e861f00ba04dc04e8c03068a0c2a7d2d4e91fd6221260dc21709ae28c4ab980190ff61ff40ec878323821ca43e88c1b0082332438481d129d200641ed957303b21e0c26687292a0222041b5879922de1c240e2821f24e6107c27a90ee9837306c09d8040983720fc4398a271486291451b855d101a2024389871505023e948e244d79462006410b84d70ee2470460d957323f6501444088850f320dac3c787911dd21c2427a84fd0486093401d8999299200c4007807d0616017419580a8a3f7076410b80192ae647ea664c7991101306e27d8c1b0f1d135e10b95730032076466491fb2462006410b957303b2470426b91fb240200ec77487992492495c7e65249a3262ca4018813102560594049888110e6290c51b8a392a7a28ea900d57303b21e0c00c8cc9238212a44d280412402187430f84f529923f343c58125025253ba900c783058655cc5948651026204ac09b94ef083e18943c5916e91fb0ca447e51fb91ea232460d8f12a383215400c4cc9807e13ec46387970f1e094c3dc800d0afe35bc42a84a689af085cab98cc909ae42cc25244d7aae642cc765861f09ae132483150b38c664a247e694971cdd332600c8cc910aa085c0ec95730f0615f425490b3099a4a22859c61f094a418e07e8fcd134e56b4a424cc9842e55cc01e84a52512231e27d89a0899b073c7374217946200640ec877b042e13343be88c70ff64e0c66487fd008205fcaa382c9084a0daca584cc985464702463c01903b2085c46488c7270652ec66448c7803207642668af30c524ed2266ca31042e07643be80190e52215426692e1118e230c9c183eb240221cca58888119120dac9bf8a8d14fa283c62a906300be087ca3e48c783b213343948019042e4b8442a877d119242cc8af8af30c3e18740ad93a909ea010492493930f9e09dc13c94d1061e010c46344cd803207649ea93db0ffa010409d88c30fa2085c3be939507d607e439494b106d6133474794af1b3247ea266c329099a10828fdca41148a28fc8fd8c6f172a202c4048261056a155467e53db803207649ea8217119248c49c153d5807a16b431787fb276b13ec6c84217842e28c233bd0a50ced4ebe5da8a28876f2c4c13583b6842f006410b88d7272b07649c1538b82aa057c0735383a80a500c440888523f61e6c1b88a5aa6ff1e6c5164217842e28c299fc32927f9085e0ec88f5042e0064394885524924b8655e8ab3282a290a937c873110149261f59201248328b491cd415145148065208a4514724ddc36c933f2ba6564c2cd94b104c246b60919022a1671ca4a58836b16521944afb8e8f295e36645208a3914021b64ae94e8f957a36645214b2989ea2ca2266c21f0611085e0ec877b042e189c5b785e51d1e05442664e8f8c4e16b210bca31003207643be877b1d1e23d4900821684330b2420f421790aa22d410c90b322be187c0cd8151020e03f427a800f0062521412394bd059209e410b841ea1674a2431789a109fa306ca58836b059200ecafe8791001e42e49ea85d9a95e366450d42198b5a4a244d084fd095608642ec8c1b8f32306a10cc62f0af64a2416494b106d65314136804129de0a9485982192359)))) (q (q (q (ReplayFast.packedGroup 6 0x177c1898a21180a48241968337067221445148ccb1e4a31a450089e5138e0c6c51b4c69a322282463489eca32321cc13f4f25942227d44eb831b14d930164288a1b145628a43bf85df1e4a288c36c88731442160460283331996212a19fc8e50aea2fec36680db1f8e138421e833e980b21cc0cb8c05212f23942ba86d50d9a04c4a0f8189007a4644840c7b510793c963bf85df1442288c2f888730bea301613f8ccb0662420450f45df8bbe286a18dc31b212d177e6f18873145628a40cb877f11ca21b42fa85f1003e3c942ef8c051442288c13f8ccb27864f52792c2cf046a08dc0d181f705420a7c41d86c9084d378e5c18a1c8eff21343bf4cc7955e2a9c55495b515611dfe3bf8a2a990f2b3c0288a948eff28c43bf92569803541453e477f944e21446f1877f24f6300419b833910a2331a600ca270efe214493d8c0114862b0453f8ab314222a3c16c8daf0b023fea600c1970efe49ec30f861d11ce21b46438f250bee0b3c6898c010852109c094815b07722eac13a822e990f3d245038a85147236bc643527b91ce065c196886d0c3e18749bb933324f54dde971830b266713d45a652e380b2049c046527b8616034c9d4815b08451dfe51388510efd498e4248b3906151dfe3bf88e71bc7378c50d5249a1721e52612d249159e29844ef8a1905b23092924d39924c653a49245263a916285a927d27b249d492654a8c2f13b91dfe3bf88511436289c6f1ca331bc6288a892d4251509433e5219071ab6e2b027a4ca33143e47145114f2b8a3e3caa3bfc1970efe0b3c19b8f49026e04c42144f499ab21944795c517107931a61bb8c689e4b21b42fb8cc7998e3cd474bd3771d2d331e79a8a388eff504c0cb9193065a214443691f10efe17dc00e88671ab219446f593030ae212ac26e4867874a498a3bfc851065a464c01085fb25c600b43d985111bd60a7431290cf224a037c295c05f144231545114197832e14ac3bf8cc70c62219c2d7861f0b56049c57a805a984728445038a0f184628123bfcf25032e14ac3bf8f2b11b618ac9994f2b8a56065c3bf885117031d9c3b7876d0e522e04a4094c1278a1f4c79a8a3b146e28fc243865f1ed12e0642e8eb1111a3f0a3bfc1970a5649243bf88db0c5631444498b8104f23cac66e83b1025204bc31086d309f6520c2bc4f2b98a218ac5b58b3d0c391dfe0cb8851249214ac0cb87290efe1de43ba8a2b19963cac514926129693cae5228ac9157a2a0455a88770db252f23bfd2490a56065c3bf87731e9253049308f2a9e934e5455e477fa49214ac3bf9071181e1e145214c858db21f4c9c28c8529a2536ca6684550aba3d2464e8a3aa9b728248e28a04a9a329a49de8a8aa99b28dc0288a64a9833cd452154bda5262a429cad249032e41c43b98a4515922ad4509937b10ee1b6470650718a56065c3bf88d9272a41c43158b8111254e5692493c51e6a4e52924d249145552ee43b8c7aa96b28cc3e9949b14764ef451b549b8fa633eaa46d5ad2bb14e163e98a4d277a2942940c277061149260cb852b0ec64e14933926111b628b4795ca1b144e28745198a2310cb1f4c32f88ae8ec7236499d8b1b259514ae5158f25270a065c924876f2ae6219429593fd282514ae0cb92490ede219429593cd10ca065c924876f0eda008429587631e564a0451994c129193cae665949714363cac9f55497aa362802940c8e90bea061c19c9281007a44f2a46ca0129172e0c5014f2b86ee192c7954763a78a3cd4a1d8a3f0cbe1d8a92bd25714515206a3c8ac8a8d30a7c0fb545d958e1f4c56749779a4e090c4bb914ca87b00f4a5a5431801e0704a68542f8db228a2a16c51f0f9d50565438a97185e277aa08ca311f2e28a2a06c1d31cdd500e63c800ea7fb189c7d1c5e70b5521964328f25909a065a774d56f084536d629c850d0af121960cb8851249214ac0cb876f0eda0084ab9886510c63c946da8fa30e12072c93984fb09ea3ba4018803b001e55bc03e8101227a02a402e4ee98ffe3ba29efc45514e94f6e1378271061d4f0e27a86290c39495ea4d8a32a49328c492491dd032d4926a4e852b9456065c4268a330a5628c27f3ca1b1446287465b8a268a57065c3b38a29032e1dcc4288a1f1436065c9248fe714461ca4513865f0a5549260cb9249032e495c426939927b64f0c426943ca787065c3ba92570ee62144426939927b61ca450f8a230db223945108bd90fa24f0c840c9e3210227129e1c3330bea4f0c1db862d03061b429edc1970ee62144ae6872927aa332c51186d9252628829eac32d169a287c9e1c6d914420c240d58b52a76b068c007527b9706293c8e28a50a4af065c3b99257270a49ec9caca3b147228dc8e28a3ea4f71dcc50f87750db2289c7ae8ec50e52311493d4ef59dea27b293dd01b13c61b64acd927b27231214584538590a2065a93dc7130fba2c2292bc19724931d9c514520182e202ea8e2c65f18c93f9e3138b6f0bce54c47f385aea2df18c467a488d8f962232899c5731699433e30e927b0c493fae0e7827a9f03457ca54861e832f065c5174b8b83a61c224c6cb8b11350d3e31884a4869700f400584f7021a189210bcf010c3e09d40948030832f085c0ec81970efa00649c887b72ae61c240d594f71436480450e4197842e00640cb95730f6e13349c887091636) (ReplayFast.packedGroup 6 0x365e55d8d8f8ece4922457c6530cfe19f434088af281628ca6c6c101027122bea1785c98f5e2e040204051aa4e032433f85c914fe2a3c521805115851726a9380c90cfe19f434086530b9228ec5258041115e498451c8a3b05ca4e646659292915f292c51c82e5115e18ac46d8893112e09e41d8812f1b1a1e6446d8a4b0be234dc36b8a450a9e1f4c3db8a410e562022457c8af1b1b319451b48afa73222bc63d8a44915f28d45248b810f32365a2e4d527019219fc329943924c217245108d8d1c1a3a842c0937b14a21f4c4574d8d90ee477219ec33d10d9172646d85c89a6f17c47dc4bf397e61dcc66bc5f10aea4254642c01d22692fce6348187067217d46068775004244f25c0c8e50ee615d45f940c9aa4e2e04515883f0ca60b9436c884d019249846428a4b148222a43e98a450ece522a642c83f109a032436c8c850ca63224567945d115132161728cd70ee6321266bc65305ca36343b38c859e6a25de4738337059e35d434f81631a6d032650d884d0d361b6417280c91b663cd44bb941b151a2a543b78c258f6e3aa485c879092ef213417280c91e6a20fc6c786d9184a25dc6918c850ede440a642cabb190a2ad24bbc2e512ee5122612c83f0ca626ec6128aab18f62ac2612c83f19ae38ba064c84d0db20b94612927b01924522612c2e51e6a1dd46128d2324922ae455d924f154d30961728c249b1f28e45278a7714f638d45434cd7907e0b94a744c879076335c41a4b8194562e0450d8a21109a49846448c86981b0ce42fb90389703286ca938ebd14420b8c32982e5109a551c79a8d8f1a46555c5488a9717023032aabd40b29ab319453a4b819702440a691c5f700361de46ee869f02c2055c6914d8f85ca51246c787d329a93af675e8a1aaa931ebc9c94ebdaa4e0b8c32982e5109a3cd43ba8ebd2a8f297c8f08acea4f723643b3927a81931dd40645541963e0c0aa9ec5190af554c616481cf23c954b62368030aa5318b47e64f138f5e234c3f288c910661e3c789857527a50f061e093c6aa4f177c517551b9bce5404583951580de166aa80c79f03722d429cbc89f272d35e60838d78a54f00249534d2f8d460462448c8911a5d49fe1d2927ea77b1cbc9de5323865e4c8a99dc5832a01412616e90488dc74cd437152cb91be4cec67192caa13b1cc484e42a98a6e0aa2905c8752415538e4279364971330145c44d699ad200c2914c10b245142463a39090a74f00acae84d799af2538a953d2a702251d0e3a18c5ea28719c48a14c6f8e5631ba972c3d32a5148660ac93a691232244972520f8f16483a35fc6bf2431482647392089623094458851978e5a465a839c73d20e5067e172819e83c71b840f14e478d7e391a7d2c6811f4932363498c8caa130f4ca9655058e62566a68fc02f1a3d2dde43a8b76aa0321c430854ef8632411a824c587209153ae2f4960495fb235c57e4f118c663c42494c02b125112063fe8480832b0b240ca54dfaa4e2cca0d6c6e103594d869b0915ea40f15d49034f05863a3c121eec8d507b9537631885aa8b8f151c2e34f7591c63dd29ccc89f2731430e21f90c2a20309e488054db960e243c57381e311f1479619a91e480cb1e7c0008edb0cc22f2403283bf055a526e40686a507f139f61e08e7ca82b1984987c16b0d51078e3eb81e30e2941763eb905d0e2947de1e287df116130163d795348bbf177c8fb8851180947de46d8be8990b30346428a7d26ba283c2c08c7b148220fc9f64c85a3ee3212881c7b70e06440c3824e979436526c5154977a4c225dc74b8cfb1d123acc3e983c3261e2aa274bce97147133ee9308cfa980b477442685df24c2505460254d5993a01445284c05943621dc4dd939692ef363c522433b8f6e53dc38242bd857a1edc381870508da073c58d8216857b0cec2fb801b1a5a498460286350c6e2c6c447888b057a57f470a897709c60ed43ca4c058bee18748f98c04981b2a3c6068c851519363e52d83c31b1d512654b89df185e2862a0ac84d0bbe065c75ec8d924f603263d888d9112a3ad458d826b160218aca6a885104e235cc25588350fd209d4a248ebd1a5a17dc0fa886d09be032406a879503521864a044ebd91b21ec444a8763199621441b58c0f143626ec4ff941510ee3af2a6ac6350c6e2c6c5d1889504e2534641e8d730aed49ee44687c117c9177e42885dea38344740e8823704660b0c0fb45df8bbe065c9ea94d1065a49ec4748c6910da17c48e08b4d0c5218749e985130e054706184830b03a64b8c8e0527b9462288c93d94bd23b9310e2c68c42a23b072c88e527b832e177c9ea94d1065a49ec4338bc30ca2146c38154d19462533667c8a1aa97b289ca6a8cc2a44717dc91154b59986289aa45c7af0e064924a09948391ce425416784cb10794f569c28a30a493492478653338bea4cca9cac5f5066621b29c2cde314354dde36995870c413c363d787030e0a4f4c7865333867621b292bc8e50be215d443686d50d9a425c0c1941f16962f0c137883ca4931ebc381870527a6073c0e29272a323072c5a45103a7a63c9614e9248984b309453d8a4f150e281c77c89cc9c4f04e40aa818e8bbf177c518433f91ca17c4436833f212d31a647485f51c4d177e5148a2b0bbe28b44269102980b0ed426c84410a8212aa3bfc47d0a9e13622efc77f11ca)) (q (ReplayFast.packedGroup 6 0x49ee4268a33057a49ec9cb83bd10b6032499bce311ee14a960818fcca4f749ec4378a32a4f70af4a118a309c5b07449b642bd857a288a3b1c467254a578215ec85b01920af47169067109a1d8a833c25123e24d343f3804102120d9c99b911e8ec7216c06482bd1c5a47c43b1906702164dbc01e91fd24f6017c62a8a20a6df042c1f380412ab20d8c880953486b3042c01e91fd24f60c1c8a88d5f06b149ee085805d1b7a48a28fec079013a0172833c85b01920af471691f1001e556c83351f18fd2093c9a6506789fa0af4716885b0192419c01e819b0196194c6af911f0a36269423e85bca30b29840b889dea0cf01041f395451bd538b64268e2c9ad30e74b078d689c5b38b442d80c9057a419c12891852aa606a48f881f5053e0a8468151f190b603249b68399073644048fe8b129803300453f518590b6032415e8e2d20ce47c412881c3038e4614919942d0a262d1c8fecdb325bd47c61288009073a449c9b7836702062bd4062942b2309419e42d80c9057a47f493d906706120c3c19992e306ce0d8c124824f07ce47c401e800f273a1ffc03e8b29965200c2833d11f073213d48f8800f02162cfc3129067260149ee42d80c924f6075cad2827704ea50ac1b0527b90b6032419881cd23e2003c0858b3f2bea0d64833869f2602357c27a911e967f1f3ca168b3e86b3042c96f954b0c4a0d6427a95f0a3e313f48f887cf285a14748af819b1b7e1a7a8f8c4fd18fe555414e943523e147f61ce926723fa218418451fda3fa075c13b942b25b947f60e68d6996362f1c3de8d68a38b1f0c6824e2d909a38b2884c1cb2b45429e01581d3169538b642d80c9057a2c747168767180a506c3d794f10e0a072c0e990a72bc2447c01892a507ce357c007807d2451429e27a84670a36547a716c2bd10b6032458e8e2ca09f0ccc7714e318f7213d414e930118fe50d42758e309de31dbc19891189dc7447c890830b03a6020c0184e2d944e28cc32f9566963b1edc8fe87ad8e12016c38242bd857a288a30bc735209d0af6515885b0192185c15e87ad14422c7452f884d0dca29844378e2d10c92c764268b1c9d631a4c34a903c900b0e043eb90a7100a200c3d187a107ea1a9c5838ee2963b2c74add8a32963b216c0648617057a28c43d6c7d124f61edc3d6878f0f224f4c124825116390af6510861710b6032415e8a551d62297c661884d14c13ac652a927b1d62298432f87ad18ca29323d6c7b71d621db4754870308da3bc458b957e857b289c42689ff28ba0af430b91090f5a26be39b89e28f5b21f437289e31466317c159865f215a22a48fb90dd101a210c2aa8039135e06cc3d642bd93fe28848e282bca8bb28cc6618a30857b2134510945d0c2e28cc6618a3124f60af28e2c84d238952662ae9498a38b47145195499a1aa2032a45c4892ae90af615e8a1ea8bb30bc4e254498cbe28caa1cc10306d1506e3b38f14a21349ec5164eb191963ac4446c88d162d38663d08e188c2f28a430b8a1c9d7f05b435443f187e21ab230bca230c2e28aa1f8c8b107e2203230bc617144d348eac88b06994b121c65246179442185c75f8a330cbe1f4c76e91088c2f185c51642bd8ef2348c15e4ebf9d7e216c06488cb0d771aec6875411855a202a687cd0f11253afe30b8ebf1422283c50b8a131f2e213450c4ebf8c2e216c0648347109a3afc9eecac11b1e2b3a957c041249f0f7c92752639676493c81ec04109031204085903c96db00ec34a924916d9493e01d86950212552c95d800f249313f406544818ffa093c24084fd0f2d452695d800ea213160439585bd091643748fb90ad1eaf246c7ab890e9d7f331c8848ebf1fea295a75fcebf224b3fd452c4ebf9d7e4f72884ca6115762b241c0879b1111185e42d80c92212236430b90f69d7f21bc8928ebf175944964378ff51d722eb4661828f17b944264ff8a31109a441e9258a32a0e322b445483bd0fa237627dcc4fd255d3af62f8876d10d9378e2ef867f1d7a28ac9308de29dd34f745464c0198022a1a75ec5df0cfa0cb447486811c87010416387e91c8e10a45a695cd1a7138d66ac938e915f22bc50d497791ca17c42ba886d221244d2457c9ff115e177c33f89771c5f21cc43b8ace9c1b526452b4de3945a504451949778bbe19fc32989bb115a28ca457c8db24cd219689f8c5a8a7b074488e815685272c6c30f4157846e08cc14981f6819328bc0648865145622bc9308a31144621340ab94bd1465055e9308a31144221340ab87731e92289a0abc1570bbe213434d83e90d3e152c29e854711ce0cb44bb886d1aea20cc1668de324fe37aa6f1d10729f614741b58ee90061055e473884d24c20cb42ef816302ae541c21148af8bbe194c50088af14262134a5d8a18915f213479a877512ed21965158a1b1446289c06488af109a28b450e88651465363ea4e8a3097e7212c6319262915f177c329884d115e1d8c0a0c141143122be6f18a30819328bc028d5270192014450d867f0cfa1a0432988af145620fc36c8a2114662fcc6c78c7b1459363e1728d8f151a31945354bf391d217c45f9864b1b2f0cdc3bc886c915f19fc32988af0c56236c4498eb51b2e502c5614d978db2390c3db86d9107e31ec55a48afa0e2194c33f883f05ca1b644578d9728164494a6a8a969b2f365c6c794551159) (ReplayFast.packedGroup 6 0x4e4ca1583e7283e1a0496f424b857a4f9415e824b077a223451885df27261eec7e6941f0206187c360c653103628ca2efc2bd04960f9c01e86810ffe47ec340942b283e1b021acc73718bd092ea2482bd04fe1db444683590bbe00ec1254359857a09fc2ef824f10220d645e2800e86b313f423195552a520d62408d2551bb1177e15e888d1021092e01f824f0ede0a841258bc50bbd092e1258d1a8bbf4fc4727424b8bbe092a446c62b1119204619c80410cfa13ec6a8862d2906507a2fac70713320d822efc9992872436219cc681229109fe15e885b0672239413f80510bbe22bc4ff867d0d020cb4721427f84fe0ce415e88e50bea0f541e980412a421f9c90788110ada19f441d82cd0816507c36945f586722c443f483390bea2c4619c82bd21f633aca908b1099d70ce415e827f1b3e33aa408c56d11ca4fec02d941f2a9a1b4c2538185102200c26cfd5cd1ee133ae15e90fb11ca54848a480410ada483c419427f867233ac8f8827e90c70d8c1b081030216569406248258ca6206e43788ac8edf093c68145f5849e1e44a1c8d5888ef09dc9fc427f857a0ce4a90847711ca09fc2fa881b07ce055443186d48beb09fc15e83392a4211dc1f381550ede3f842fa8d9f283d1dbe19c82bd2a4211dc13f83e7104a1b04923941e8d832ccca738fb90f2117d636082bc84ff0af419c90fb2a422c4419c827f0bea1dbc6cf82d08edf0af43b7856d00811dbe15e95210d83239490788388beb0ce415e90fb2a42452223bc76f06720af42fa86c107ce49248338477273a003cac7941f223e42da360c2bd067223942fa827f21f64ddc3608b11a2924a7a360cd392bc117d613f8339057a43ec47285f5067a2c441f381090c3e1894a0f86c1260e42043c6827106cd2c469bb9149008215b46b992e716214d2e5428ab914e6285c4fd831b13b917d613f802106720af487d88e50bea28c49a583bd07ce04240be815f0c3e0384316941f012242dc6ac8271106a1f446ca91dca6974d2c9bbc2d104ce09c41b0534ba29201042b68d730d9a4b9ea0f910125cd09fe19c82bd11ca1dd4999801f04fe19f43408041058a33ac198886d046a1ad4150883a9b4309dc0ed427f857a0ce447287752666007c87d827f00760b146758331046a08dc9a581e9039a552c6d04ceb86720af487d8cea99b3442c30f427f857a0ce44728775266643ec13f833110da4ddc1f3954b19b207340e18da1a83e36829bbc1090c3e507c36082cb210109fe15e833911ca1dd499990fb04fe0f9c020856d162218b4a0f82cb1ae609b41dd836084ff0af419c827f241f4e9c6ac4ceb946656f4518427f857a0ce490783bd11ca1dd43b790fb21de0b2c41a87d123ba288c5188a21145628a44378ceb04fd483e87d9148a3930a5441d476f86720af43b786810cfa01043d794f096231b4cac4861e8edf0af419c876f16213686aa6800e96232394a0d87af27a657cc60a84730ae61b342fa93768edf0af487d941b249245249e98c1527190ce615e885b1622014445789ff0672378a29eca411486292c5228f9714910ce615e885b00a222bc4ff832d11d2177c340867d0672007c8e4853d0ede36849078295272610a40c28fcca41f108c2108185052e0a447e687909b430fa43ff8da108411dbe5a683a309ea1ee4939433998d20ce40c385f5227a1dbc0104b11857a483c3158b10a90709247e68794a41f483ca24c2bd27cb50b4952c8db0d75483e15e888d16232c4432995671465223646d888d112d343e00f823696230af46878b1128593ba67748a8e9807275c4ec8f9713a92c4615e8b1111d238c4601915f08e6354427d85790da61b340c28863286a00c26a8d15f16664f949528620980738c4316941f1f9a0924a1594410c32312a588c2bd1a1e3544a418b110c52507c1248c03207e0f9ca159449241e3642601d5df2216440430c879496232ccc30e94f325be300c0208b11222209d4aa954839aa20af468782bd29060f9c9c987bb2ba1520e71882bd2a96577caf09483001e4aec0818fcd21b23cb2a41c4fd22be507c88094409807003c27e915f0c5211ec6c889a5180612a2706ce0d14b1517683283f69aa30af4687803d0212187c3128629283e442c9e981551aa250d4a165449a85609248808366a86b1c1c13b8702a85b28cc6c78a2aa2934924084954b2291492601d803d2491343e46d862b18a2343c8e683a1162e146459e86d30d9a539c2fa818896db00f45b654239b3252ba9eecac90f362aea9b7c2a10f2d4db65ca8abaa6a307dc11a489191ba22448e64e739ce60d9a9a6c83d10660a5c16852e18c6e2e8a93dc2c504694986014897f08b5489e5e18702a2a32f7c4ff4fd589c2137c28a857a9e934b84560453d8ede0cc429e4d93946e41444f24c5398d6287a15ec85105790eee13c83ba8ec7147423d435998fe4a9431142bd944621345158a21144e0d6415e8c0f10b60324518944911ce3d243b98a3310de330c3e89227059a4d440168f71077a2eb21acc84d06b20af49308763146652745154763a7ba0d6615e885b0192508c6298d93065a49ec473950903a6072c602941b0f5e1d8c007835900813c367ea804098a70af493d885b01921d9c602941b0f5e53c4382934d1e1a26648e28463256a4544020800f07aa314a9a6c8e70ece0b3ca418e4d1079))) (q (q (ReplayFast.packedGroup 6 0x33ae28e90cd1f9a1c04622c089169d2e26329868f0cfe213403980b1090224747f087fd03fe214c416887326664fd494486151102090c3cc879283ff02c497b86950d260104039867f1d6224743298fe103fe291e5028c89146d07fe329868f0cfe01cc758891d1fc2214c3fe882d124207fc8599422924311148e741ff8ca61a3c33f884d10a601cc758891d1fc220b43fe869309521a544d281ff1412248480141ff90a61a3c34984a9134a194c33f884d016201cc75883eb123a09f47f0882d0ffa1a542438c29108a1c5c0ff89218f3250a47dc41ff90e640e480188831ca23d7450983790aba311c25c81ff1a6120b651f873d98d62912058c67f10a6194c4904073909a1a4c33f80730fca214c0ec80b1164a2afc39e82d720ce2b2c9d3868f0d2a20b49fa8445188a360c52388b71711291e7a884750f2614547b4482d83b22afc39e8a711526121c52384a9142a33ac416473d94e21cf439789f9156e0b143d78e4d106d33ae2228abf14e2076462284b50a9e20dc62fc2910f2131163cc87af156e1b64378482d85b221cc5388a93134a483c55b86d90e5e212c99a8c450f32356408b86f3037233aa058c6930d2a01044d38a1f0e722874426868f0d2a214c0399067207a111405889a7146220b43f281d91d62317c3cc950d001e02045118653090e33c425a80930a9e017441b861b2a3939f60ee8bb0934f214c515482d90a62134347867f00e61a4c3f281d9274e40f422284a91b06269c3cc855194560d569468a28816340f422286930cfe01cc3f28853109a07649d390670d1e12a434a86531d624f941aa80b1008245a450e8739105a09f4ace8e5128e628ec5048f5d186e0c641318e7f160e2b9c2a88485096902c65578a7314be2a540208a49142e1ce42438cf104fa0c641b682d905f239f402284b5096e1544058893286ab181452c8a6d151e2aa45088ac1148647a499b88730f3233bca86800f186e11fc728804304c6243c49a835511f14f966c189a70f324cdc416928d15714cde4168ac0a07b1a4c33f80730fca214c42681d9274e419c34786950ca64fd481e9336a74f18cc944862f0c2a35642bb938d8f264dfe1338836a66f12a44d28351105a1e6499ad50d1f7335b40074f69852220da6b6cfb90b6501ce4268a2f0cfe194c0398eb1143e3f847be8c6b1ad926d663594ae80e718c403993351126225c57a81290266188c7a8902c80e718c433f884d0d1e214c758807327ea11144da8ad3239d26d684b833a80e73ac4318867f0d2a1a4c347865310a6213403984f51ed21804a6e8f33136a3c0484b813324a93da642688530ca61a3c34986950cfe22ec758807309ea13f44908f69266711149998a1e9ed340b403d808515ea519a039c631282e18042ca80ad12424cdc5378a4d14ca29a45028a3700821ccc18c836d05b209f473e82f91dba3b6c039892712361f542458f68a66f18c4a38902d088a2484999c739239d2486536892115513bf62f48efca5ef1ccc39c8a6ea5cf2acc5358a8d0e722f6296fc2cb039a08da62ec54f18b94a9601080dea53f072438252578e5a1ce453551c98e66472292ac8990062226c13a8704a46723448b7522782d64352907c5b30b5618040429226a4131fcc46a82c7190d47ee165823704ee20da8f8c32f223147a65088377158147263a58a6c923b234448e487f905e53a44ff887310fe480c673514b9572285c7f889faa2931d2c53550d98e822ada85bc2c9083e083413d50978df6016a848c8cf22dd20be4178a35148227948488a00a0cf23344b75039a8fe28fa7f0cac7155e31ac5394fb9a29616aa65ac17b19693cb63a2874713d13af61c082f89c874ad41b049bd937a286a718c1ed0e4d378e9f7839904d20d9a6cfc5a500b9365e0b889c69afb3eec7ea4b6d96da12040208d518d261fec7674ceb921e06c46214cd789ae0f845d591e8990b17ac92f4c5fa2c6286a601cf510f2d2f1697b89b8962313f48ff49778ff21e5a1a5c6250c3a04ac1a5447b8a3611ea457d5a506cd2246511937d0b79223612487b50f21218e9bf8a2890231e6c51447378e4620da2fac03f007a0f9a2efc24506cd17267399228880f213c112433988da2c5a112c84d044909fe47287752665092e3e88d94844b2144028c2bd10b609fc1128051115e27fc474832d1d7a378a112c2bd04fe17c41128339207230343b98575065a335c33e9209080e092a19cc2bd044a23a46be827f0be20ce41ea83d3008219f42b486cd283e55a43cc942a88ef23a42f88d9718d2321219cc225057a23a413f85f11b2e224419c942c867f300c4ee433d997a28ca19cd3370449092e2f888e90eda365cab692b519b217d41b0810308c6266401895631e59089615e827f0be2092c472877310da08944bb93950cfa425a112c2bd04fe092c3b988e50aea089419c833f0d0240fc8e483e686731dcc92b868108ed089615e827f0be2092c3b988e510da43ec2ba833908ee0cfc33e9135044a0cf406d8d370c5254ca112c773044a01043f4883a88ef30142e4424b84961cdc15e92a51022177c431911f0f9e00ac85b847690c718a427a94e7207e0f9c14d8796902338c42ef87bb283e48cc127878b29ce0f9a39bc73704962044431839d285920461258e312bc11cde12582bd04fe17c43bc833110da3bc446d942c8bbf) (ReplayFast.packedGroup 6 0x1cc426882d28622c921a8c02d005636443e784fd297d02c65928eb10b6651c427a84fd17c61a543498073109a1ff445b88c5167e0d4403f80b100610d462d9805f0b5617b440290db001e04b4a14879918360d0c2118a2f199637a41a889ff20063af451a4c1b8ee24b4a59fc8c5116e1ff434788531d6216cca388b5723e613d427e80730b5617b45f186950d2621344168b3f042201fc1618dcd0062109413c94ac980b529c4ff4b3f8b5617b42d98259100a2cfc0074bef99962b544ff8a1b229e28c259fc02b167e50a25f1c84d0c6240b4758947109ea2f8c8978af52bb12f8e95f8211945e286c4ff821114392ece19a8d8a96db2f8c7a74b57888236ea585c5070d4d2bf67478ac09293125c221482d8efa4412402c5ab219216ca383ca27138a480450e445d87b21ff446440b19f9a52b2039c84d145e01cc058862716de2bcc8af861d09ea11743f289210afa20143d794c888bb01cc058862722be2dbc429845d0e0e20b40cb89490c4e20b4039861d09ea457c5798b6f094a2c2c3fe8afc9617189c9f04afda9923f343808101218120b6039861d09ea384caf087bb27e51c1e22e80730162189c8af8b6f10a61c1c0cb882d129343bc08387bb253e003a416c0b10c4e2bcc96280b100e6189c30e870716de11748488af309ea457c518857929921e647e68afd18351c1e03980b10c4e2bcc5b78481221d1176058862715e601cc30e84f50af2457c5b78853109a2b4c22e803b027643bc083914504aa003c0c982470e0e0b940e388b503524d94515879103ba07e43cc8a290db21bcc8c48bb1037614d44a4891b0fae28b2383c0730162189c579861d09ea15e45b7845d02a21b3c2f4915f28a63d3a22ec0730162189c22e8804816301cc429884d01621f940ec8707161620b43d78c051e2a429c6b093e929925572585c03d124218cc944862f1ab23a0c2bb883704ce09c41378b012805291e741803f09f6370247ad0b9284d1c1e05887e510a621340ec870711ea01cc416803d124218cc944862f1ab215dc9bf87909243457c30e861f09ea03f46ac948491eb1ebc6028e4d0e0a1e4441b90b9058a2662416c0b1191a02c43838073100a18cc9448d59298920168af945309491c1e03987e50afb2234709445d80e60cee70984811aa20d3c95740b190aa214c05881ffa5ee28aa058c0b1109a01cc22e8853032e07fc19d91cf088a3abc383434b820e189219dca2d2472286a15fcc81145107fe4268073016211744298197146218c419d915f28a64fd2058c855016107f62ae90210c2e1b649a28e250e260a049c840b183fa0fac22e80b110a601cc0cb82bf113e0d2c2be87d10082269c97b8805148e4bdc09d87d1032e165430281ff105919e654593bd154d07fe97b959d295e3d742ae8e0510123d9c3cd87a113362c1c4a081ff0aba20243cc8bef0e0a121c24281ab141219e45ab86ad063e05ca0ffca8d141e121ca4581ff096920b63e88a3f147629142438bd9277a157425a883f227e2902402caaf14e62a545638487277a15745f78ab88afb11741a5884d0162214c03982bf145601045188a4725ee332c254857d143621cc6448a13141228342ae8f67090e12d4222880521663662402c9a51412187c6b69063001e08ac0c98c4310950d2e039885315e613ec1a5862f094e15fc6b741fd90aa1174058916910a611744028a2b25ee23d409d87d1124207f451f8a3b148a280451a882d17b2386432e883f1a9a5262490c45d016228c247ac2bf1616201622e80b1109a23d403988531192215456a83bd22d228ac97b8a31144e53a4a57883f10e628ec5008a3517b253bc40240b190a601cc0cb863122de187c8af861d016213d448ec0fd15ea22d4a42445d80e6384c1a7845d07ae0e4c68d8b6c88bb01cc709834f057e213447a80731c260d3c22e87fb255d117603988c907be3b3c020434f8c621efca9142bf80e6214c426803b09021ff40cb8855069e02c422e83d912424a2415f94ad04861eec3cc82a515a6077448e8a7324de28da48ec03b032e02c45c4891d110220fc4398717090e28ea5c4ca4324de2b02490c0730ffa120401d803f22be187430f84a509ea33aca64445d909a1ff4039803b0902214c0cb8855016209f447a8a2b143e232497b93930f32117449091af22c2286c8b18a5514a23d9c330891a924320b48b18a1c88bb214c01d80730902065c0588a30869f120413e8073069e48cc22e892114de29cc5328a69146e198432e89b592363d9a490c0730ffa0d3c1ec923310a6269c97b8481123a28b43fe83d90902248494482bf295a090c3dd82a51b32077451d8bb3148124863fe8481007600fc039915f0c3a187c25284f5088a53243cc90390aba12d4243952e923b00ec54a94e5090e1114252928921660afc1218ab91cfa0a9222eca1f069e01cc9198fe1090226d4ace434f909a214c0398481032e1ff401d80b111ea23249c98799183628c2058c631069e457ca298471042e3aa2039c0730cfe1a4c429884d01622c9422e8ac503b2482222ec84d016229c433f8aad0ca631aa0ffce052006244c3cd897d08b902c6039884d0cfe214c34a869301620764904804081631a5434980410cfe02c40ff80730ca6120448e8fe1171228dc43989212512185444087992995248634792f7109a19fc429892127e9)) (q (ReplayFast.packedGroup 6 0x2c920c7c2cd106902c603d88d500e62c0c3f282c707b2176441d8633216a16cc26585ae81472c9403d80b10902028c426807300f6043458187e520ce4d4c45b85d9011244bc2d7844508de132c4198cd30f320d141858a3106d6446c0d58883107e21cc37b8a40820f356401882c11ba9028e03d8b25014602c694486151251028e03d8073109a043458187e501461764788807b0fca01cc581884d021a028c2ec906705ae0ecc108846108de1a540c7834106aa214c007950d0f3228a451586d90162334c16281e9099e08d2058c0b1020d17666ac8031058220d22d1c82b18bd028e0518551909a28ba051c69500e601ec10884610b46063c83382d70766154445f846f109a04343f285d910a6028a2ecc07300f62c0c2d6cd591b51168e94d8f11200e003a2a8cb0310560b04a868031001e3c440c78354842301ec10892890c2a24a459240a386820ecc5f7805f0272186c3cb829d05321e6405189b286ab0404776421185ae213410842d785ae01ea1a8c42501a2108210ac01b218d084e0f6801b046104363ae81d8820f285455b8abf18e627e2058c82f2295028e1178d27054901ee03d867f00e62dbc2f280a300b23a7a051c07b0cfe189c30e84f5109a01cc7b7909116de457c57985e5288e1114051815110a61b4445a88052909028e020803b0ffa0d4459f407b80e601ec237846b01621544429821501020d545f181970b5a04342ec803d020e084c30f91fd00ba168c0518d7d19d600722ecc0411b121fec5239288821b01cc03d846f08d602c410a855106aa04342d6c8c10f9d0d5600486311f0216b210ac84d00e601ec237855110a602c42358461042a1f441aa800f0426091c0e381a903ba2d5a1aac07b0162154434983550081085603d80b10aa21a4c039846108d617641aa88530082493c007821310aa065c0158247038e2c4c184830f03524d942d382151af91a4e039846108d617641aa846f007612043fe800f28521f3c13c827721820c3c2d4861e8bb301cc4268631246657647e1935315ea003c044830f0616070c1a24551816201cc03d846b0d1e1a4c34a8551010201043fe85d9253636f402e861b020200c46ef88c184f209dc63c45d9a51218546218dde8b5b02040398631257e57647e1929b031e363457a4551964a01cc03d846108d602c426986950d2611bc42687fd001e50a446087cf04e609e413b8351116e231488d935328620c3c0c5842518ed134e45b9266816302c4426807b088a01cc237885317c61762086cd79295a5572058c55101620024039807b08de111442686310c3e48cc7c094df253616b402c88531e66134c08649bd8e8e27da416c9bd1461154603d844500e611bc3498695008212042a8884d10a6176656991a48aa31a4c058869500821204329800900f601cc4268631257e4a6c4298a2f199611bc318844515aa15443cc889b00b60dac08685d909a60be402f8f328bb3284c50689c322b6280a086c341145e2b542a8879911360dac942815713fe20b450d40b1816204341aacd5116d90436039807b021a0d54927846f0bb1084e109955c86ab0434426807300f611bc4298461088a498c007804125861ff41aa8790923b0d0c20f410d80e601ec058846b08c218c48b7861f123a0432416ccc50f0b516c514410d816218c430f807b10a601cc235846f088a2134086812911361e642a887848af74a34515410d80620d3c08640b1909a01ec222807308de118442980b10af61a543498b250ffa003ca1483558f320d543c2cac5156e32fc55f435586aa2bf22bdc69324c502c6426807300f6214c34a8693257e3ac4058882d258a18c4222846f0af616bc230878515ea52fa2bdd0db145228ac44d87990af51e16230846f088a169c2698ad3068228bc0208ad51996063c007824d28521e5c3cc861b02720dac57181ab17e2286c514928d0f092b8e37c82f7141d20b6426807b00e611bc429844500b620163cc8a29145615ee9468a2e816318c403984610d2a1a4c7888af5112622eca5f407b80e621340588805251218bc318885300f62b8c5c4800b010216c42eb8c39032e50d46218ceb0af61fec523457b8af612ac4164ceb839a52cc63c4c43a2024a0a61cc4811aa248a25c4c85500e601ec57180b1100a214c318862f25122134621819716da50d42bd8c390fa22e2426c85a519d52e26569847d171133aea1a89a509ba20b400781cd048e0c3410a81a8971332349d78ab3157a1e6c5c44c8d95722ed45604c39a51218ccaed800f0956071c12384d9162630e2621c63117c71204045407b81622014429928900f6065ca1a88050c6201ec2ecc5d9146101ee058880500f618c40454b6d807a13ec8ff408b9aa24aba03dc8530c5e4a24039803f007612043fe857b032e42cc03d808b001621544d080a9095618646cf84d8811700fc01d848100f6065c12187fd00e62134588808b001e175ca1484ab04ee09cc416952503d20f641a0822e80f7065c03985ed0b62136403d8b1110aa12aa402c0b100e62134579915f0c3a187c27a91f3100a44bca898f3f00622cfc887800f10a6071c1238197095639bc9b281a909ba077410a911b27121f445abca29145e4d145154b3f80761204086480581622db403940b191823ac4347807310a602c49a9912f2a2616cca3884fd09ea47cc5ab8031281a) (ReplayFast.packedGroup 6 0x9bc133827328fa0cac9b28b01290e4b8c0b2495183a61c121afc0650cfe181403988530e86065c1b7885506be03ba4a6c743143524868068599296211147d2870290ff0dbc518474386de498a274c0650cfe13a433bc03f0ff607c427d87fb00ca19fc5a395d10c4a576ca19404d9c0a21cc2c0804d1ecd13a603288d310a628b403288d7119e498c33f819700e6181442a80ef8d46227c5188a23143a286c515937d10e60dc439991631c0a3d9c7b191710f321e6c4c48a29009a211c17082df16c223e427484890e06111421d404d9336254449a884b0dbe1b8447c8287009a3b2407786768d771d647d845ad839e2d2a2a8c9e7064e272226bc2ab1235133e8b08cdf10110ece3cc888286df019433f8be886ab05ec57b434b8ed215da032c84d00c90316a0380c485ab388403842c1950a2a046408a7c80cb21540324211888a1682064ca45148232045244065945e084435d80650ff603240f8c4fb118e1e5c5b6800904a501960f880650d76288c42980730422065c2d68a2083e3019435d93d524621aec03293d5042208a40f88a9514760b5454641f190a6019410886bb27aa08a47a4818f07d607c492082c085ab21cc6408a2c8583019451841f1949207c462a422991aa08a20f8ca410e5a52c452281230aa103760d381f080cb084435d80650ff6253427d84d7099d019651182110d7601cc06e87f5032e01943db8703088a316c5104065929a08444d680dd0fea2b4c06486bb031e065c3e88a1d144e28ac5168a1b008228a424593bd231204ec36c8a1f03ba1c4c23e82c1077e31bc0f089e300ca0c4c16a92da80cb1e7c2c08de70db2522c245836f201e536c0328c54858308442c082c1144e28a46f3813b145a2b9c48f891b12aa0ecc1a5832306a90d2e03989e303ca17640c9834b001d0d56159874307f61e7c0b78b06858332ac4d240dd8d76032410880dd26c2063c42981970956309435d8211032e16044a680c907c23f4c312813b077a26b40398ad3143a289c5158a2d143628a42458ca51bce287c2ec84cb15b6278c00883550566078410340dd842225344d686bb00e6032442984cf032e13f42558a21184a2b4c5158a1d144e28b450d8a29194a287c06e85d9058227fc1df8e288d77084403986bb24c61fec27d8af10c4a464c0818b288d77032410886bb0ff62cec020924902124aec0078e9b16651aee064821110fe010427d8f1d0d7523066bf91e4917f404c71942d580360b5232ec1d1065e0c22245c48b0cb922de40588092022435243fc10907be336431a861e8cbb197471b482f8e961d344f4482b8356201602f90548fe71f3c56289bd15691f3e6d58f7713f11bde2408ac50d2b2ad43a28a6e8903120486c8a708d2729ec5758aa681932134064468f90aa288a064c8550192288a2ecc3b523e6132c91d84d889a700ec588800e89031cfc8a440c980e6084406488530902288426981970b5b28c4a02886489a7084424080c909a60f749ea457b9706286a269c18f10a61204064827d15a63d245188a272962403451485810db2564c5b084d3145a154636c9593172a3204ae9826110e6408a269cfd1282a2c221d9d00d121e0994149c2610de507665a581cf00610326429821103b203244a68a1c83b31fcc0ec83b28193214c1088481032e032401d803f0ffa1edc6b094ad2606532414940c9945a09f403985b710a6063c2408211032e032456987fd144e0b04515858107d600ec01f84d30cc2197450d8a291bce329450f80dd077a0d54189832325b6278c00d8cd681bb01cc26791f3076a13f427a84ab1f86132c26c85fd01ae037418544d384fa01cc2db8853031e08445138581032e16f476e847d091628a4a7086d91bce505457390d5160e1e7c3788997101e11144f1854f24790d561aa8ae6858328ac51382c10cba19842c089ff15ce546c51442c18b020fac2de82c114350ece46683b3052a20d49708cf4899f3c7446444cba3e64c6a1d9c7f3119a23221b7c5811bce0d5680790d5160e0dbc1fa4211964a1a3c511818f090208444a68653144e0fac13e8a31143621cc057ccef18aa38dc74086a70d52149c0574211842212049ea433b8e6628b2160c48b058108460c7885304210b5e3db95431d51084650e82110d1e288c03986530d1e09f424080c91436289c515848b09a60b067408ccb15aa27fc1b6901905f239fc76d8932842301cc329868f1121063e0398a20820f108421392b5169a09e409783b8815f04fc0578ef681630e0c58440a3a4ae29b43a28ab2811715742418c47244e1ab203dc7651c6101ce039807b011619fc4699582811701ec3f28073109a043408386332512356404588d5031d022e083928900f61f943198d591d06576c05890670146022c00783b70f2242e463c408b80f602c4833808a8147041c944807b0fca18cc6ac8e832bb602c4051884d00e60434581906706760844007948510a628bc5dd879103ee2b5485c826705820d04117887f14610b0604e91d484232134039807b021a02c408387e5251218cc6ac80410ad613ec9c6410795e602c4051807b0fca248402040b180e601ec58180b10c6616b2058c55100e602c403d80a30c3e457c3f28853090211bc222803b27522c0c2d781070202003c514950d0f3215ea058c48100761294051c84d00e601ec08680a30162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c988804081871a64026869e813f030c04f40c9839a055a061c09d15d62ecc1d380c3081e355a061c09d1766006c19a80e500f2021c5758921001e05ec24980410586125424b83a706a2234446e8858813f006c19a809d01ca01e40438aeb1242003c1d38bfd013e00c40e68195059247943b281f701570a8414c907a813f117c26f84db0eee1594a9e85171135027619a80ab013e0e9c5fc8309017a087c04e841e813f032404ec09d0142027c45d80ab0ef200640618aeb021e0cd400d885515e20b0c14f822d032a070c018800f08be13ccaa74af180820fa424c839106ce09241288031001e117c6c24aeb866a020c51ec1811ad5032604e80a1013e030c19a801b019228f424a84db265a030c19a8aeb1ad606043904aeb866a020c05e8aea947b003c0e193110082126426d85652761032604e80a1013e22ec19a801b019202f40c08a3d00821c8422f800f03864c4251ec03f250e003422f81f71367065401840c9813a4ca40558771274611143bc88bb014200643bb80c3066a006c6b5805f01062bac22f94870326070c988804110aa300493589b311da108c1c8859d019221142c1858515462a7c9938f6693671a0c578409d8186027404385b126a6146c99f409d917602ac3bc80190eee1dc40618093066a006c04e913d02ce061c05e8bf90197289c57e8a27136628f40658a95151226b64388c808197170423e8c5b1a221aba00cc04d00310276055877126921ddc45d80c301260cd400d803d007602740af817b02c235ac02f808315d600bc4d6847d098e12ac2208b110a3e032c671923f180217042ec40cb801a49cc0658b8d0c8d2c469508b0395ee28824d6c15f15d6017c04989ad290e117c26d856f0a2e143458149ad82be2bac0b087710eee024c0068af1135a136c8f9851716074a845138af715fb29dc8368a7895ef2bcc2cd49ad9242003404983b518264a84ad3836b072226b2579c5830b022a22578c56f09b6304c367492183860e9c9ad40ab9176030c19a801b015600f4050817b2382467c490800d23d924860618335015605ec6b58083014222ec00d803d226a05640af94871242055c26f81cd060e1104018851906c63c92055c20b1176030c19a801b010e01e404180bd15e2521c49084df092a02aa578c00d038644745f88041015612648f54921a90e117c5a680310592248245dc0c3066a006c3b28ae315e2010424d88bb00f2215c0554af18eca0cd400d932b018602740af817b001e35ac24b808309c2137c28a8aeb969a08640184ae383da0b0c11a4ad58936291e2b284dc929b50042368c9e818725343b280c3041528f654f8aab20da2a424d9ca9b154e41b4546494d866a030c4a6830a8993132401884ef0a9925364a6804d00360cd44de80c70bc617cc049836b074e0e444d989ad059e23545ff91e317a60f6c5d549b3809a1ddc4d6d4b1152a2abc8368aa2929b006c19a80c3137a178c2f685f3012626b44a6831106d60e9c1c889b2937b1dc48e049b3998e53ec8e949ad859e1ddc4a691e4932f0cd45fc494d83a206ac2f185ed018617cc049833517f225343bb820a929b17646008cc70b0216fc8e98eab26ce4db45614921a6a2230e01f803b058608d45d5841e91770cd400d8d6b09c2137c0c085150e432d3499080308bb33ba454b420b866a006c185820b046a105c20a8d2d1ad6178c390885900360cd4185820b046a105406f82c322322fe499f8391061a070c15382cf07fe105c696919f1ad61c8445d80410bc602ac00585d91b7641aa45dcad30be6178c049809d02c22164007804d11924cbc21e84410c8e1f4423e84c50a421e646468ad31b46202c16085c115211c8619a830b0036082c11a841501be0b0c18681c3267e1c84020809d1176003a390c49b0fee1c9a105c335061a070c1858391267e2fe400d820b1242488c6b585f31186214c0f687210e4a4cbc00788bd07d20104213856511da137428e8dd491870cd418681c31185248619a830d0416070c185933f0036061c0bd8401083234b449080e50bc625340fb803f0542216402686991191253619a830b074a0e8c1c88ea30e422c4a490c01b018e24840f6872500821594270492183ee00fc1508d391faa1744255800b0155230e19a830b07460e4475183a503ee0a8458945d9866a22f418583a30722446400d82cf0586105c20a80411a5a467c06f8d6b0aca172c2f984dd0bb2147493948bd813a05ec69248bb892e4cba030c31f05ba018243fc7570e05208e29f854b0da91db61968dd28e871db4642467f874e237444a46778c7e3f0a274c30b2242022492e44d395f616721f0ca1b200627fa1b7c8bb117a05921afcfcd0e12074c0e592730a2200c20cbc5a7024e096457a948c831f18c431d8a3d0cb228fa05fc0bf0ba501ce80682f880cb2a1c9ef8aba809b213451780650cfe19dc274804d00ca19fc039845d104628b2039c4e9009a019433f88530e86065c0398a2d0fca232478980ef21de507ca678bab07c2187c14d82952726040441d879909a615d451581a924ae06ac5a88a2881df1ed46ce8834809b13a4039836f00ca19fc42988550e86065c302887f01de4f0c22e894d06be230c0c78041132e28ac5118ccb10020194351889f0c0a160449094890099265e032867f21de05fc22e885300e62d3421284230592) (q (ReplayFast.packedGroup 6 0x35be2c1884a9aa317c46a84d6d8c763ad26a8c7731f7931a663488e904b20cb44364c4d8f82313268ec4e70c153446015824920f534263dd924699eb121c5db4ceb826e193a66fc5e91d8d336631c8d1c99af2bdc7a18aa2994b01ac2cd4c8d86524462642c08921e531de28d830f280e16a43244c67a26a00f46ee86cd0daa04c40c44c5fa20204dc384851b087e42fc0184c39865252aa496cd832a3d17de438858320a622042cc82650246142c4878905005224b44bf89b11872317c03882eb0bee212a62fc003009245aa61cc5830b32142c22a87a8984b21c4001804726763e1c297c52f09cd2fc64388be897df197c32a8be994662f8e0268a24978b28ac5198b898fa632ba5b6c86f0cbe31ea5abd09727f92cce2f38e9e9373160c59940579372015c5e24b3f8fc620da599ca7b0d261662457c12b115d2ca6545858114f52c96750804d15e12c4650e912b14612bf61b3836102b640fa579c3bd06c226ea578caf115e629da4ddc9bb14352bde539845515712bc65798d0895d716245124ad5939e2a2c6308a5094f300fc16840f981f24f22523d00318ce220a4decfb523de0d8a4cbce61144d25364378db892432c5c1b148c1944e27fc4e28a1d1df2286a45ed4a100611cf651f873d146d22ee3ce9186903f225c3df8ce284b710ac24641fb96a2202c8cc825b03f63eca3bcd0f511360e9c47947378d064bb2391c89511260e7c671469f90963e6417f82dd11f20dfc48745f79fd21ea2276d1012179132e23e91e6898b3a8c9b7420b82c2030a0edc907130e160474085bd1266000c2474195aa6254b2065c49708c61372055c0311132341204fc01b066a2b8c04e82cf267a4794020817b013e00ac13b826904ea073c85b84292716057c2f680df012249e40558723098a47ea055c4dd103e1e4204fc01b013a0b3c19a933d23ca07ac04f817b0062076c05593b5092e118c26e80cb06aa10a40af813301bd032e414887e81570cd403b88bc813f00b4017857103b611b45e1873709b9027619a801b013a2bac055876515c64cac0ca8031013e0b3c99e91e5019601040bd80df00f213b424b93b4819715c456a87ed0a3a20da04fc09f0bda2bac0ca8031013a02ac00d83350eca2b8c2f980cb00f222f4020894d1a4a126c56a84cb0a3a082c11a85f707223a8c3c9801b01561d9419a8ae3019601e445e93088bef0cd406580790615082e20a830a81972bac0ca803101560cd400d87652656032c1058497001d082e055833500361d94995800f013e006c05587650bda17cc64f84cb1291065605587650ef102ae04f85e30bda17dc0ca80ab066a2fe400c820a8b7713cc3c7420b80be2c0a055c195074e2bac04f85e30bda17dc19a801b01560b241618031132e01e40698921001e16ec42c88d107b6108a055c19515d60cd400d8235015615920cac09d066a065402f8d2502ce006c4de809f0bee178c2f9820b0eee0064513869f152a2fac551469f8d5237fc512865510e2320454845bb88be01042498a468417065402f820a832b0cd400d89bd013a006c19a819502ce037c03c809f0bda178c2dd847d0d3e22ec5758335059e1ddc8f184ed23ca00349da469f813e178c2f6804d160516ee04f85ed0bc617cc2dd804d144e2bdc53b908914f116ee2f185ed0bee0cd434f81dd11760b3c8f14195813e178c2f685f30bee0cd400d819508fa26f42dd82cf23c6077434fc69f15262a3c66d8a8c8d3f1a7c62a8a828d3f315453e8cdb14fd065657588c1032a00fc04f85e30bda17cc2fb8335003626f434f4aeb813a0cd404181811a49230619a801b137a00ec04f85e30bda17cc2fb869f8d3e159416785bb8b76013445dcc0118aa17622b2c3350036230411a4195813e178c2f685f30bee0cd400d819500f201044de87210586159434fc0190b75159602080c3046a44b414c85650ae220dc28e84dc8acb16ec2658f8d0f25065604f85f7032a159400c8041013a006c19a80df0586230c18391e48acb027c2f185ed0be616ea276c33500364b7c2768030832b006c19a8195013e178c2f685f301a626f439085650b77289c3548af71be915962f985e3018617b42fb801b003213b4265800f08be187428b84dc89db006c2b884dd0197117c007409f813a0cd400d80e517fa2bac5d9805f010e01e40b3817b013e1a7c065819509da159457885bb057a006445d4af1819602745d9817b00360cd43b28ae3008116ee2dd88bba26a137c7ea851525be00c22b2c09d00360cd407280790d3e2ecc0bd80cb032a13b404f8167010e017c5758bfd001e125c22085650b7602745d9801b066a039403c8aeb0d3e032c0bd819509da003c24b844100820b0c89a8157046a07348968299006214643c94565857a006430e91f5226913b675285d281971a7c04e92ed11761a7c00d8335013a03940438aeb17fa032c15e801915e20b24018856509da51442714af19176027400d8bfd066a039404382bd003201e4575823523ca068c00781cd09264cbc01848bb95d6006c3b2849b09c215940188779839a0b248f240cb813e02745d9816700360cd40728079010e017c5fe85bb0ef247040654779866a006c167856b046a479427081a30926003a2ddc7710eee032e0658a270d522bdc53b8a790b76422234fc09d1766059c00d8bfd0ca61a663548a26832b) (ReplayFast.packedGroup 6 0x288c4288e370b7e11f404985fb181a44122fdd2a50bf5191e09b934d0c8e0ec215ec851109e213446c8893112a04dc43080311f862dac58b82711376332c41a87d1057a18ec3158af123ba37944598b971c022a3c3348a9c972f2e5c54d42bd91b220d43e8884d1376214415e8de123ba379445942bd909e23644b782bc90c31f043b388d910c13ee61ce905506ce01640938dba9f6b061c47584289f671da48e24f8d858e0f642134ea18a3e44047504f8b99c60ea49174f818dc2212c0ce871698ef1edc1a482d718ed3dde471889c9bf328246fc865f009a2862773c0831dcd3dbe00691909ed30b4441b4da99ed20eb41d788991b513da64678f4e9b53338c8544c7798ee226a5aac07d061d0d7e6d487b721ea2d8c5aa813706bd3d3e44a88970f9a338a7a4c07d001d3cce3e68950983b30749a644bd897a4d52788c6891e213c76971830a9e271d3c82849038f5e240a169c42308520a541694f118d16010205cc54702c2010203ac0b90176011403a4f0fa4b2066a34fd08d05f6426417f82dd06fe3f5a18ac315036e1cc436c8c730dea423417d850b089e210c424869e9df33c943844eed8e561f54acf8808889b23ec2268b069dd31ec451887e522ea28ca767c7910a8a1e526f9cdf30b793af658b88d90c8643da758c1211ded07ee39595010f3e07ea33bd0f50cee0cca696c2ed16a5232e42b906882b70d9c1b0815b07cd191e20386471a5a232c46c8a27145a28944278bc49a5b214451084070c8e01e4696884f1d6134b669689c513fe30bc5114eb1945628847588a1f18ca288a758c84d1466101c4cb4eaf8cb228ca752c87511593a861b19563025600c274dc5e71c6616bc76394609d1f4ad41b14e7f8cca26d273ec583202e16647b9806b00c6415a737c25106cd0f263ef83c911551d8647587609cb71b7c72d4c1b88de306a26cc49708c21362730c04103de4b0c3fc82a49c672fdc97c415382a61b3a5c3c7050e06074c5c34e31811218f42d74e2d84ee075a715c759223136ae4408ace9b4729a432c8a74993f2aec553865915352c0e2c18a208e4b368c441471d82c244f234ac3d506c1144e194830a853749b414d953681f303e47158af4843f087c21440f9874e0ca407c8513074e0ca418580f909024bec5e0451397f20c2403e82770062147c5e040f99116238c46883a709020ca442b830b0612017c971827703862c0c311861f0a261a6c2a18dbd006213f402080f9001d120645e87bd09011286471817f245a108a24fc75f059e08ba240c48107220dac45e851f0a2638b43cc885328e249ac4418a30890322f428e851306520c2c18480810386003c221871d109e22f428e8c9f06523f2c28989490a3e16ac18580810612070c22184a1003e2b8c24f80411c62214c23e87990e4a066c11a82a7146628bc2408695144636ac40590cb153d36ae4538aeb0b791a566d58a228903120434a4e31909e56a430048bd8652374c5a688bc9c5b0ca4185933f220214742d94e2b805a3f0ca7a406580ca4d8a714c7e30f6620dc710c50d0f1d384e3d985731065380e95a83d5084936063ba85ef1b0137fe4718b6b084537d60268a888637273c4f68a6514ee0c6c5464ddf84ce0b4a6eac0890061373666e84749b1717cc00d8d8a9afb021c6b4c5e9089500060d8800121320bdc0918e2a9a3f21dc43c8a5394c201345294c798ee247c24b6d28912d92f96454828f11592e3e19a8b8e8e471dc45dd46418e46226432083a1112d2b5651990cb1445237619688e910d9236e9ca94d7010e52dc5fb486b8f6e218644987030a362f9242eca2d14521cac51543339f16225a136ceb519c61ec444a826b1645023628e85aa80f3023468f83bd04da35a446588dd11b601e44288dcd15a90236430870d011a002c13688d91196237446d8079073a38b4435801d10a20ccc73983631e021edc42e885f07ce1c0c01e8d7d18290cce136839d011a0164199486190a221847014ad59bc22b52430cdd510c221ae046826d073a020463c830b03a621ac67285ae90c30e7403c826d119635a4519886106164b8c1b183bd1b55375613688cb1ad2347c1de8dcc9ad3023400580091ad1347e0468009073a2e3402c8d1f215d023613688cb00f20e74046886106164b8c1b183bd080e21445118dcd946636ae8378a2490c32184136408d811a2f1c6d58bc715ea02242d74dab84da0e744358daa90d316ac2d7851d15a102361368079073a222c6e090b1011a03161248ce4811b03140d28269011a04d4199c861061502360468031061642bc28d88690e0509b61ce8897066609b46e0c631080d0cce1ce88971b5200246ab802b026a42ba136c39d112a225c28f8da9216209b46728031018a04d40d290ae80f30e741998fcb06120c2c203808300f236ec13480311b82225428f88969b830e74199830b01063f2c20380791b760c240d2826911ba232c6e0803b15ea003c018803d11b213cc3c7884f0ffd37060878e7307ce0d8a6ddc39d256e449a6d5c7bd09d136a61ce8b629b3f19648f04d9d907e210c67386f30dea0bec0918265204d366658585988ac7004c2b14d918f6e3c3a40fc81f0e4536363088505110132462c486690c1232442de47938fa21e4a6c5c5750eee13826c4c2cf0eee341a6c2c75f2145207e58c881e9aff21d46bcc66918f5))) (q (q (ReplayFast.packedGroup 6 0x44bc39f86f31cca2804b0482f911e606e41f5838d161625aa74cc6311d311de63188a45107e216c22290b30ef2226c449805b21622804b04836b11e6339c5b58417035611ac238801f046e4efa859c79900fe290439f86f0a1471a8c6f293990c62291444f8841107e216c85185b3235616bc2228a370bb61d2c2ae8a3b0cbe2f3425d85bf02ce004404980df21621e6403f9380a163226c449841311e5428e318808528e22bd427a8e99a6f23a62848c5372121425e2ae8c49101e4584848c285123500d62c188710c1a182461280f5006a139a846c1cf19c541ae62d850b197941463ef9050a0cf4bbc8cb8b08a0c71e7c1be81b91f562be2676c3c719d9415e3ed9051878a22aa811d06502e5400e33296029f4b19948ac45f78bee405a7b7c2dd00ce0bea1adc841108a21241ad444d9d5a1bcc37881b108993c5e5148f0f8e7e28b2776cfcd170d3bae0bf86d29d3f17942d544af895e16620fec72d03f93a6e4378eea855339ec15443e190de0f820fdc02703f51cae395951a98ff1b6477641978c62065a2d1c04d18fd0f2643b83c8852f0a5c2d140ff8e565402048c7e31b8901460268050801f03fc007407780ee003a02cc059001d010e021800e8017002c04841138016044a087c00b021d04560058114814f002c05340098012043a73fc6ff09b5393e2c18f728a0f160c283859897cf021431e8be695472a8c5578655152938be9358881146136be5528a9f153a2a6453387d3228d2dbe8028a1e96ab22a4a0593d0969304bc0928e6e948f017c80b47fd910a28c2255c00d09551fee31e8e9a86df1ff43fd836f00811b0642686c0934b072c0d446c180fe1edc3d788511466289436089778cd2288a4b6d06f1445247632c8a9c91b327c432c89ee8dfb274c32c89d08d8349ac83444c58852408c211440798f62b02190c3bd0845042e231832080ff172402687b70f32042c03f888087c331ec0f8c66316fa39fa03ed41f1e1d017603e805c8203024c5d9407d8f76507c7e694a50cf601f430f84fd1d09023e88e8f49061501fe7178daf14910176047804d00ba216203ec08f00ba00643dd941f021601347e687b90f6e1ebc3cc94a50cf653cc92c878b0c3e01045688129024a494c4778fcf020207c41f081cb00fe153c36785dd00f90f860d48b4f053e4ba448e41f1838a531a080d25311de54fc2f086cf0a9e15e403f83351ad501fe9e693cf290201fc5259003143101fea2b89e514861f4c96a407d801a2d247b79325035623649e793eb199637a4636949680bb1edc3d7810b00ba01f427d878b00fe01040f7804d0f3206a40e581c507c101fe03e87bb24b101f602e87bb283e042c03e807f020219f40f841018336010203fc7f71f4a010203ec24d12ed01763dd941f02163f3403e94eb080e003c080807f16de3f3c6de805c880f13f4234896c80fb1eeca0f810b00fa003c8af84fd2a42194c33d84c50ff2101c4d290970e4d01f63dd941f29e63f34080861f0c461e1c3db87af02161ee43cc8a4721ca1bf4026810107c201f45aa86c100b90f861f093cc948f0404a0f861f0d020104026867b0ca6291c03e805d0152060c09c86c186d61a0433d8653009a1b046d78882948f101c39381ed1c9e4faca1d84450b023a04049828900b9101e23e8890811f1eeca0f808f00123a6c203408f9f9a023c427822501122cca474c041258625da047cfcd109e0894a758b331f9a04b43dd941f29e6042c02687b90f6e1ebc3cc808f1e2e179c2bc86d711d228cc5238a17241a280a523d399148e28c2360ca95012602a47408a850bd23a7a085c5c90216414402686c0a0a33f3408183bd20a20dac1b150518b921e644444b71a0ca3bda40dc74d13d50da63c58369077a206a2e4c7b71461042e7e68103021639bc09b861e82173f340818b710f761edc9f1810b001e440409a85c882174f8c27d86250256042c01884eb001d40f62c08b929b77061c2f986ce8e6f177439b4081826a3394318808104d236ea5e0c3a71782225409a8af4a00f16dc3518655200e4d9a81cd19d0a3e2252813c1d30155408e14a92f2815f2f940575019810a18cc2d75007809a2a7a6cdcf511b3643343c74fe1834607ca6f8c03b02b52c66732839f163237c27e9c033006a1f827dec3d708453af6043818c9c2f1dd419b909511ce0b3c2f58d81007e321a60fcb450e4d2fbe5138bef14452e5e0998275060e0ec2575d2b119ca1f3487c429f853e07d24b7ce0d14bd0cfe19f89de91b3270c4ef864b138d1d6e07d83688bf706ac754447b81f6357c1b1815f0ba501e603c88d925ae17ec51040798bf601e423d8a2080f317ec510875b00f21dd44f18a1b13fe26ac5bd8a1c9183385c4e045fb80f21dcc50f88c10bf62892460cccf0eb521865758a228eb72184514467f9356286a31fca191576292c53089ab13f917ee03c875b11b225bc112447b91b23af460f431b8636282215ec8c1146501e63d8807884e30f6c212407990c223644498895026e2134427885100f2146c018826b04e220f46b982bd12de430c3ca42bd8a3611ec02885750c9101e642688d91126225415e802f1e5618fc31a86430a2e20cc2fd8a33109a214403c88d9112618d46f2863f1bc219fc323c9bb0fa222ca2fdc8d910a22bc44268de10c8e1044167841510da2144510859b00be) (ReplayFast.packedGroup 6 0x440436951e3859e478a906c1d10611478e19a91e2a39b0e5c8e692099d422252903c00f006147fe2f492f1010a38ca647c51f191e36528fec76b177147ee04391b7039a4bc28facf8b21c5301e0368c069e6711842d54b1d8f5e451a58acea9163a3ccc3db87031e4a2c5428793d319ca576258ecb1d29ed47c61358ce289af262c15a44cf9016133c26b4fc7a9523f1a8f7cf5503be2ec429a848ca0b3416435451ed86563ed26eec24906cd2f3e1948bce8fff37743ff84f509f64ad459880408fff448c3ff407f80fe45a45dd51eb859200c25cfc5e5173d47a60188bf717392cd60818b348ff71c0c3828471038a073c3fd80309aeb179487148138ada35cc41d8d752202204a8f3c2e51bd2289c50e874f294d4796540879b14f947767c68f10a3ab53848e8ca2b0db22a328e7c8d3119248c4863856d059a102c5fb86d2a38b10f42a651c18ed644a28d7c54321861c22687c55d1a9d1dd623894d08bdf28744f190950eea0cdc16785ef0bd6343a8d5c75f225110c62178430a34b1be437984531f563fa405d825d121d467e4718cd0a3270b1c47581871f6a109c880930ca32300bc015864ea30f2c7c2cc95151fad45e622194088b27164c02045ada51218cc2d6516f9f86471c18742eb85d632ea598c109166145ae2aa86570d4d22ce2eb931d1e7e16c46d2801d277600c424a88b29ee34af4a044ddd87a60a7427a8f708f5b35344209514833737743d640c38336030c30e51698eae00628afc65b261d14b6246852d0a6618228adc6dd22b30b7c42550e18f6e2d8c43583491126317c3b88c1492f725ec69e44d589aa224a840c905122624ec47f842d20613f1e340861e8177048409180ba9f7700341334fa184ea3e826eec1c5039e00c4742955c9aa32a7c32c8aaa99d715bc23684e298cf42e401f90c29703130c070477f98b61114353877f1c6d2c5675487b71e4a1c0c861846d08c600fc85c8266925b11bc78a48b38a2e136a436c5af0b56021457a8b148fff43844964647888a0d2231fc0871f1115162b985448be344443ff454782fe380a2a2c6391f4d099e3c887950a8a13fa06dcdc90ffd03563b988e50aea099c06a802f0a3a4d3206ac26701aa319c2f8877311ca21b42ba85471a6e1b3406d817d030637746a88041087a2e045e184788a8f099c06a85f10ee6239463393950aea01e4426884f10a20894675864f0056060c9a686d50f5e49ac23c8547001a370c01f8d750bea4dda2a3c6530d4200ec6af93070c8e18fa133d20711ca15d42f8877310da319c7e380db0daa151c32986d701aa01e4426884f10a208948ee926b0d4200ec0b1815d260e1f4413391590f66442a133c9bb1165035663385f10ee62394436857504ce16c406a8fc684cf23943b98851109e319c2f8886d0aea2134230846b1f76354406a80db16664bc436a8267102f00fc01d86a084cf4c1c41184ff2102205c13387949f773eec01f8549260d319e2ba88e50ee617c400e884f10a2319a8acc57511ca2e049bb883c95d3025c04a8ae8a29f00fc9db5149812603aca0451478fc61e428a2c44f0de93c367a49408966b2cd47398f0c966b042459a513f874e44d62628308a25f09644de4f89861a074c7c4830a94a7195432f8a52a23721d496447358e6a3daa4c6c98d21e733941d6911a931b263444c8089075e43ca4c6d135225e263289ac5b3225f11c4aec511b99ca074c88d830ea25711a4384511b99ca074c32288990b521c2257cc79f15f11f2e01787cb23a1446647285e710d9443e4f18731033144163b985750be220f4436922518cd19ae2c4866b012e16fa87cc49909c13af61978ebc9a970f1c6a5428d8e2e0a3438950f7878e517202dc05b27f943d68cb91b921ea199448d89912b8d43d667790ef9c7a1ab2027c655110a09942c485bf19721aa4425860d027e013c487834d2625436e47582cf21b543965fb90f0a1b715d491b50d99f062fda864c041218f15b485f482182fe23ac41085731c051fae34587eaa1832d145d58726a17f2354a9547eb87b61faa24fc1c3093d41f65a683ff20f942de2f990e2a16719cc8bc50b19e222322851c75d0ad620ca821c17f04e13f6635386a90a1230f2691c7d51006348c5e44f31915a2f9448d81471e6104f609e80f49adb2efc3ee904298a3237c6b64b9588aa1d1442286f5185a06dc0dc81b11ca6242448785090b4212ec0368014971f41940bb4b678fba2d9a4b5c75f059e44a441b88eb24411de633783c711590ba636c884b172a0ba4441474f830e23ac5c7474198aa166458f8fd889db1d3c660408b8e82157432f91431c6e0fc4356808b0fb605ac48d88ba894b399427690f4871b28dc8458a3a85af06c41ad8f98842f21046f34073908601bc039419790ee286a02ec877148a37949cc8843107e18c41c68a3f174a017444d8893032e129416b8471042e2e5c35b844a894b18c444d836b1126360c5d28a3512d651c43bc84f5063212924b5c63124ee112c35b93c28ef3017ca3882f909ea1296aec8a00832f18c481694dd0d6617a436381970c3d0176318879900ba1efc57a8a4100fa1cfc3788445205a537425281330d6e31421c6cde5273218c443b8a45113e21bc421883f10b61a8c8518779205a537402f947109ea47cc0cb861f0ca63a643cc807f15ea42cc52081170266)) (q (ReplayFast.packedGroup 6 0x8943b9870f1c2603bc018470f833228a439788511446121c38747738bce2134428802d005618f46d285af08ea3d440998127025a00346c18ae524e60d8c81381630da1016e13f8a2d044a21445118199109a28cc3b9805b143e2894430917a866309fc51682250bce21345198851144606647188d5906621dcc02d8a1f0a8b45f4512433184fe28b411285e71c620eec6ac8a2911ca236c4288a230332213c88c88dd066244142a2910f143e00c424380ef0e1f1f445da43bb8ece0cb65e18b8684ff089443e8851144606644268a331002363c5b68a270bce09fc4ff8e311afe28945ab8eec84ff08944268a3310a2288c0cc887d1002363c5b68a270bce1f4c437884f05ca09fc5128f2d16664ff45ab8ec708e222ac45486530c3e31a402c8ad1024e26ec122929f07762bca13fc84d146621445118d7f033108964268a3310a2288c0cc884f044a289413f83219afe28b213fc851109a28cc4278225144628943348a2115e221bc0cc832113fe1c3c5148eb9191222b45f2832d0ac1035613f8c0d01a91c3e51088511446506c2228c5a864326f450f8851109a28cc4278225144628943348321143a2e0c50d870f14523ecc778904f01aa27146308a268e1f06641908a1d10a22134519884f044a28845128af114460cb64378eb90cd2432c5f28779120e263c71b86d90cd221bc38784892b26139c3044321937a287c428884d1466213c1128a23144a19a45108af110de0664196832114521b645f9432191ce1dcc196884d146621bc7d990a7169a00c44568b41025a0c824dec85114462134519884f044a28943348a2118ca06620e4c851144621f43e8884d146652d42f38fa30b5e3b1c23889bd00b22b4412281c91b92538a813c8230d421b42796c62700a139761c8869493e73cb472e89f29bab2fdc6ea92769f9f2fdc7e74fbd9c6e288a7c6c87720d1062e015818a932f37944cb88a89d63061c2f1924f21c5377e39d8abc9ae323547c64d6582f602840714c0fa336075a58dc8d5009a0cac1c88b7907ae2c6c6b2817b021e00245f8cb0f06152cc61488dde96370e447de4b01930e123a100cbe519de08024b9c9ed0e9a2a42439c00d24e5216e1b08291083d15868598bdc8997403494a445f90de2fc2086c05f0217405c51040cf813a0fac22f8a27019e17b42f18a2110e6288c5f7810b144a013451980af099628c2057c86f015d033e92b845f013a0cac1f5887326e6033c0858a250ac2303c42d8a27009a28cc0868a21015a28c44378cbd110a3a343cc830b00be166c2d0937d088a142c381826510de20042568a2910ae28aca8290f520ca3ac22b0c04d0656216c26588ed2269132e1958bf90612020c6b895a51cb22bd45808b1b038e2c3a085d37314420cac4b940cf90e64dcc510832b021628c45fc805f019e28b460784ca819f0cac0858a3117f2017c43993731442033c265d0171449033e92b88730656042c518830903562fe4067817b030201345198b310ac228ac6b88a29176e132c7704d71913256022b0cb31013a409c2b04b31813a216c00c91690ac3569457a907b1ae25442085c17b02ce117c513887326e6288419580ad10b61aa45f78561145a25cc512810b10ae00624b9d1cb202d042e195804d146621bc6408a29223a042a2b0c6a90d5e14a42a784ad10b620042fb8a25009a0434519886f0cca32f4442918d04ca15844c8899312362c1c13e81230082168424c91da90e70e9c5188391143621cc631445f830e17cc92e845f26e633645a6445fa4ba495c8ee88eb145a1d342f991f514624644519886f0656061c1f5926324da28949378b4d08be288c338867324f236ec2a785691c46245448d89731ece286c1e68b31115601043e883d324e149e6a0f8c8124a628a222fc1870be649bc5a691f510ae117ca16526f8ade18a4367526da4c6477447585f323ea46445198669144649b442b942ca4db49742f991f514624644519886f18c6117e2f9818706560c2418581d303962c3ca9f845f092a15bc22185110d9d498e8ee88eb145a17cc8fa8a31232228cc43780ad095a49b4931410b8616042c587526da4da28b292ed1dd11d628b42f991f514624644519886f015a12b4329925d24c649b6a7f926b8fa6499e42b8a2aa4c72884511937d18f640f45f290b303b547762f991f514624644519886f0656061c8ee865324c6108c1de88aca4c721bc631525d810e4dcc1d192f0a3bb17cc0c3809d06561b54ac5856f169a44d28c8c5f323ea28c40c3809d0656013446b91dd24ba48fc368856f169a4dcc8c8525d809a289443888d70656061c78883d924b3318c21151dd91ae061c8ee958aa4af02744f14273885209cc1695191a3220b4a929c1d30611493e2ba93472326267a8fac187013a0cac47191f5227d42de0c390b6a4931d2c624524784ca3c8a906c329241a1dac0e883a5169549062eb8f28a47b3b340e78ce4a4773a14a044b2787be0d841b180fb246e2bd4593878ea47337e45064ad38e521c0c569523784a2092408280fb09e600c2919c17b243e2eca917c9ad145148b65f788a8a453105c913c235046e07ac9424c2f985e2882448cbef112148963cd8aa6985734d46158d94a447175c2378da4a41f18e47bf5043a1e616cc2388fc3061d334e3bb857519a63c446c490db059e1fc4020817f2086) (ReplayFast.packedGroup 6 0x240e5548a6d26d231aa33cc69d233e0fac3e986d90cf23e6c532874398f6322c420887716c22ebc458828b02962f7233cc7d30dca467c33c87d3257e43148cf8b7b19ea2a4c6578a890c6249243cc935f00ba48b2364d0c516f61edc4738f010f060dac5b58471069206ac79281c509e616cc02f86ab180a0bfa34ed0c516f61ca447386f68be34afc51941a7a57e28cc8cf8b7b20d2265c29280e58fa62472071ca7119522a8205fcaab153e32bc56440bd99a24afc8cf85db0e1e02fc0d38ce50c8618c444780e3017a4f14a3c8f35146e28fc0c78c6a81c70924a208d1104ce13e442b85f0817f33442ed870f257e467c86280e526be0e5c67286430c62239412480bf0d564af41b0840f0812038a05fc5db08c2125424e90451c2a1d0c05f84da81cb176c0728a1a834f334438792bf233e43149af9413017b0cd466890c5017a226c2d585af082e2dac23284710a1e1aac3ca8f25034e08bc42b877a817b0cd448192bf233e3344862864519ca190c472888f059226f42d486ab093a1b24020869d27260a7410c925b017a174a364c0a1196a058c2e988570d91127624e8d0a937b0b2419a90451aca04447b88469087e1e5479288570ef62ea411740e5868e240c8cf89bd066a006c4a68af501ca396471f8b6a81cb190c4728e1513aa41140728461257927563558495217526f695f919f1e69253604288c6920718c480c94171cb213d45b548fd874e03e444d48e7a57e467c86287b71d521c0c238846916d63a641338f0104d233922efc64319ca18c458b92a70bbd23963218ce50c62091c7dd48dd863a40da46dc7770ae2138a463c335147922fe0fb8ba90fd21e4242fc01b065e3b9c75e4851952a2a3454885d9135a37d2427c49b0ad613820acc15102b2039a426c23304de08d240bc76f2161151e9c7856d0ae6151c02048158fb22b9a3fdcd0100291b2622086c88faf26649084295852a321a364c49d260105f66f28a3281c305f490f80e08d8f1b1c36484c48f9b23f423888bc8ee72dac7bb476d8ca618846f0476782c6484a3add157117d186e30d84e68e873fbc34e472f8ee23d04911889924791c3e445950b15e91b0644d827b19c91a868038a908d375114620461b92ce2b9a186c087065e07441864577a69a534453c857686d311c41b445ef81122e2c01845e783a21dc476645ad8ed23b322d1c46f0e4636422becaa718c2275204cc91b013223e22a2c5ed0b6911de54a85d5155d0eee3e9898b10150da63e1870a869f070c5e74337a23e39ca198c24918950c863eb941084ff48aca0442259bd228ba0e4c1cb1f29066e46883d723990666123803081f734cc53f40d58c8633945b587cd1129030e124807da222056a03ccbf7011a00c202dca5514a62942028c84d1466066402d8a3100f228b43e98051143633ec4288a23109a28cc512866900a2286c02d8a3100f2213c7c6405180b628c403c8a2d10a2288c0cc884d1466014403e83a11b822cd2028c85100b628c402880c3144621345198a25033201e419040c380f2213c6e08af50b45014602d8a3100f228b40cc884d1466214442780c300a213d41a780308187288c03ecd7f1449016e428884d146621bc02d8bef0186289443080d500b6289c428827f145a21345198a2300fa07246e2407d8336089413f8a2d00fa0cc450d8337049e01041288249109a28cc43780fb110a0dac1b1829b143a0e044ff8089215d0cde3ca87971ab23ba43ad92a28663016c112827f145a21445f7884f170628741988e17212a0cdc16787e90bd63602198c84d14663cd43b68dc50fa253fa061c84d1466016c51388511446030c0e4c7d11985030e061822504fe28b44268a3300b621445f7884f0f221e3c27a84fd039200c4741826904d6092450d8331061e3cd470b894c8663286c9dd8cf88393089413f8a2d00fa030c3c784fd0f22066c4268a3300b6214431981c914360cc40d28369011227fc79a81f926ae17ba1b4c5b30b5e17ac7a843318c6600ac1298e850d36187a0e4c57d04a2082ca30923a8187066c112827f145a2134519805b10a22fbc3cc8d590c66030c3c381c91436040c1b441c9909a016c13f8a2d044a213c8b18a1d1c2e1db479a419b844a09fc516807d0fce066ca9a8deb118e13ec3d986330c461874568810310d216cc6e185eb001a43320cdc27f145a1f9c4268a332bce016c512885110c221345198bef10de0356272860880fb214413f8a2d044a21345198a230332213c3a18a1f0d8201f4a9a854480fb213c360827f145a08943a18a1f0ece016c4288a23033221345198e4d0a8a01f477883bb12a20224319876d269a217c2d7407d844a09fc516941b08d2213c36089030ece213402d807d0b5a4a2479a8999253e09d4a1f8a1a80fb089413f8a2d283611a4238884f0d82240c426805b10a2030c03e8f351332286c3c8910d25464ad49ce81c880fb066c0e781c50416186c01894612811016e427805b0d82016c198827f145a239411285e7109a21446ac87b50c7a36942d78085026604b492886d71a6e15b440a90cd1f521a84601800d102e357c129405b84fe28b44728851109e016c03e857501aa441441987e708ed01f602d833104fe28b4112870f0e061c143fd847108d22664428884f04ce1e4479692a31f8e4a7c03e470f943e016c13f8a2d11ca)))) (q (q (q (ReplayFast.packedGroup 6 0x234c25c8a890a9e194c8e7933094f321545118563145208143d788531456328450f804d144a17a48458a26840b158c51482050f321edc2e4ca31055f117c4404205809a28942b18a29145a081450f8051145e1d340fc82af0bd217544e28a2310a628ac3c184870e0611144ed42af809a28942b18a29145a081442a82ab97de2a22102c051145e1d340fc85ed08de17942eb89c51ba2289c5118bef0cd641b48448ebf012a17247a58709145606ac5ae84891cae080c10282ab055e02cc74a45c98f3217222b1ca79257e28742b185ed0bca175c54fc9c5153b289c5f78c608ac7158c5168a79257e28740268a25143e214c5158a9d0f324b04513908b144632c42ed89c4953b014451792bf143a0acc3a38c4718e6289c4ff8a99919e129253cc563145a28c433fc45f1901158e42a804d144a288c4308563095a17b42f289c5144e2fbc8368df3012a10e45bd9319119a2c6450e867f13fd10e65138a3108be348430487a50872013a2b1c04d10c2158c4e285e917de29e22b1ca1f144620040288a2f0e8e013451280ad0c021a8c3358a890cce214c51586d9090e0a342b14a89809a218453cc85319fd29c65f78c6a94cf38c4776431588ae113c18a80ff15fd294e2d785ab010a11c492a4a3d90de33bc3538881110a3a6c2849294941724dc08d4551959a15424f7c9ef009a27f2001c00324c1275e440888522e2099486f49d590e236324e8c73305ee3eac16d905d03ca1c524d9c56d0ae623acb038b4d16ea05540c28bab136513266ac92a310663e0c2644821864e39da1ffc3d907b601041ff9101217d1fc61eb90b10fe201040bf88210da62fdc31c82cd1c0526f62ba85e528863c4487286d5059a05fc86449978ed211bc2f2857512f2138c0e7801c92f317945fb8eca8b9334842e4491d962e3c048468ea892070cd46bb48d9859e57b2460c72d22ae412c5a84735a25e16bc39a85b08fff073c76647358a3619340958b368dfb1de4707891a8d9319a436c8fdd2a0a4f9c8b386090912186a352c9bb12d91a8612795f88d3b1e4490d88388cf301042b686832a710a7e00592bc83eb07cc0fa829f054237622f8ce3900e1173e4d68a2c8a2745042cc44599c6e381c90244538cb222b45f291b90c1a051c5ee4449888a471a08dc047023603d221fccad11510dd66678a2886ab2f7c50e4299825a06420fec8c113d1069e3bc8be515cd067e22c86f481bb0a6406e418f8a221e3a0bec43f0e0505a635283fa81cb1a8455540e38caa288a05fc3db06a902669468c6f1616116404c89788033334400c83a7017e222c3db8af50f7a022462285b308ea00342898e2c817f00641d392bf00d22f5c0be919f16f602fc51990690a4a03946a840bf932e28ca034c3a7257e467c66890c516f6067c034935f19ca092496e8fb9081202045fc406999a21edc57a87bd1ba6022445e840920aa56948934019a18a467c5bd85f100320e5c0cf80e3233e289c5bd90c5233e4afc34e8cd106ea17c400c8397033e01a46728255017e0924445818f14ce2a744e881690aba1f4c7d2880d03fa0a9c54d86c111ce073c3c1418f9952236205fca6f1556276455e8d51153e02fc7288fa51c1e3afc3ef8b0880d32dec8cf869d0be200641cb818f033e4afc862935f1cb23c043cc81171b5e21d40348a6f15562af46a88ab51ca22efc9468b51088a11240d881b90b66243c489805f11f238ec16e8f30833f18c459a8e58831f28345098eb3195e282c5eb87990e6900662f8919f16f600640c78a0d1d6632bc505418f96f643148cf83750be200640718de5031e29bc55589d9157a35445228a9f16ee46e418f8ebf1ca20b647248255251e33943648ab4831f17c400c8de5034d038e55680e3158900662f88375003e431434e919f16f60fac31880191e02396444d81170f32063c5568ac514e22afc3e98c48831f01740cf818f0e6a284a0cfca37148a28fc0cf8a42831f0b640c78a6f1556276455e8ab5203646e418f83c9251a4a3c48d8453121d063e0c7831f13a6272c4eb819f8fa649220c7cb7d033e063c2928a69154e2aa4404880b01fe1564698418f96fa406c804891b12c2063c405880f0fa61574536418f8b9e135a00cccd1257e43148cf8b7b0032239c481941282d30e5c5eb8a9914ce27442ae8ff680d32dec8cf8cd10be21a7486287350ef60dd400f92bf0dfa0c7c33c890302d2045c0348c3b15ea396467282c9031e092436081ab05f621248158a26831f063c39e416991b20fac0b48b7d0ffd240e1d484170826460a46cca69171229b23ffd56510ea32bc40488a911562a9c55485591f1e03fc5834735941a281475992488dfb21d430286fd18f6275a0b4c8750c0a446c0b487d3077631ec404866f193e368c2ac891b01fe243a0b4d11b155229b4924865916ee1f6c5e6816917b919e618f8679155229b455989f50aba06dc009880f00c2469233cc8750c0a31ec64f8c7311b10dd634e92bf233e43145bd80bd145a19e45588a7515862a5c653908b088a2a948168631010a2bd43ff83751d3119e65bd80bd233e431433c89030fa61cd45348a6b195e239c00c8a668e6b24748628b7b0e6a2a4c55b8d7f11ce0064550491da57e467c8628b7b1bc24d7400c88e68e6b1f4c5bd8c7b0e6a017443a8a8d072e3cec5444903a33e240a33cd19f0cf2) (ReplayFast.packedGroup 6 0x99e163868b0ca6117c44f9443277215d41ee86b1199616ac592818fa3aa212a0c6c7e5009a1ebc591878f031a234c0c791c104ce08a485885430d16510c86183dd137d099e3f2818d11a6063c39a87af0f1e2b347a288c5239e4f4a0c7c18d11a61f943d7878f16460134998856d2186063caa4804107be3d120c7c18d11a61f943d78b23266215b43c7804d0ae613fc42a84e5119242c413686530d6a090c67b889f164a117c02686091449063663387351646093c3f287af0f1e06341ef80410a7222e4998418d80a2319c39a818f16461f943d791a70f1e2b1442a82671e2a1c243b4876b00421d541b18301223e0e6c1838511031a31a42fc426798ce1cd40c78bd908be2c8c3f287af234e1e3c5628855009a28949f4850f04ce0d8c03b836b2812024c4428d51155d1cd659187e50f5e469c3c78ac5009a0f5c46a91c116f208a43aa91ae831f319c5ec845f10aa1f943d7878f09ca1b940268a25113e20040c78b250c122a8c6fb805b13ae16620c7c05116461f943d78c67234e1e3c5628bd910aa01346508c490c0222e40c783630e6a143c88f4c678fca1ebc3c7804d1646319c3b4875310aa289450f8a271456422c5114c678f5e1c146338f149b03016c7be8b831bf535fe0288a2e96471ebc5914d7797ee3b1a6adc791158a1e3a6a9c077281135468368a949a93234c40b4d3791a61b4a22fc45f146134ce19289de9a3b13ac0204d0b8b32166c0358fd69a0717b492f4cfb90f221dc5f4421f843e131267cc78915f914fe2a5853f0d9d023628f808c99ef1e3c57284f31b4a00c20c7c5ab1b4e147c0c74cf5961a40fa677c9ed14ca3c4c54844e9a23e13a266ccd53006132d670781a682d705ac1e383f6846333941184b0b961616ba653c1ab0691328e18c9000993f411c4528edc992f06dc7f888dd05ee048c45d4c878b66410c23887012bb131a66ec8d030f5e2d043c78ac506c5319635385bd0a4e3f62624c7af0f2232843c7922126612bce7e282dd15e5311e39686d906320b6c0d89199251e3b7494886f4988b1cb436c8319251e23040dc82dd114e1bd447d842b17691bae42283f38dd61672104c4990081005e74e9059002e0fcc1044c41810e4eca61dc89b06d64ce2062cb1911160312606c89b018b03143c84bf3967a1e3a5ecc7e5119a1ec46278b1707422cf46e24bd785ba23fa5e7c1b705052f266eb8ed09763108c20f88e116612d9638a87190dbe1232590c72d0db22d4c0db84551642005418f94d918762e52590c72d0db22d4c0d881b9185a115425d8509164125ee22a86d90e5a45740dc81b112f50ad681082b481ab234406a89a991a22d924b4c28b17b91f563c79221106d1ea61c387a311110e2e3ea8bc8824309944b4899113520e2c012812302422ec43d44bbb87220c3c185832903ad2ec62d0845520b12e2e02288fa8bbf19142ef4b898f6e23940e595d908e20d225bfcec520cd2db618c8b619cf201bc65d4b578492338a5a8c4450b391a7e2cc806f0dde1a7a5a0d11f08e21c2418385b290db175471944ed856633dc0db8ca309d911d601685e9010a16d44368474966f0c3c18581d129f908c679982308fff1dc43ff4b359e665192599d2e320a92c2e43686aa95e716344254267ab2a099a3b9c8eb1ab61dca578c2cf23f92b362ba876910652b161278249246e010427784f9240d2ab628c8e208d7b238c5b58dff084206148f543dd91d615b42b98041169a0f741ec82c70d792a9616783290841097e12f935895431e9458340798c7200bc03c85ab0a1e1e5254dcb7f28c929e618385ae936b061c2f4920f169a4dca4bacb7d1369251e36c8d6d20cd24e604e885f8bda217c9a948f78bd2061c00d8765129a3364426803090f70b3c7da486f8ee2497a430c80d1016098c2848b06900f1b8447f47f19536013455d47259a3a21ea2f5c86f172641ac58445a7866a01dc06f4563950a2f7c527407f8eae2eec3db925f0bd61e64429807f1c5d12de0e287592429054e0b08152846316ac2d7846b28e9084e00d8231042607ac02086ab01c111761e68bdd12ea3b544a390228403400c1004439a086169c38443d1859e38a445e4155859e10845ba912902aa2d12102c03907a1025e04b85e90bda176c155409780a2025c10288550c01081604b820513c6175c02688611446289c4e28a2520da025421c92bf24ea287221cca27144642245f784ad146210e46908a290f321c8a04bc051145e179450f80970e72269a04bc9a70baa288c0268a25012e28c496088cf103e1edc2528a1b199628a443c86d91c89025e2ea8a230bca287c24389c5040a117450e804d10c2289422f8c97012e3e045ae87f1145245440288a2f143a117c96c85e5143e08144f1804d17aa28b40e885631f621c2422285a708e212d425b945f27de02cc1b588070e49158e3cc8fcd110602247e4445d943e214c515804d10c2288c4e28a2529c219ac5ae8c970ca6025446b845d257e28c44298a2b090e0144517873908be278c7c085630f9a28a43f8c6d917620a34898456380a228bc39c848708be3e0446b89c5009a28944ff8c051912286c1eb87f1119228b43e8902f17b2522c42388f711fe23e417d8d491272243c08d89d4840b01445178563145208143f287af0f22328450f875110a628ac42a8a23090e29e44e286010026)) (q (ReplayFast.packedGroup 6 0x31a62eb846f1e7e4b1c6d290f3116600bc3024c67a2564eea627c659147930ce31a80309847352c5cc8ae697f71a44346804097e72254449863516d52f9e0ae811097b31874a2c8622973b17b45ce482f905e27dc3a88a6e932f2a5471b8a8491e312344c1898711f6078c48347c58f8a23c45e18ca08f8b265c4bc87c50b592f463b8870a9677160c8b64b378e061c243b8899895b730143a78224956f487c02043d9844a235c1ec82c30935135e66583972411126e1898ff31809116656d8d7e84ef14a480885071249084e4058509101907066c5849b003615d426c82cb042609dc0e088370d5603845a242bb8caa11620fdc4d70575008e01181fa8e631cc455b400185b60002029c84900a505563af8154815f197c0574b2390ee48b2160c45f058128968d38d5a927347ec49c48f391a223ca326c02b29051816302864c8c9f181432746498c0a1922089c605022500263028008821f181408741158c0a045227fc60509fd044630281108d2f181434b46238c46289230fc61f14492b86a548a2495bf50cc5124ad99d0a289230ac615144913de27b8a248c5f18bc51246338c66289231bc6371449186630c8a2481fb03f4512410382062892084c109144918c63188a2489e313c451246358c6a2892348c69114491a063408a248cfb19f4512467b8cf62892316c62d144918ae3158a248c5318a451246278c4e289227dc4fb14491a363468a2489fb13f451244f589ea2892569c87d08be3532565c87d08be2212562c87d08be2f7a55fc875192121c628b8c8e809f21c40274ab7800a47ba029c84300a5069e43a81a682ab0ca40aa4413882648a2383c0c70e0d2a8e9779370952721d465a43d18eee0f4237ec8750df9158e22f8562950721c49ff4a5d8632418a517c45f1b55285613c92808993452c2644267a5ce099a4fcd5771afd275e2f291e883b31dac0ec49bfa1e6321a410c751104126f63a88e6c93570c648f346958d2a37c23bcc8750ef125ce4718f8a832b1dc40ca409f8eca027a4a8c02f1bc525362f6894c909f1d7442749298fda428a479c3a7207123c62f68be691df1dc4a98472186521c82065c757019523b61288ac491a7190c71f449392e6124a466c7bb12a1232678b8d7e918b0134519428dabae0a3245cd29709910f7656c83dc87b72b841ed44bd887a12f2301cde90c052166932845e905b118c77d461d8c3a2892310c621144918963128a248fe7328423785ed1b4a2f0a3f2c7330e291f3e43b88ac880f117c2038ac68f0702240544781a57a354a0ebc0311e922d3c99f81d680a3014459b477d80a22b7a112c05104491dee02887f28eab014479e473580a22b4a37bc0510ded1ad602887ce8d6301449fa468b80a235ea344c05125550d1602883448c230144477460380a227e2300c05114b917fe02888f28bfb01442fe434180a20d021a1c051068517e602888ec8b17014447844c980a22b2a254c0510c01124e0288a9287fb01442ff43df80a2180a1eec05115050f6e0288a1486ab014442c430180a21e0a146c051157d09b6028877a84cf014455b424d80a21df2114c0510f0107ce6a58be51235014e30486110292014a0c7c4b1051906365248ab9135627ea054c5af0b66175c866404d809a1f9446687b1189e02a45f98b6a8153233475a80a917b21f9409b94c3076102a63d888cd0fca22545f98fc2809b02a40c6885510a601345128a2b1452117c36c8a31144634843d2804e8153289c0c78a1d03e628c43f280a91a9215ea0f9c8d304d902a64d388d3031e02a459d826d27a9034e6ac930c818f014496d8a2e815301440c787e511a621540c6803d0d1215b42c581f30d9a1b4c05480c7031217fc926802d0b6649dc7a891c4818f1f944698689031e162c0c180c701a6371c6ac8dc51ab613e4a0440a9807a17cc05481892b1249345a4940909f2124c2a641f38fca063c46986890b16223487d856d007a21540c68bf703e604d4098812b026e1b5473782290f1e15343cc824d17f6124ca49424d80a204dc09a85ff049a4ecc5e8424d88be1c346118355146108a62b6868911a6063c2c590fb0fca22345fb81f3025604dc1b38e6f026a215401f803d031a0134512880109f21e2ca0488330d3a02a43bb80ad144217dc66b41f38fca013432785111b89063e469818f07b62314918822907ba07cc96889bc83e7234c0c787e510a628ac91881f30ada0f5c0c68ba508be215444f8b251afe0934180826687bb15b4366876109910c0683e83a51ab1099e94c8a210b36017c1268a2907fa0c2c0d58c3326e909366658e01145108a602881f3031e214c918856d0fca234c46283d7031a2e943c0883310763564202876110ce089441641f380a2063c918856d11a6231442a8cd3059e431c6ac87b5030a1d8436a83ff17ee23642ff418f80a206344698ba50fca214c42a82291a9242c43298e470d121a2c1638d71084a063c49487970f1e37141269101074a42d40948ccb03e6099c1a18cd30ec6025c2d74267a16e4bc43b141f380a2117c44f85b3164a07cc1a190b70952110ca048093109616fc8e841f391a60cd466980a9095245e20c7c8d30fca42c41148e47058e109434486531a9206345d2845f10a62154026889f2186099c6ac87b30f1644041d290b509fe4bfc66585b3001a07cc5928cd3031d) (ReplayFast.packedGroup 6 0x2c51380bf1466089400d877d0626253451080cb02161d9442b8a2326fa22446d78eab08fa04d626e8093088a0a24692410b817e35fc602800b144e1df4112894d013e28b45198a291192045c00d89ff063e0fac1898a2b285a2f143e980ff176e2ebc31b8e2508fa042c5118bef191622c40a5828b1791042e2f180e91a56188c1da91f309b5032e6bf8c050efa089404f8a2d017e28cc00d83130ee2230c08580cb1456159439987d3054e20342a781351446178c5d984e10142082209acd7f180a002c513877d044a2534510809f145a27fc05f8a330fa632bc93e8a310c6e3c02065cd7f180a1df4112800b144e006c1898857096e288c6d780cb00ee169c09a921f00824c2c0a9c4fb0f1d042e6bf8c050016089404f8a2d017e28cc00d83130f32042c1538161145612dc0a941618e663f920a9cd7f180a002c513877d044a253400d885714462fbc9be8daf0196169c04985be82170c4c3be84290f6e17e204fcd7f180a08940a989ff06261df404f87c10f32172204fc8ef02161ddc8f1801b059e08dc0d191c1106e23842b585711462027c01894690302107c1ca82e282a71df41128d7f180a042c189877723c6006c16782370346349c6d087908217478c3bb82cf054215943f6809e817f35fc602822500361df4189810b059e1ddc8f188d5017e2ffc11b912d1a722eac0d19129020e1f046d0410b9afe30145f181531462117c3be810b030228b411284ad13fe320451488ef1b4e00c451085010b0632043d48d4d0b3200a4001897f1912116c2cd80052101054e3be8d7f180a042c0b38a2d0016289c1128153145223240b092bf144105865f18d7f17d60bcc4d34153830223bc3b880aa82172f8c09a805f0216054c95f877c82a72f8c09a8a2d044a117c51881531b4e0afa0a9c10d17c504d60058a27044a0c4c6b58d250bc6024c05cd06d1445002e112801b1afe1df418981870be6240c00580e9043e15bc35e80b91466235c24d8423059204cc95a83b8817335fc00585691206087c112801b0efa17cc5fe81870626227c05c813510ae028451580410586173209ac89f017235fc48182250efa0c4c10f800b0ade1af42f9801b030e03a45fe8a2302a604d4a168771105a08cc0e29486826b006c2f98bfd030e44f40b09349012603a43b2884d006241dc09a861e82a7089400d85f306261df40c38a231afe002c2b78bfd012603a423e84c7109a00c404285c1144102e6112877d062635fc481821f001615bc35e8569003617cc5fe81870172010405081e902a612ac0fb41e9844a006c3be85f317fa35fc00585690626061c481821f0ade1af405c8041014203a402f81e90eca07ac26f9233088a1184510937d0b3907a6112801b0efa17cc5fe8d7f001615a418981871206087c2b786bd0172010405080e900be07dca168c1b1df628849be8b508173006c01d81ed03d244f4a1686832579002e6028903043e089400d877d0be62ff40c38313176a28cc05c800b00760b0c0f681e9227a109c51592bd11c6363c341c4951059002e00d85f317fa061c0058161133e44f2005c5f30036061c074800b1b761b5409a88e302a607dca168c1b2341054e2f981870036215c0f58497246644f205cc5f30036061c0748bfd0d0a28ac3b2885715c6213427084e3227a1a0c05c815311ee04d428d864f1ae12ed6602877d07b23c4491f46858be6006c0c380e90b9a0b243418d8f0ee233ac270823309c600c40e2843d00ed1a0e4718ce30dad173611a84270ee2238c6c7421f8be60c4c112801b0efa061c0748bfd02be44f442b8a2b0b9a2ed434284e109b6002c51987710d06267c6c78bab0586238c9a0821e976b08943be83130ade15a40209231058628cc5d5821f846a08b43b88fa11b1e238c10f400b8be6006c6dd84e109b604d42d487710016304a2e6c225003617cc189877d030e2ff40af913d10ae28ac24a84990b9a4af40208bab24620b0c9888a33046a07142638d8f11c61b52481cc05044a1df456d958d1b161d9c8f142f38db2301451185e3044a006c25689ff062603fc58f890317d21abc2a785290ab6370c03782f32a8200a437a8803130e113c2468bb49b87166c2d08583088a2f8c26d8e6b14652fa6602831302ce050c074805f0b3621042c2858317c628cc74688f1176d240e354816701d2017c2cd88410b0631ec5f447c791c20b3c87487c717462dac4814dc18206188a6d7c54f240a2f8c8558a3296bf162443a90cb17ca42cc88b8ebb16bd32e665c909a863b0b9418e86029b571dc46814da78ee2025c92f4da58ee24c5211fd3bb1c62269411f8e329b4718ac30e4d8da02e18aa6c1cadf0c3d35ee8ac93269ae318a431680309acf05fc5a24af191d62bc26adc1090d02187a6a9c56d0cfa1b4a6a8c10906c535263158bc6993715d464d4bb98ed623ac167817f1772380a6a2cb4d0ae654e267bc6530c3d1dd6650876b059e1dd43814cd7a63a11a42ed931d2276146c30294070256072c3c04cd386160c3c0e88344983f118c05585a78302169a3f7c7590fde07b41628727106e12f43814895a562225431a8b168a7701fc5b48753196a4ad47348cd307aa0f4c5a291b1183e14ec674840d1065334e3a98e691a8a32d43eb8363001e2e1a65ac4690e0532463ac8d66986718dc6194c8f95be5022643cadf0c45))) (q (q (ReplayFast.packedGroup 6 0x287c09a8a2d13fe289c2ae81a3146628a43a2831f180a08940fc877d177a31ac5f78665017a288422a8b2d097622ac00a87db1a0108ce2ae874507d631ac0e2c6650cc62294453880d2042262c67e81fa834702fc0058a1f14521df45f181a3146223446678e651441068e5f18135245e28b209ac8c5026a1df41f58d7f13fe0c7c6028313017e08941678fb5144e068c9cd845f1462087c0bd81812546071210fc659040107166ac8a291afe002c50f8c05062602fc3be8225059e3ed451389ff03464e6c5188c8914360c7c56983eb08be4bbc7cf8b071282408c76a890f12b2071435688ad17ca153c1e6883702961d7c5158cf114461e44124824f00622fec104c4f50c3907166bf86530cca1874833896b1455068e5148d7f0016287c6028313017e1df411282cf1f6a289c4ff813502ce05ec76a86a90d5e1964332854f03462fd422f8a311f3e32f4569879920ce4a8c5f68a2a83471df46bf8c0503020894167800b143e0ef420781a3174618c49d68a210fa22cb445541a388be28c44558c83197904d65148d7f180a0c4c05f877d044a0b3c7da8a2713fe107c21483bd11c2117c5188bad1732400c7cf8ad31446419c93340bf9afe28a44ff8c05044a1df41b580bf026a28b43af81a3144e26ac0c381c503d2117c3fe41e991d62dac1d5839717463db42b993f7261a444c3b941c5980a1df40c383d91e2248c42b683ff1a6d068e3be8107072e286c0058a1f0efa068c5198be316f6333c51041a39afe002c50f8cfb145627fc3be91b920360f2448d89091642071209ac0bf06d6002c50f8d7f14521d144ff831f044a07e43be880104da1c3409a8a270aba027c1cb8ccb143633ec0d185b710a628cc804901b16fa246c48f8909130a005425d84b9086212420d1c00b143e29c451340bf86d628a405f81a3145a027c515800b143e35fc4ff877d12f6071600c8a20834728a405f8a2b0db2002c50f8d7f0e8a30143be83eb044a0c4c40082cf020e3b4c3e38b6b0752153c28a85171a72460c3e880110e26121c5118e5503d1041e518845f18c502fe5148d7f180a08943be8313017e068c0c3817b030210642008415144e08245a291ab1a722e8c08341a3817e28a40d18a27038a0824112877d059e0dac005821f29a22dac3cc8c34843f08943be82cf1c5108260058a1f1afe00441b58745180a1df4516855d013e12ec5b5844508aa28843218208838b002c50f8d7f00220dac3a28c05038a28b42ae84bb088a1154510809f111e08262d980d70b5507163be841713fe23845188c89143638a495a41a3801635fc112877d0626068c16181ed045e4a140068209038a126a104c03f05461c9c42b84a2838b1df411282c3007600fc2018e6083470dac514877d0346238c475845f1462343451641a3817e00440058a1f1afe28a43a28c05044a1df418981a315b60b3c40983bd00821fac0b18a33038a1b4c77e854f03d3288422a84ba838b25cc8808a31049620d20d1ca2d026b0dac514809f02032e943be40bf86d628a4112877d06262b8c2099227054e0b3c1648415145a027c1d58397199602fc0c981eb046606ac6938101144e002c50f8d7f0e8a27fc3be919f20f20bf4510806f00ce3a2c47c88ba820335fc516800b143e1d1408040bf8efa28a41b58d7f145a027c1cb83ab0016287c3a28253017e289c080c55d101a032e3e8907a817f1df4514836b1afe28b404f83971436332c5b5800b143e1d1460283131eda215c51180bf0bd228849be80cb0da6153c2868519195a2032065c00b143e27fc3298f11146621dc748884b115a2e440338ead1de502fe073871d0da1027e22f8d0d1461002e6bf8c05044a1df4189801b019604d451587650016040420a9226801735fc602800b044a04d4515885717de288c3b280cb013e28b451380bf146627fc18f877d07d623bc03f8a21032a117c51894ff0d523c243ed87d916e106561d580aa826b032c6bf809f145a30140058a27017e28cc11289ff0efa1f4c0ca8a290ee2340c5108caf026a288c591927d14360e5c5184135980a089400d877d0626178c0ac81350266231a0acc0a102f64e2c0ac869102c906563868a27095a35fc37286d9285a2dac1cb8ccb143621dc0858a2111a62fbc63d410b8fa61ccc389884b18f616142c085870a66199447840cb813e02fc6bf8c050216215c516877d019605ec0c08a2b14661f4c09a942d017a1df46bf8c05019606040058a27017e28cc08588571456027c516817b0fa604d451487330b6e0bcc51041358e6630142f1822500361df41898771032a3bec8ec847d00820b0c77f8234821735fc602800b17de032c0b38698819735fc04f8a2d180a002c05f8a330efa0fac0808a2b0e661f4c0858a290db2032c5118bef0e85032e04f80bf0202042ca1680cb1afe3014112801b0efa0c4c2f18bb301d204d40b0d1a1053d04d66bf809f180a02f43be410b819635fc602822500361df41898771032a230c08585e31766476498f410b844a1dc46bf8c050016289c00d8a2317de340c9be8daf18ae16f2080cd7f180a002c112885717de288c3be810b08fa22442e185ed0201042e6bf8c05044a215c3b2809f0016006c189810b0bda44f401e8fd4821702fc6bf8c050016089442b8a271466288c3b2801b062628849be8daf026a3aaa065cd7f180a) (ReplayFast.packedGroup 6 0x223c67295790d1202043aa44398f6e26fc5c4839d1f862e5c21c8a9a8aa74a8c9454545895216ba191ca61064627f228cc46b0a89116628c80c708b24c8c6be8bef12722a245194519818e11649918d7d062614647f345438f9e28d228cc39d1f95116622c8add0c01143e0a7917689bb136c12c86230c3e143c35944db8b5e16cc35b850f0c39131e64c8c9108e233949bc44bf8e1206ac17f44b98cb62b9a25bc03119ca16bc099889a894300bc0168e5915ea0e5c1dc40a996ee18c425080a916d60e5c02e88ad0ca60822257c461129112ae318889b1cb21ef40818dc10a864e1c49040a9815222b402e84af16ee18c444d84ab1cb21ef4081892081532ddc31886530c3a187c05481278c623964780948e815318c444d861f0c3a396478087bf09f613f43c380fd0206049c56c8869008201742d980a9097e13449cb81ef0e4d12be5bb86310c3e22b402e81031cb112ae1de8b77094218c432988ad00ba0e5c9c385431b823962250c631113e17fc13c8653115a135402e42799126225c13c861d19e6187a24dc4fb0c3912462b68dc7168e09445a483950a863edc369445d801a371c5a3802d09fd102e0c2840b1c6910fe3148d71169a0b343da95ef085108be116822f0eee007a20cd2cd2775105627a879488272894577440f8722054c84993871aa20102201c10307fe371c56f440192d61e3a1ffc4fd0f1d02fe3bb88ef0fe600c40c080be820305ec08043d989ea4c021e7cecf07690ee60a984f524e6188c30e815d11d10ed61249441270e186462543ab89f64e1a17ec2c9072609247f54219830e0a7c9c382f307260862179c1871ae20bc427a92b500ee00c2178c29d00821a0430e429f89f6193414f42e7806e19d2161d093234e1e3c27d84fd09ea4e1c02092b51a850ad63ed881482a71fdc0a9421184221e3a112c78f111a084627a803083d3157415a861682c322a462e86a680ef040c737813900ee13f431140bf8bc6006c05f810101d201040b08133118505ce07e861e8203028405fc5e31765027e00d87712375002e05f8a2d118a05cc351800b03d2089404f80bf145a1dac3be82cf02021f443ea4107a4421e3a080c1011462089405f8a2d0efa0c4c1089173020d08460808a311b2a35fc602877d02f6002c50f8173020228c422f89ff063e0fac108804104fa3224569845d0cca22a2108c1e902e602fc5168caf0fce054a083c2cf020e107a0f4c0bf145a1ebc04f41739afe04045188225013e02fc516877d059e27fc6028313144e3ed457892b505c5040644f8225013e02fc516876b0efa0b3c0058d7f13fe30141f583131da61f043e38d730202289c4d5818703d23ed2080c6a31c9902fe0058a1f0202289c635809f0efa0fac4ff8d7f063e002c50f80bf0202289c40082c314660b9c5188b770aba1b9460282250ca62fbc05e8a2105de18dc31a86af02e600c408f821109990bbe780861d09ea2daa0b9c665177a15743a586af02e63bdc49f87db212e22ac81093170a1641d2173cbbd0aba31ac5698d950cca1f6c74342c38016287c0808a2718d621545f741019afe30143be8187013e27fc189810114663dd422f8a3111ae322450d83d724b1040605f809f13fe0894080845f1462365445687d10fa6194c51587591912286c42b8a230cd234246b08d71057f00c4150c1030c3d02fe04f877d017e3dd40058a1f1afe1d2c11281f90efa289c2ae8c6b144e0fac5f781c503f7215451940bf8016287c6bf874b13fe08940fc877d07d6117c51880bf144e15746448ad3205e31ac0a781c514660f3c5f189711a421e8458340bf9afe28c422f83bd013e27fc602877d07d608941898187017e322450d81fb0846086420f88d7058628cc4548be50fa21f645ee813b0296010414f8b3b20ee288451185e903450a7e6b8828989f6092e33e861c83f728c422f877d06d64ad4441879920a62f8c27a843f1465068e71980851f9d04d61c983951c6502fe0a78d7f180a1df40c38a3108be0ef44ff83eb062632248178a1b017e28cc1e788d712e235342118b070a024ad205fc45f146227fc8178c89029e08940fc877d07d602fc4c581fb079a25644b040bf914e227c51889ff1912053c6bf8c050efa061c22f83bd0016287c3a583eb0626202c40687990aa62f7413e828b017e318c20f40bf946227fc6448a1b1afe30143be845f0016287c3a5809f044a0b2463180bf14561f9438c884523fe12bc51040bf817e01043fb8a2506c502fe42b8ad51aa1027e0058a1f1afe27fc602877d062628a43a280bf026a28b40d18a330496061c14483bd0846107c47182a708be28c43cd8f9f013e229c405409f94621e6c22f8d7f0e8a203c2ac809f17ca0bc417782e7071243b4379890f028e052c42280551fd10a266bf8c050efa092c0c38135145a068c51980bf0016287c5148745044a0c4c14488e32bda0a9c16482c319c622743cc880f0a9e128436980410ca63a9433e4289834628cc22f88ad026a068ca168a33051219cc42b8a22851335fc09a8a2d034628cc22f89ff0016287c5148a311f3e08940fc877d07d622ac3ed8b9912362584573879b0e8a07ec4078559160e0e24441424b9afe04d451681a31466002c50f8a290e8a27fc11281f90efa289c119824b08be28c4456879b25de3e7c5698665212e243a125cd7f0016)) (q (ReplayFast.packedGroup 6 0xd761ae8a330c6221d403c859d0fa203121aec0cb00f200ec3d8889b162e0e8424186971466120c43a85690b3a0ef43e88dd90b7612942d785b309523d4428a8c030122093c1ae84a72812153455b44a59bb21aac254829904b246547c285ab02ca3d4428a8c030122093c2538d86890713d4311840388060424951447b8ebe04ce0f58726819701e451985ff026618c467286451cca09ac43a80cb0b3904ce23d80790bfe28cc732889315ea1164099812910ea16cc7a8876d29f111ee03c85ff163111d65048669028111660998129089716cc7a8862288831e241278d868873036c837887517422a3a03ccd7f0c7601e4854879922aa214c57a87b7026628ac514928d088a16ca1d7c84b010321e450d407980f202042f4803b001618ec052839f199618ec6b4805f010a39c21d6c36b05f10e7e58c8b9d0e1e4aca052c03b13fd01e66288d7f010217a431d803b014a3ce472a80851cb22bd403c8cdd076209ac0978cdf0f2a3b3c27f85790cf61b3cae2861e825f3d443ca40a5946618ec04085e9025e029401d863b1e0233743db8cdf0bd235a425b86ab048e1e441b7c7d1275504be51980810bd218ec09789bb00ba36e4329896d05573d4c30e412f8c7611d403cc63b1cb22c5c2f48b0b04a201e2052c5ab14a611c437d92b2810318ec05285e50102237c2ba8fa70dae04bc7bc40819afe02942f2803b0c7602048ef805f024e28cc665800b2756215c7598e8905f20db450d4081946600ec04080a50bca18ec35282318b5e049e12c812702660e7c8de8230824f3964737802b0461020605285e50c7600ec22582590c46187c27d86530d0201040408a3300ba36e2040c0811ce502966288d7f0c76049c15591df0baa16ac0528f010f6e3b1c2388133006209ac3ca81579d9e13fa052c05f003e00ec1a0800b014a0dac09991bd250a215c136815713fe1e1417f40a58dee00ec2d5801f0682002c72c889b0f324334006843d1b42215c136815713fe02945308abb14ea2b2427689fc814b21d4834864b0ca6286c2e9847b01490aae09382ab14661a9458b8a2d0222288c28088750b12432c85982b512ce2afa155c03b024e18ec72c8e65146625b44dd82ab0b5e1b2c09c80eb144621d42c486690c190aae12c896d077a0d8a093c03b0c76049c78087b7010228cc02e8db92756194c3e8861f0f2204a413583b0824f00ec31d8127010228cc02e8db90ca6187c30e815d84b250da093c63b112e39640ae8a3300ba36e4329861f024e18720aecdc102063d44359861e810318ec58b84dd167a3f047a68622807700ec7e18643010214640ae9319242e35f45138a2d14462dbc5f1419195620f0c51f415d80763f0c3218081242e06441ce89bb094a17fc2b787bd0c8613d430e862302ba4a8c3c741919afa02020c4c643031216ba08acac907862912089c9cf20de277a088d11b14ea2a5c24186671a7d036e564906f1521020601d8fc301b602044698a9f14390206040885501b60aac04040db95320206040803b073a036c51989bb16ee289a06dc08100763f0c1ce89bb0c860dac6bf845909ea18743298a270222150c6db8d9707ed020601d83af075a275c01d808118a23f0c3de864308720ebc1ce811323be2e5c06d4113937625b451940819f86190c1ce84f517b20202088ca611fda277a040c6430b66136c28e90bc807700ec04080870bda26fc1878c410356044498c9155022633940e385b1088a118442a877b17c6137c5138a2320da024ca0480eb179620fc43c86f514810446040803b1882021c4df830f2b4a17b425285a7022618ec3188ce50c8a190c2ff81c70b621594230856f257a50245f381110ba605445c0411380764d4c040c53f21e6339408a853f094a222c472863b0c8a06443218ce50c6200ec02f85a52776020498c8e1509be044c42a80a706de1e3c2208dad00221c1a26fcb27161a3442040c53f094a222c47293bb0b4a16a402f90f30c6218ec01d84590bfe13a404084950b8200449a784de8b8326ec5138b7714c248044ef453f8b8200ec29f80971669170672c808911361ec4252803b0bfe179422545a7877a449c4dd459da19622a432c8a8a8ae3162443a85690cd240a227bc4f70bfe225a27bcba3113500ee01d84f7263218ec42a8631143e28b45119005144d13de01d8ce50f7e129487986430c8a18c431d85ff09ee021c2b28571263a3d4479291a28ae326ec2b7c5691465159696e824912a21a542fa810f09fe154a27bc03b0c7612942ff90f30c6202044dd8a271d5e2ddc8c286a889d318ec318869719ca191425285ff09d206448798081014e0f8c089816489d34a8c6e2907b09f251da110cb6f1445045618781c7061e07343aa403b8076045401d9155242e1ac4780889b0f321ec46bf803b22aa485c5f1844510a61594106928d14da2af48028a8e841b29ac546908b156504568aa8e59011221542a2403b9e02226c25287b10bfe35f472c808923be00ac016853f0b5e16cc93b86cb0d6e3d4421e81390c3a00ec10683548077045401d825318061f4456a420d89d24fbc3aa820d044233e4393424b89ee092a2b4cb7720de2a2a2b2caa7251a2aa228cc0870a31156654d80308a7f3964044830f0616070c1a2418989ea2f6206dc5d50b562a6c7a8878f10ae036ca1e81890a7d02063d888e5094a) (ReplayFast.packedGroup 6 0x842093c62b1b4613d427e8b170062360c0818e6e823309446a140f18f6e0a7c315809905e213d458b40d98cf6029631580850c3e13d40818b171cb10266315889a810b19ec6d140798abe3eba02ccce31b1a074c402403b9afe287401d80a513fe227c03c877d00b20364042846f00fe02643db83490e462cdc39a81ab0f221f44586813b186e290c51f8a4513ca0acc1ac8faf040615540f082050eb502666268c930f82339413a85ac810b036401d80a513fe1df402c835d0232049c0b38855239201345f1816b06da21e461b8099010a0be40d58ea906920c0422281f901e229b453286550b12422476d9503109503c62ae80f1097612d4547848519621fea0b5c38d1485059e4ff8be305b221545218a37211643aa093c8530149046605280f3809a28b2078d00517c5036602c803b014a1df406c40cb9a22339406540d995d627fc0658ce5116a3442065c7b711360dac58b84710b66017c25f40a5814a01e453080f3146a347c52a8f1b014a03cc51a807914c200ec501877d02320b6402c863101961f043b5889b06d6059a052c05901961f0465080f3014a0164065803b00f20364093803b00f20164078877d1f7e28fc1b681190ed6059e2fd82f681b303cc0528059019600ec03c80d9024f292c9e28c370ed617ea06cc03b00f2036405280f30c62016406587c111360dac1ae812719ba059c3488bfb25461e4412184b70bb60af20b3ccdd06d6187c30e8129230247e42e985db03b226ec79a8fed138d049e3be84db02d647845218a37147647dc39c8cf1090e30a47b5847f108a16343ee87171266417c57440f3946600ec02c80cb01e60d743e088750cb222b445483bd0fa21294838888d162e0e846e58d610ed61f5a071c2db17ad036603c805901963c0c0d580a501c6036461b8a4b147e03c643a8f1a81c701643a987c1196a3c0c5b4807f00762c5c44d8ce50bbe3244137826910ae1f5c34a8ce90bea430206cc7530f8232d47818b6900fe18c444d925504ea04a425b91470fc6187c2e38ea30e4d032e03c80590bfe1b8a04cc87901e20f02042c3bf1e3d01666bf8a29143a021401d8ccb01b201e43be805913fe2f8c2ca8ca3144e572406588410b22163c04c40cb875e2f8a04cca1b06da30dc17c81b11c7623e44ae8927050e181c6308f2e8127150427f408580b221546bf8a231452016495680d910ba01e4093809301c602145138a2b143a00ec3be805917c616242de848916ba210c41f906d095a0d1c4ff889f0b2a21f40658a5d012e31d40d880990f3a22ec482898911f23b24392412780b200ec04280e317c616245f181f3012e16bc1cf8126812701e401d877d00b22f8c2c480e30b7a11f44ff8085144e41b404984ad255a2ad452d80cb02de20fc4218ca31632214c42e8abd16ba129c4ec85ed073e1c3c72f8c7519ca223c4fb81ab17d61a9c124801b02ce153c36080e7044e13820b7d2ad156a2f8c2c485bd095a0d1c4298abd0db2122442582dd1bf9038e03c805917c6038c513414186fe22ea042c059010a03645118be30b1233fa06cc85300b1032e0b78bea810b01e45f74059946635fc01d8079010a050402c8fff10ea196442b8fbf14aa2a9c51f8a0d01b22aa436c884b0c0e4f1a02cc0cb0282175c01d877d010a18c42d7805f00b2210c02e88770f6228041d6889a80b301640428190842b215c50841918ca636e202cc0cb028218c479f84610bae16bc04288d30c3e4ea402c8ad101fa091c1b7907a828300ec03c8085019612b40a0887508ea15a42ce945501b20a3c0c88a3514a20b641e590890b123aec425891f0db226147904191851e229c43a91e10ef228ec84485891f320d4c0c88b5e828300ec03c877d010a032c31884db028213a4420884300ba289c43b87b1147628d444d85bf06d6024c3548ce705f2059c0b8920300be08544e344e9807601e4042863109b636e226ec4fd095d136ea8788770ca648e402d950f0c3e0f0c91a4085810a28ca253c1712b563afc87744a591521f4460641f396323394447860d049203ac1b3408581e60d7432c80cb03e6175c43a8079007622a43e880c5010a08c21aec079144d07ce0f980f286a710cc30441f380f200ec2b488750b3a0a3c4ff8a29144616246a0850f1f322e4c01c89b7163217fc40087e103231b6457940f380f203ca042c5ed173a16bc58b808509ed03ce3188b190bfe1ec444d8483162d032e5198d7f0196064401d80791ffe1df443a86591f7e29545538a3f141a03641b683530aae0fdc079860721ce3ab49f6415d9ea22f62065cd7f00760644065863102ba194c00589bb19961a44456805d02824a8c3d883ff1136373461d4191946635fc03c8b190bfe1ec40c88875019607cc2ed823706b91166553874514d10d7645487d1234e031458541f3807601e458c85ff0f62064443a835d115241c43e88c0d162e14042dd8043144e1df44ff8a29143e271450e8ebf0e8a21d40b88ed503e6069c4878ead0372463c379435d80f2064411bc659144d0646065803b00f218c40ae869117f618c458c824f0bfe154c3d884f525650576155861f0c3a176c0ae40cb9466032c1ae8079137615a206cc19114a9035e23f8f9915d1032e318835d019601e401d8eb50f62226c22c83b1199a09ac13a812f0b6616ac25480d701b22c4c40c82372825))))) (q (q (q (ReplayFast.packedGroup 6 0x2495d41278f6e1dc4682891c822b40447bd4099a1962a42013ca33004e065c4dd80250f6e01649d58db90fa2194c3c78791013210e43ab8ea91ac205f485c803f09fd02663db87910f1e18ac04c84f504d600c4094861e804f009c51940d98f6e34443c88ce3166e0ce47804027806600940788875004e0a1c52d4027804a03c402c84ad007628845168027144500ce01287b704de01643ab887f1d5211b458b891d133201f2013c58310ea19a463d8e37207a33b482b8352804b35fc50e8a33004a00cc51689bb032e2e849334025946600cc06c8059022a28b425686a3024e28a401d887520ae446c3bc891b1322247c4aa95651456288436c8baf0b06009c012884a824f215c019411590ae2172052c3f923160fda03cc5270a5238da013c91b024e009c1024033946635fc01980a5275500961ae802500f102965148a1d00660294967803b028a065c0b78b550cd219c4ab28581148a2af48ad87df0db22b9c425896705c23f1447d844f0876420c94640a58066288c787816f0076050c334906f23c2045451c87d9056a259c0524143807605bc0cb8a2d0fb21f6c48d814305ca1df4510858106de01ba0a1c16f00b228b415a894b0fb61f64315870d0fa212b4351826702920c940ed8143022e05343be41439236264445d8142829b2bd40b3802f2bb10526516826702de18ac0cb8059095a1a8c3ed87d91236264415a894b137636e480791530287064422b82770df21bc436e81ba8283084c15e412795ce246c58388bb08ae32fa04dcae712ce247c36c85811f32212c57980e3089e421421d4073878a0ab482e901304260e3a019cd7f068e00ec43e8033149e296c52b8a510e7e160403990cb02d6049c52c877d14061b6407f934527ce026c6ce81b10e81026e2c088ab216625a2039c03b149e296c2c083471d121f643ed816b10ea1584837403390fa28b41468267056200cc5468a0f0efa432c856816b10ba2acc04d883f00e64f9c45b8141262e0df41318ce68283142c62d409ba91642b42c0903d20ae2b9c48f80e310961b8458f88fa80670ac4133828d145a016425686a30e7e026c504877d062a20fc42188751cf205ac5478713268a00cc01b8c7f0a66149c45d88b11f5e203449783ed0b2d00ce9a2873f0e26050401983c7116205240a6814320920fe418182b3117624bc4c081e5000a12320a0d345028247dc6378675133622ea0a0c73f02810c5639f88ab20ae0b5c1e38319151e47449a28d6d226206dc18a8ee086331cfc0b5858322362b9c48f83191d5a3dbc03383f28633160c42580e3089e0bb617686f48137016425686a3219642b40b583191086085c3be8059095a1a8c04d89fe86b313d4290409b8b021cfc52e8e7912260d6449890a5184e2c7c04d4319a15a160439f903d20ae00e448d891f12ae264418c80250b32157c22788091f5e1ba4425835d01c62ebc508435d833a0792158c28d15aa049a0a0c91b192e44c48cc814120bd0a365168059095a1f4c3ec87db0562099c1468a8d156616040b588750cd238dc3bc8353920e0d4c580428d8fb21f4c256835d108221d445088a302d62a3c759828d201e297471b82170b32244c227902486bb1f6c3ec87d306ba2a3c759828d0b0233b4037891b06df1a7c45d435d8fb205ac3bc82b512ce029451142b1945228b4133812700b212b4351826f0f322bd408b87db0fb21de448d873f0b06081422b86f91056167a093c39d0c56352472c87bf0206049c7398d5f0cfa01020ddc80f19820ac40dd406f8e7e297467682b518aa01bc033844c850f29446bc8a58840b2644102426f873a2f1c5ab807c842334b4425405980b235fa0b5c62b050e09bc340867d1a22059c02083a1020639ca02cca3300b22872042c58108fe3a04748915b1715016604289bb042205ac3db8085145a03c49358875078a0f1c351803b1442287c454866d122a2b9c48d894506ba01645e3435d8e96393c00589ff16da243c86a886106fa0d72108c16b010a28b44dd803b078e03c41088ad486bb0fec70882fe842303c43db83bd0fa21f4c3ec82b51bb21e3c5128d1112ce4f4c5c68ce306921c0c78081d5162e1d642808abf151d05ae0428211137605ac13386f70b6e0f141e386a31452287c22a8f430cf62cb414388a91456249436c8b6684df1fe43fb81a504dd0c6645d88b684cf00ec51041a58d020102052c1f3157d0216516803b010a029464e88ab10ea03c450d40a58fa6499c3db87d10f221e3c9e9834904d2338c780836b0e0606943e98e4b014a065c456865304ce41bc5478c9913d9099e3db83ff02ce2b6430f40a599c61edc0788bc720de07543ac8a8e810b08440528c9d115622c4520883f10ea194c3158287010a099a052ca2d0422029437b8319193a22ac45888751436194c3158085810a187c27a84fd11da040c56f8b1715ea2bf48d343198d4632744558875042e286c3158b2d14ca40548568359022e403c57a8319178e28121acc8b721aa1e7c15ecf7b1019029601d8a7d057a00ecabe88ab116221d432980a4857b00ec5318a77277a55f445890cb14fe194c143c62b04de3444093426f8ff21fdc02081090c4213d43c392b2842328b4935816a840b22ec0c841f38b06379a0c8c55f21aa203a0b5c03b144205ac514416f943621dc676416b943e3bbc511416795ea) (q (ReplayFast.packedGroup 6 0x73c881870308c63ecc0ec8ad90136194ca5141a7963a1fbc85c41498f620d7c58a87691b6213d49e995d9281a05220a2c1451afd053603787b1029a01bc3d88403034e06c49c98b9a83632c5c1b282490292226a0d3c7b108062c5c6ee809a82df1b643968d6d05ae05a448f816f1d25053631a84828137026c30f81498c6e00c20a2ca33001205140a4814d1376287451381972756352c5cc8a2b0fbe2b9c50d895b024e27fa0a6c14d143905a636c872d23720b5c81a884a829b052401d8009028a1df4037880110fa05a441f88411086289c0d388a3114a28ac1e289ff144228a45b0928f1b321cb49a28b071cc646644a9814c834f05a4420806f029205143be880110fa099c5158a2913fe1cb46f388c116c2398caa0416980de052401d8009028a1df45138d4b144205a451583c513fe46e448f8ae714522d8439686d905ae3a9c749884b02df06e48a280e282d31ec445588ad0fa2194c1ff91a71b0618dc11241498012051403787b110021c343f18791047205244dd8197143a332c9d581691a964aa41428a1b0aae27fa0b4ca3f16e628320a4c06f0f621f8c3c784f507fe100c84991a7044a2c5c1b18b9b0c6e360a0a2ca1d00de05240cb806f029236e4004803b00de20040a28149144226ec5138a2b143650bc3d886530cbe414461181690cc61994483898712362584425809b1f86576431b803114523a9c0be89e3039a2b5c0b7417d8e6206bc8ae416f84aa07e40e680a522de115c61e416990920b8416f8a2911f6113c2cc41498f62100c1ce8bc706ce18dc31a9594828b01bc3d880090fc6054c7ef83ff0f2213d47e195d90c6e185430c8167044a091c134824307c60c3c0208b0f290e0a640b241438cb221d45498779126e046e2c1811a826f161c2c2890f213e26047298b530e61046e2cd811b1f0d04a6667939e813718d4104406f9afe00242ff8a33007601bc3db835f16c6224c09b80730fa2026c52a8a03195e04a451a83b11a5e09d4870409b801217fc03780730fa228cc5138caf193a04a450d40738f6e224c5b181370f221e3c13583e480df01bc00485ff146600ec43e885d00e6293c52a8a5b14ae3a2452c90ff24d21df45018baf011622a4a0588b110823674145872b036206dc4a981e4811725ec07f8baf0db2022c42088771b3a06c48c3408b8cca198c455810b05160b645ee407380de21740048a33007621f40a4877d144e050c04d8a2100e62acc5078b61011622a445883f123ee210c1e381450aaa2b9c01c8dd703664354430895706fa2742045cb610cc619940b4884110862294826808b055a0c8410993168117022c7a3859882d319943318b611156414404581458ab6402a045cb0921aa40841be816880e721f401d8009146601bc0a4877d144e21740a1809b144238940be85b7037638943318665034e19943318e25193a28441159345176e008c03989070116261c2ae825b0b72166204dca2710ba2a0455a8abd14261b649a2809b0b6e05144548edd23ee311c4218217251e245c7318957029b3fc40f241458db21c4c33181451086085c5968c9f251e2c1c731898304b64a320a2c6d90e260b5c45590511f223a9c62295151bce3e7204dc6d91502039454891f727ce026a0a1c03b001228cc03781490efa289c2ff81451d6605343e98ab3028621d443b816f148505360a48009146601bc759803b028a1df4513885d0bfe2ad455e90ff029a502c522816f89aa18dc31a8b171aad05363ef87dd0cca228445382d7208e2304749409ba1fe0394548937b18523b746f3809b10864a3c71e816e8137352c04d414980de00242ff8a33007649a40a68149028a32ba0a4c8591d1a0522037c0090bfe28cc01d814d00de0d7c43587290eae1d6479a81910fa232bc0948a451b2628d20c8c7b70f221e3c4cc93d3069101be50e8a2900de05341338a2d001217fc5198caf24d206420ddc8b107e23b741e383c50aaa3d5a0c8c73f032222c41f88edd13fe0f1c1e28a5d1bad064639f8e250efa0644452814313fd06463328663115621044ff9515032105f600485ff14661cfc65792690efa05f439f8e25037622c476e83c7078a3d5a0ddc73f1c4a19946fc81a78286327c4528191a1aa526a0bec6630aaa0fc20a4c85924d2352c6cf8659202e3e1c50581a680df215c5168267145228cc3ed87d9029a01bc3cf879d1006022e61e86ae80df1cfc0048a330fb2053438685ff0076288c4488bef196e437476e8a1b011605f44ff806f14ba20fc0a486f11302386a0bed269073a15c20b7cc3d0d5905ae7908b2e829b002451341499dba3c1c48741438e7e297482b8d4b20120b5c5738e931d4e5452094d2b1112a18dc44c412785b20db412b8c3681e301b418b84d305fd016622884471af6243a012c5832a290026004802501e201640948a3280b34b2c3d888df21f62d8c449812719ba016467141298012009409480f110ea4b2c01d90fb199628a45108a2b0db235ba094c0090f621f8c3c8812791be3ad48f8833281e3237c315867b04f103669228a0e80b309d4767879518be13fa012c025146600244dd896d11be18ac75a40338ebe1a72013d5890c3d009687d8009804e002442b89bb146628b40cb8ba11455002601280590f6e00cc13780d9287a33d409380f100123c0496e8ce280132c5c1d0846d0f96) (ReplayFast.packedGroup 6 0x46c07b815d14362c8c7c687d102cd03de5108875144e232c83485fd0eca1dfc511408b8136011405384ad0236289c0458a2d14362df443b8b23203640243e9891f130a2fbc51089ff138a288c9be8b8521a6445a045c0450136002c08d80a70286289c0ae86650cc6288442b816d145a2df44ff808b122a39ec49d8b1f01ed022e022800b1996289c0b6885d0cc6199400383eb10fa2df44ff803912be065c514808b1455065e43b88a70fa60aa41ab8ab306e60b5c11d416d90ba001c1f5887d148229145008a430fa6022a0aec11b032e232a0a1cccb095a21d4513865911960574516411b813601141a38a21019204b207cc49b0c3e042402040c990ea289c32c900300de046c45489370569029e02280a701f2050c0648a2d14362c8c3e887d302ce4da47c64167800e0ca41d388fd0c6e52840b340c9828603e400380a706520e9c022809b07be007c42b826d02da18dc31a8721006206d4064416d913604cc3cc865320d23e3441f8a41147230b451b4143808a026c0b686591442050c037416d937229ea0a1cc53144d03e600380a70652011404d801f02862fe49718bc115de0ef4206816d01f2215c2b4840e82db09b4a348234814f011404d80a7025a06c45168205143621dc5918b7d144e40248018803123642ac3578a8d139e05b445d421390ee2c8c7c688a7272d08160c98a208363215c00380450136029c096800b0dee0fac43e81b1040a289c43b88a1148229145008a390116290a102cccb0016289c3328a1b145a28a451089ff14562df40b441f39f2618920d8cf8d0e79064e51489ff138a287c0368fe28267187430f9181289504b606280070c6e18d457a803104920f3a062c007072e226c72c8dc109f61e2c9c3901e814f28840538e6713b2274c65489ca814f28345098ca91409026e0968631018a029c02281f303622fbc022863103e606c4516805d000e289c83488a917ca22b4804876509421f445b5889b1cb21efc26e89c51446026c0c981eb026634a423e8f2715d1026e56c9461013636f4a0441b180ba175c42b85af20d2096467b412d818a029c0d8812c83e7001c0f988fd06a906c600381f300ba01142ce8569114e06c483441f3800e234c45e412d818a017405384ad008a332c516812d02bb16742b487d3114e289c5148a230b122d7c36d884a825b0114062805d10ae08dc83440c5800e01a40038397018a18c425582a11cb1031602280a710ea04442ce85690fa20ef41aa8007072e37640628e59203e0d8c47684af001d044643a800719a20e5c02285d70462339444584a510ae196496e8aa915560ef45d040a7800e00640f98857014d035e75686f0814f011425480a700ba28b406b86310259035e2ce856902220a3c4538a27145227fc4e28a1f1446162406b906c825b16ac0ae85ae814f01142548007072e081443a859d0ad21a5c3e883bd1a22031460688690b5616bc72c808d219a0d947a8812d0afe10f405381650881081600383970c6212ac15541f3800e00640d8c3a7065223f4a508ce481cb039400340f59e6e180a072c32b227d026600383a723650206145882080cf2a443348a81013241bc71b8e81051e14d40a58c20808b2e94003403b8b063572004c11b163e387a003c009009a2874022800913fe02045f182670b061664222901700ce457c73381b100761b943db8735145a28ac003868e8103289c133800917c6160c01d88cf1e9e0dac3208045199627fc3be82f7035632ac1a4407981ea184a01dc03b1afd001e8b585830b3219548368c2921a6366449981e3000d00ee0228081001200ec43e804d13fe2f8c03c80e5145104a672d8807109503965108a1d03e600942c1885d040a20fc4218a271946405c8af8029163e16647ed89b1089e1bcc3d5916b29b628aa03ccbe316061df402689ff17c62884012821310f22c7c2cc807914ae296c57d873f1b3901e65f189ff009a28a451385991086009438681f3165a113c651890f160e264c42b898103e601e48b5848f112101e60728a91025201e43534213943a28a4102cf99145a29748c341bb95fe1bac17d414585762a9a040c1b1008a00245f1889f00760514665808110aa2c9442595c9145106ce07d90d714710516467881e82870e7473781c3166504f632b84b8808b35fc004885500122f8c133858302861edc4298da9009a1b9409e8b15144e405c2cc84451df20d2427281d10602288c256908920da481432a8beb085604fc02285070c12182c08f845b10f203d449e897e827b00245f182670b06050c3db8da905ca0d1c1ce911509be2c9c63b8b0d0082072c2cd878f09f213bc021805f09ca00c46698117015a01c44938935144e2fbc354813d0c15050e514814502860b9401d8a21143a00245f18583144e16642cd844f143621e48ad885517de288c6308edd1db617c20a2ca29143a002442a8267028600240268be30b0605140f985990b36457c227805f20aa06ac0d8885d145a2fbc5118a2b22d63b7476d86d915f2536a0d8c8530011051651381438012233c33b406f8cb2160c43a9003241636642cc860917ca383c216861a801328cc50e814500de2004004803b14421de42c18a270cb2482c6cf8142829b30fc3044149900208dc43a8a211452289c2c190fc828b00ec03787b1028a05340a4800914363cd43b58ea919aa))) (q (q (ReplayFast.packedGroup 6 0x1f245d18c33181500669c38424802335fc003801111a2006433b8019008a001c00888d1233a23cc5f1805d0c9204c407280690bfa227c592801d005604ac5bc8b590f321edc42988590ef609340398847280e06ac6078f190de6022e1068aa680e717f40d9884b0b3247442228f1929c219543494045800e004400c88f316b20ca40228a150061011600380110032467419488668033004400380191352025400889ff00e60c740228019000e23445b1886b01160c02039c01100e6006204ac00711a2332c1eb84d680e7002c00380d513fe23445b1819b21c20dac6658d1880d3215400840458022006400388d10fea01ca00cca2d00ba01a40228011144e001c4ff8be3113e0fac42a8b250336332c0d98019151a29040a290d68033399c5118019145501a6429801080bb004495f8006807b0cac0c0808301d1008e2348ad880331cfc24580ff0db2379c7848b1f0b322f84227866129b500465198019000e0044067832b074e02b4011804507d63c044c6803d24a630ca01ec875144e1964801942117ca37b2008ca2d004600f4034805d0032011400894128117001c1b58b6b05ee11b465340698f6e001c0628c330c6a0262008c007066a004447787710171004609680070f6e2fcc8818759143e289c2ae8011014e3c0461981cf059257f4a76914c80231ca400882230c8e12ea02ec03d004618c400380951e022dac23884f51b2100f6022803d155601740378a80807b01740348023011600f406b87b70eae3c2c43f8ea90fee11b4231899909fe1e5201ec03d032101a601187b7000e006419a805d011601a447787710036335438181950156307c2318181243e4af4461803b00823b3c815825280d3022c32c80230f6e017443a88a90fa21e3c9e98349099a32640d580691d65017605e8a1301920c7402e40bd819221d400c8023008a001c3db80bd0b3a15a43e888a70f2226641a4847108de2dac6068a271e6a31ac51b40c9812a008a05bc31f016d02e661980c8814f001c5b583a9082e105427a8ea31e4a08b200cc019145901760228aab004602544c68a1328f2029c065803d8fa232ba00cc00700320e9c02280231e0200f461981d318ed00f6011800700321edc43a808b0cb22ddc4548c7b18d60ef43e88413162a28ac3ab8a1e803301740228f35000e008c3db8019007a30cc31a8a1b01330ed427d864c807b031450d40198046006402e8875007a196445487d103223c2c5e2403d808a274c5068e6714f50066011898d00ba008c02280070f6e026401e801908de2cdc3c887d11b6602a431882ee815321d42ce403d8046001c47380450eae12a451380a9077a00f405386310312240201ec4a90f6e0d0c00388750b3a1f443c8878f13320d24895847116d613fc25b8bb1007a062a04cc0230f6e001c42b80191e8211bc92088d30b4618c43228b37232a055a02ec0230132011402e8023011602e406b812d0426286a06bc8750cb231ec51540b9812a1edc0038759192202e40968c33220603260ca8f0081731edc43a86590b3a00ec3e8814c812b1edc0038723098e006202ec08b0046215c4ff805d0356073c034c00b00d2332c5e2812c80d3008c17b836b1e022f14619405d804601743db804506923aa43b883df27a64c043c787d10a96152465781f30ba50176003872f0031008e5168a290116001c011805d0656033c1d3873f00d2025405c90091436288450f8b7d203611542ae891b1a7a1684357811f117502e641f884110ee28e451b915d23523a4204ac007074e4dca045c045144d0176022806900161cfc513805d143633ec4ff8a211cf62df480d900905ae3a4c1b981b91989017602280690046289ca09800707d60114056805d017a02a4045863103f22fbc83484a116d608cc72c894d143d022e8048ccb0cb22f9463d8a1b1446406c2c48d41123e212c6f789851e423bdc5e6406980d228b2042c55d038901a6022812d10ea001c1a383eb2236289c5e2865916ee2f945ee814b10ae02e202acbfb01f1008e5168a29008a022c3bd80691436289c4e28cfb16fa406c804891b123e2b9c4c280551442008c5f78fbd14464df475f8c7b010a445c45d816a804733ec804901b16fa247c4c28ae7138a278c3bd85b710ae28ac3e986d917422ebc0be8e2500463a9c6528e4880ab0114513808b00d2286c67d900920362df4573891b138a001c3bd9413074e39940648bef144603dc318889b1cb21e64044830b0b66107422281390de2035c0758845108e3b6c04a805481ef3afc2c4906d1176456c04a8ae921a6035a064c007074e032432986590c62226c72c861d09fa1e0a064c05d119501a60228069019203dc11b810a81ef022c0648a29144227fc4e289e300da32ec46e40c980d2011411b80a680d301a4064810b01ee28b2085c007072e49a406286370c6a00c412492dd06ce102478e40f7808a01a4045877b144e37445148a2113fe27144f1806d036e3afc46e909900c244e44238af91fad03260228069068e03245104069814e01a451640a78c620312034c007068e0fac43a911b115a2f9403489c51446026e3358bdc80d3001c034811110ae0062045ca2d011601145f78045014e046c045809b095a07e442b8a270cc6199442e8a21143621dc5be891f12aa28a451587d30db246241ae810a8117011404d80a70116) (ReplayFast.packedGroup 6 0x82ca04407b808a543c6dc40278ebe004431381891ab62d14013816710ae35646e084fb16b60104860876e804f00443138d5b168a1d7c08f85e50aea009c33e804103da0b1403d8c11068208d426186b2831300444ff9517031226ec66588250c4e18747a893388313047c2f2857513762094013c627004e1b3a0bec00714be2924a2782d906da32748f0855701e20a148488961209a0ada0b4c007008a03dc03c89ff002205a455c8ab52742220c003817d0b1605ba0bec00715721e643138167191229020b4c007008a03dc4ff8169158e2f7c52d4169800e03dc03c81690b1601cc65e816f8f321f8c3c8878f02da1d74910946a82db1e44077883505220b420b4c169055e011400886270f32059ca74416b8fc61e443ae857501ea20dc14b921a82d3001c008862713fe22e44fd944d14be06340b484c91f5a1be4423836b088a23740b3805f1ab216d408181390d72187a0b4c00714be27fc0c680110c4e1e640b3c7e302a60ffc84991a7034a360a07bc07913fe01cc5168c89197a1e6407b8a1a828b004c05d4079945201e408ac8c5159101e60038073022a27fc0a28a2d0ebe01e42c58d210f321f8c419854f02bb470c513407990ae3224386801100f2055e50f8111144501e6022875f1f3e353438685750bca136403c8aed0286294203cc70d0f4a245c48289b7127625dc02288a917ca36e451190711fa61f842c480430a6201e20a2c073022a28b4167875f028a1c3442b80450b3a15a4453814d02862a2a0a6c0451a421e640b04145945a01140a08880828701142c4866921962e4c8598be5184105063af87990fc6490a08aca29022a28ca000c04520663e7c6a689051276244c64481b720f2004c071800111ba38ec8184115822a3484039412d91d6578c4cf411593fe00442ca811500e604b43a389e2825b1c347fa80450f4e1e946a6891312fa245c4b28957025a279a08ac9ff0e1a00442ca83eb022a01cc4f18131808a1e9c6a687a5122e2594489897d12ae04b208ac0070f3222e43bd874713e61b9c3d28857022a27b402789f0825b06dc14182b90406079c00280010dba373c0cf411591d61d7408a85751dae2fda08fc5e50aea1d7c00d81c109c611aca4f411b8ada00660c28018812b004c04a41158eba179485b9491003a2d1442789231a0d02565838913128224ac04a8074822301142c4906f219642cc81d828f184103d62ba875d106503c602290f681d701142c1812881d3185c5b240118022288206cc0451b2a262c145880d0fca381c38c4037808a00dc4c58140817301144a34095808a2e3a008c00b002228a2034c0450b0240f408a8e23014d00464ff801100e6232404a40119afe28840058a29009a001c022801100d227fc07480d90222028c22a8095159e2b0455786d901ca02e4424900302d103a607480950e8a2b1452640e9800e01145398af714be1d145b082d7172a3a446f380b9108e1b6c6518afe81b30114008806913fe20040398c89012a11643a28a75146e220403780fe80d3002c5108a29009a004407580d901ea046c84780e901e201a439691251465046e0038045159e2b045578a5f20a2352c5b0816e81eb004407580d9220e03d2075c01101b212b407581119002013402283eb00e6423c6a680e901e201a43968aa9158632f497790031d1a3fe471e806d0217382c3574069808a01a2074c0451a9a423c42482db05ba03a2075c04d0022036407580f51912423c0788857021503c642286dd01e1042e022929310962a5c51d8583197a03fe3cc80f78fc60b0a07ac0eb00221c3406c84ad10ae001c0228aaf159e4daca0c8a9523a6265c5f28f99109640f4859843715d2076a078c6db1bce06ea075c0450022036442482db05ba01cc8478d4d01d33f5c2cc40d9800e01140268a17141a283c50c8cbd20061e9c4428e8d01b20e141f79067042a282206cc045000e285c0268a191d1a221450787a7200620040578a0910ae036450880e520ce246c7ae8120802300446bf40e5808a1f7cafd40d7808a1cb46b68f9f01aa2b4c83340d5808a19cc456814b19e100460088a20819701147cc8f9f25de19a46a6890f20ce182447c84330b8903260818d59080500460088a28818b19ec2ee85752b0a1b3c30f88eb2b1102e6022821080d30b5c034401193fe004400580b9017b1cb451540b9812a01ca055c5dd0aea561436b8e47133d025602282d700d221144238ffa80d301147cf8d4d2b26243c729884b05ba3f5c176405d91d6436c1678d890f3235643e892a302f230aa008cd7f009a288442b8a2900d201cc4ff800b0fc601745198045249623ac00888d923560dac1d94011808a35347cf89f300220b5c6f38095014e27b453281b70e9241e457f40a7808a42cc2f54095979e278a034c07313fe017405688010bee0254883405d809a215c02e8d7e80330e5400c405d944228a451989ff001601cc4e2806d00ba01146a68a1d26fa01a202ec8eb0fc6405c04a805d23561e640c9409591d61f8c3ae85751a0e384c07782c7006235c40c287611aa60692039c007146101a61c080f080bb001c022934b13e6353407a801103fa3e7c6f3831b036e243c8598b930506246a022c00708bd004677a81b706b5001e00888c5000e2e94003801116f6200402e804500210176510806f144d011600388e117e6)) (q (ReplayFast.packedGroup 6 0x80c16082b7057600e44af811f020f041c78a416794660114190820502ce0ccc083c21d08e211a43b587af020e076466a92a3001e518413f421d8ed611bc2eb8f4124462f0c3ff8ecd0062236c10e8f2a864327fc1908072867f1ebc3ea432186420d52199c76b1e290c86199804506420b8a19cc6330c5e00c2190c2cf0ed61ebc78a832119aa32d423888bf256a0764007878106c6007c2048234866701143b5892c86431ebc3ba431f911a336218ec6271ab60a249858041270e1dba08dc7e311d60b3c3af91ab1076046c6ac40338fc6424c3c78107244200ca022c0011afd00260228008825301140944059808a01620b0c04502c1087e022821e863701145e54007800e335a18cc0070c090c5e003864e862b001c2034303800e14f217fc007219d0bde022900285df01143644201808a0802176c04517210ba6003856285c301141dd42df800e11da16ec00710a10b6e022843085af011429642d1808a4202164c0452b2d0b160228d6c858301148dc42bd808a42ca15dc0451a950ade02290508563011482b42ad800e366a155c04520790aa6003833e8543001c4b74299808a3e0214bc007145d0a4e0228be48523011463d428d800e2c42143c0070bb10a0e00382c084f301144324277800e300213ac007198d09be022907084db0114993426b800e0eda134c0072acd099e003936a84c701148184259808a402212bc045252509560229170849b01147ad4243808a2e4a11ec045131508ee0228ffa846f01147604233808a3a32118c045175908b60228bbe845701145d34223808a2e8210bc0451151085602288aa8427001c3084211808a1822106c0451159082e00385f8840b001c2c54203800e297a0fec007142d07ce00389dc83cf001c54241e5800e2b1a0edc007158107060038aae8377001c56741b9800e29ca0dac007152906ce0038650835b01144434197800e27ea0c9c007149106360dc80c9270e1a340c641918f4e2a820c5c627029a03e427a824f1c850536313861c829723ac0d94147819206e41d58622819723ac0c540118cb20532000ca2900e6004400085cf17c500460268001804e035c0138a2b002200045198007008a1cb436c80cb142e283450181b11a960642065c07315a64104022872d0db206c405c8d4b14390046039819313fe0044519404b808a40ca008c0450e5a322436c81b1000200442ca92ef1ada465c5138ad30172244c48b8029120a243c3329065125625544af898f115a08f40a58147035a06d40258a1b019601142c784e70c1d032e2db85951d8603240f28cdb086a032c48c404b909223740cb804a836b0114000872d0db206c46448a2715a602e433283eb109606d40228011115a0ef466581b981923a3c0dbc62f0f66120a0dac04508a506b640086ad1c7a33c45114197836e06b47708061085e23e20cac0c906c639cc9c38bfb031b13ec31240cb808a22a483887d1008613f43cb8625049e2fea000c00110aa01cc00080cb004e27fc5158be30cfe2a442c48045145a1e6c17440cb809a000601380d700e6000400880cb032628cc022880103f2063431380a51406322451a8d5b0192187c329867d115a1a8402040a5808a1cb407292ef0db206c40ca9065078e45c448880a4832b01143968191a2e202e20c6c72d0db2039497781b1031a2872065ca330326000416788eb00e6009c008805d0196189c0c589ff1912065c36c81951475032e022872d0db206c46b682cf11d6067c4ff8d4d0196419c09d92a31446286c0c881b39ffa151a0d8c0450f4e0a4c441419f808a3d840cdc0451d8a1cb436c8d6d25de419c724907e832f356c06492a30c3e188c35f867d09ea164a0c9c027145506462ea8d590c7a06141ca812d24a1062e2ea86270cf63bf48788132800300045194189845204c2000c02700e627fc00080d7800e50b2000c045004e3e7c94c8011000228ac06b89e715a60e0407880b881af06dc8df8a1c8003011494c800101ae1b646b6818b254606241148cc90261062e0228f9f02763534833413191d64a8c41988350ada248a06bc3eb10024a640984001808a4a6464481910db235b400089e513da032c0c580d713d10006022929903224bbc36c8d6d11d60fac4008c890b2a06dc6398799032e28ec0c9822914ca41e400086270335000602281b71f3e35344878b071312258c273800118e1064e02281b71dc211149778f9f0b2a12b40c98d4d0172243c489866f130225f445687310a06051c71d8612832f06dc770844518e61e644758c890196189c0c98229032e066e6ad84032546187c41a867d1245065e36c819581ae28da0c9c6271d3d032e02286d90b12212c16e80ca83230fac40081318b2a27d409882ae831b011437e9171121d062e47586271ab643c46ba867d1c8e010204dc09b20dd0626475818882d302ac5fb86390f6a0b340b495ef1c064a8a0c4c0ab25a205a62ba90d90155009e514802717c605a44d6807282d303cc0134127808a45fa08fc007008a297c524944f024d04560228f62804f009c03980f78cfe28a2013c115004e28b203cc1532a31009e003816901ee01e44ff80110ebe01cc013858b023e1f8c97a8107820e20ca0b3cc892839047e0228857191201ec08f87991ab2220c3198dc102060dacab5411f89ba1f8c4948225144a469c319861f28c2) (ReplayFast.packedGroup 6 0x52e0048a3307d6002c00081f91b5607fc0a58a2c820307e41f58009020207fc09f814b9456088c1488085143d04060058ad3000202b41f587710036178c0808acb05ee0e1c09f81151db2382c13e86af0082153c87c413f801228b205fc62f08e213d455685208013002c00440b7ac16066a04ccf5d203602e2004c04d001101165e18d63006100265198045016e00243868099100201cc05f806d815a01b205fc143007628244e78c2714ed0116022800900fe02dc38680991002055c46240b790ae002201fc3bd042900266bf89ff00120702008c799055d002651981bb01320044022800903fa284401f8a0922fa0754502403f83fa0fac1a38011008a08b450280bf07aa009401f80b6817f07f40228011045a28141f58347036a099c05bca071386160c8298cbd1c9e329494a406d900200662fb8a2080130d5400481bb0132004400c83d5004a00fc03681f31cce079a036c04517721b944008ad3040629fc53189eb139a1ce456582af070e3c8c28585091cd900fe343817f11d6178405095390da205942b9812b062d0096343817f11d6175490786d1182e380a00cc00907d606ec04c80110d460114372814b037202fc0f38583004a00640f9806d29b2111c1618197180e004c78280b7027e05dc13080e31285006633c803f003102fe2db86a305be04d405f414b837602640da88010406288200cd2a311d6010416380191786052a133c8eb030e19e4a6981cf86d62b2a0dac01111d601142ea8135058606d431e8bf717860b34133827f0d8a4e3c3e88d95077a073a133c8eb030e3ed4a6984250082267c40e41b58baa04d44758b050b5e01049c382c706a2073a05fc5d511d61ebc09680bf056e4a8ca7886cd1062151a004c01111d606ec1a38099008a1da43e2826703b6079c11681b50cd21ebc05f90db159a04ec0cb87d10e763d54a458008845b0b641164267802201140dd809903ab099c00883d5008a2ee40bf876911d6414c65e836b0f3210941668d1b1a860754231870a845b1da4475822d05c60bd400e8eb105d24ad42088f2a85eb08b42ee87c50ed215d447584e119d6126418b8041058e0062174c8eb2b1a061ca69899e85c708b42ee87c511d62bc41678d89062e0614411801885b305fc475857505b1098603694d918da0be42288261160e245c4a0894f02ee301c0de42d98d0e177436a42c38ed602fa15bc63d17862fdc47592a31f0615b4a4a427f868610a2137ca43147645f451b42678ed202fa116c5dd0aea23ac87186cd030a267c5e182c7193508760f6927a839f0d0c210409993fe02640e0c073158a287204cc1bb002201143d7829f270e073c9518d5b0c5202646b841a791d619ecac281a70c5a2f0a0ddc9ff05c601ca0d3c8eb0cf6561464d82cd1ae1058639d873913d1047e31385d50cf604ca05fc7af026100460088a2680df02bc52840398fc605b2008c01100de00e4008807310ae492c50183ef1411004601c8011156202fc0e08a0d1002047c1018a7a823f0114386880100fe29a442b8111151500460088072817f011401c80bf02c2047a05fc039008a047c022807f059e02fa0bec659042e0a4c17b82331841004602280390022047e58e89991ce9004601c811f118a01141678753002205863f187af0586069c73a411f859e00e4022807f017f1d4c3f1833e807335fc08f803900df06ec50c8ac514c100e65138039017e047c0b08f3500e601bc50d411f817e00e402286e5023e2a1c0dd8ab114324f14569817d055d047e08f8a268407160c61385f6823f01cc01c80bf14420fac02286e5100232f4565836b0406047c51e86530cb2035208fcacb06d609943728ad3023d080e5658cbd04ca08cc17b8f3513ca5304500873b15a63c8c285918d0b321684422806d05ea428477b40bf9afe00e402286e5017e2a1c0dd8ab1143232245628a4b14c21eb414b817d959609941b5811f90023c8c284850b0d4e1664329858301a902fe5138801007202fc08f816100e601be02286e5100232f417b8acb046609940378a111406095415b891b1e46249c285918d0b3216840b893d680df2b2c1b582651fea1eb40578a51100201bc79180c90a12142c73786a70b42194c02f806d0c4a272427e8f7082c30ba4503411f83f2047ca07817c817f289c01c80bf14420b3c022876b10021ebc0378073159605841b58192839f032495d87910f1e08941ff824f09f60e546a341938ca60356064862509f63d7a05fc3eb0072035405f8193039e281c0fe80af1411073e16c8c8903b606d413381e71c6e085c3888256832728e40c980af1475035650681c1191228fa05fc03913fe02fc6448072817f01143d7876b100228e478a870519aa01bc22281cf0b4249cc03693d309f613d44e38335017d00e66bf8a3301aa00e479a80451436063450681c1158a29520c6c20518921f443f48217042a194c32c83bd01f206dc064910a81ab03545194167809e348206ac0391e6a0634513804507d603543d78167028e06dc04c81d98c6600c206ad50f148628ec1068293045a1ebc6508a3701aa2f720c6ca3300723cd450d818d144e01140b3c6590f5e2ddc10b826f077a1f444468a2503aa372c1ca8362807300e41aa41078fa2312201cc321040a01143b58039020e047ea0781fc8073011419082050ed6059c0dd81c103b6)))) (q (q (q (ReplayFast.packedGroup 6 0x40e681c317ee1562046c001059e26d419485d52c0e2a945e985730c72023453c817f160a4e3c896822e817b02f451440c59466038c2ea80cb018a03a6515819f1451032e00081f90606290c5258a411002029451a89b5059e032c2d58bf7055e0e8c3cc93c08197000439682cf06521b64222928d0dea1e640d590db045e3d440ee8ba90f264d12062c1f901c6032c00085d50c4e16ac22294d70cf603a456187f1251a1e6c0a68ac9018a3d42074c6a30b6e03a41b891e101e232741e183f50a6e0a1449240e98002175431385ab29ae19ec0a682091ea222f40628e0c8197038c18180e9019628d2071c07301c6286c5199299024d04a6762809881c707e40718b8301d1038e50d80e3025228a4519819f145504a60008129014622f409fc62f1c7d04a65198127824e28a204cc099144d049e7628a27013228aa080c0db1576313c55340e98606290c5258a4110020292071ca5914ae28d45308a550e5a3b1404c40db85ca0002040cd710c3d01de15880b4800300040e089fe80d30ac450e406187263552013c6290f7213d414f82f0801739cc04f40098cf635c410482be800335fc0808073001628cc4ff800100c201dc0a580090c960fac0c58a9113b2036c2c486690cd6090c0bb400181c61a8c030807702960024000813f0f52288c074882f004e01a404082c9144103a63d484ad0369020604089cd0b02029c3ed823d024e365414582070966316a040c2ed002604540948b07010101a60348a62804f27044f58ef5184d00060a580770002009c03080e300fe0c74004864b28f24f2c4f289c7146e1ea41768013025204540748081856a2b9c6ca823d010104a63398128829727fc519814b00c2062c09f414b93fe28cc03b8061027e06ec004882f0f52192c000802701c6288c50f8a1b13c60c749be8a211ee60af40a58ad3056a243c6ca84cf077a1e6414f807905e604240178330837704fc07180770002009c03086a3095a01fc3d481b59446278c510874d00d32b4c034407780ee27fa0bbc29317b901de519807700c200240bb818b145905de00080e3299a288c4e2831d185d01de4ff8a3300c205dc03b818b822a288c2c487a915a62b5415e8b07056901de000802701c6322403b8a1a82ef000438680091522050c0048001004e3224522807701c5053e16480a6826b14bc01a41299dca0832071c07301c60406429800081c7002c030800107d6289c01380e300fe04fc5f78c5281c7055c51940d984b22b9cad08b06816b446c08a8b0880c3215c000c0730016000201bc7a3101609740d6400193fe00045154015849235c2000c061299a000409f80150e661ea405a811515a6244c01b8a230b12522c071812915aa03640808a2081b30f5c04b81351a360d8402182491aed00de05a8015299a0fac351813f00021b941a380370fa228cc46b83d7102d00de5698733022a1ea43e982232236085c0a78b07121e245c489897115ce24d44c4894f03c60a2c01b8e3b0fca06f442386df05f6139c13140b597c604fca668001002a28cc11187d3042e053c39983470dca0fac05a8a21029625c406c83cc816b1f4c10b8653077a062a030ca2b002a533442a80b5068e04fc35183eb00c228cc56987a9022a278c5838971006d018642a8001146607e456987a90e6604541a386e507d61f4c111911b042e194c3378bdd00c20b8409381870bc21e642a780d90d9e0bf45fb8a2080c31ccc4e28bdd03c60a2c03086df0fc902d65158015299a2f8c09f8a330b6e0d1c35183eb04461f4c10b80b502971ea408a80e995a62c1a05ac14f12e2267417383cc806f1ccc3e98223042e19bc1e6812703c200dc60c84b10e31027e6ad8289008101de19a818704321eec7e68d71072a01da042c67307961f3a00ac01500e5018648b8913129e018200aca2713fe0fac00a808517c604fc08a82af15961e8c1c48377120a24ec0b2868e810b04fc5198f3501d228aa00ac015144d01860de806111fd005604289ff17c604fc00a8c8915a61ea469087a1120a24ec0b28a22802b28ac09f808517c627fc0fc809f180a000437283eb0e6604541578acb0f460e241bb916b160e243c48b80291216258c1c589351312253c4bf814b1442369450f855d0c2e07a468786af0502078c00a8715037a02d489b408593fe289c51981f907d606ec1a38ad3027e1ea451580850445059618d906d1c3a2faa074c7d3198626bc3e98223042e199433187a915a638640748bdc810b096439987d3052238646618665010a2c1c5ee898305162d9204fc073144e0fac04f80ad02ee27fc09f8be3055e2b2c3d18389036a059451141b5813e21540bbca33144e27fc09f8a2b0fa6330c4d787d30446085c332866315a61ea470c8ed901d300a411e828b130e03a204fc073013e289a080cb1f01d5027ea668347013e27fc5f1800b00021b940fc80ad00120fac09f8ad31a422a0c565916b0f4200a4482891312fe263c49d890d002a052c51081011b5607fc6878a6502cb1954704906c8297160c80b82eb0b32098c16d84e682031b942ca85db10de07fc6878a1e813f01cc1f581bb068e0024519800b000207e40808eb307b628345088a131986085c1118a091c320714042854f140a027c65e8acb0bc621bc2229295024616845034101944e0fac51981010296055e51080af1445) (ReplayFast.packedGroup 6 0x78c101804f00562f8c690929d04ca059c3728a4514de27647ae8f230362142428589bd13ed013e10181e30056013c1578a27095a1b941f58be3253a099410c8f5d01023d9c8b587a113022624583891312fa28ac399838b029a522c2c4865509ce08420a6d16b071628842c1859904b655d422d40819502160c040404f809e289a076cda5036a0532027c203000200ac5f181e31a424a743cc82650bce31a450d8a2d0f42288c2c4865521120c6c0278211145610cc37080ec840700ac5f1922f03c3078c516416780e6078c0f0802b17c60bfc1578a27145a4a7408a88551446360418d816719723b2436f880683d3000404385ed1e5107860f481e1015a078c0158be307d6077c1808203055e1e6411681150f46086411c8a7b0b06144a11ccf5d143e157463586af0cb6382a116c5f7150108665228a3904130454090420380020cac0f4802b03fb025c31f41f380024474690929d0f320dac65a8bf083d3078c0158be32706077c0fe8203000200ac0f18be32706077c19581f30115078600081e300562f8c0f4938303a20c3415787990e1211140f08f43284907a600081e9061a00040158be3253a0dac086934283d300040f181e9065e00ac5f1808b03e6080c0fe4207a44a2aaa101c1e300562f8c1ba828283fb07f4535408b811607f410189ad1579080e513908b05b907f64d68a6e83e7000404385db263a359458682ac83d300040f1809d18f24e0a0f1c04d005507867a18a3883bf033c00041d58bee2732015c0730af600ac50e41c597aa0002015c02b00e5070600085d51c623bb40cf814d060100ae0158a32837b00040c3832b0bc2039a0cfc471005e1ee44eb819e8357288c5108085055625d451641a7800207445e8419f80022e1c38481d1060100ae015835482c3008c04c8bc302c20606000847108d21bfca5c41618002189c38485b30bde4eec2b984f11d6d008e0008627030a0e9404481390b6645940114099865a0002015c02b01320cec51541339bbe27da04cc0010056026490689e30e7628aa071c16114da1d444fa402b943600ac071811f9eca28b2071c02b023e286c04c86e5100228847ae9053197a160c1bc8081a1be1662021c21f144d00ae0008a1b013204cc33d802b04d228ac51683c90fa6088c70281151ece3d745838e491f1e148c1629161101a1b7c3708799054e23e498084fd09ea010c5a6916513c22b44040402b8002286c09986a30cf6047c04c920d034e28ac4f18a1f0792038c4e287af037a06045a6802b0c5a0714939861f09fa2b620c0c001178616dc0e08031281a11142398ae513b61f449518485042e04ec49241338002047c04c819f04d2194c0c08133005a00ac1d281c5197a1e648d9801d035607540eec3010e05071600081cb22ca501c0d9d2e30c3d06ae000802d1c2a00ac93984fd09f63d2456c8b4f2812172c2e88e7f1fa904ce7e681ab037a0f7c0d98132835700047e681c508da4b1c0d541c5800200c40d988cd281a187c26084d128950606000820b0656033c0e2802b074a020c0c0934305a507160d081c19f9a06f20d5c02f1f9a13d4939419f945600040cf811f0132286c906880107d60f2450f81c1138a07143d781bd0056075438481ab13c6289c6e782f70466097c15741d5a7a621cc23941c580020f7c5e181bd169a00c40d981d329da2fec09941c18002067c08f8099065606fe3d781bd034200aca9f41bd800200bc27a829d24e62fec00692c7182a18720d0c001169a494c018419f9456047c04c8a1b0ed20f247d9819f00021da490687af1e2a1c14792844508c606ac0e58fe109f6010c7a48ad9281248ac4f180412546289c5109549058e0a9417b82330b3208e45738845109216147538e570341067e00088cd0061047e0008099023e067c2ea8e311c6600bc0dd814d000206c41808eec829b0004237814d248106ee00085d51c6238cc01783a303a623ac5e182cd225609ec5d48b4f047e17bc4cf8b4b0b522c1490e92b8836b00047a0851f18d1067e1f5818b944e04fe06d8c4e823f02640bb813f023e28ac04c813f02ee286c1f586e5033e06c44e28a1f03160f84513418b83162aaa0d8c7cd0001067e0008177027e0fac3728801241a271450f8a2703170f2480d82c115ce246c4a5896113c6004c7ac81df03160de4565418b81b606fc638417780020cac2ed863e829f1f4c01b413f800211bc920813f029b00442f7414b8002189c0a684fd09ea375493b87b51d064eea04cc073145228cc51580990db21cb40d882c51436288c0428f5d20cd03a600085e5166903165458a7b1652053a055c001065219ecac290db142a35c204cc073270a28a45198a2b013203147cb8a1b144228b435192ef033e0abc33d8f970156038c00f89c5024e1cb436c8a1f08aa45744f181af20e603a482d4127800223ac19482cf136610fc77580f08243036c82991ad202d038e000867b11d6061c19585e1087e1b42055c0010cf623ac2ee857505b202ac36a80f1083610fa04cc3eb145228cc51580c50db21cb40d8809901c503c63cc92a3107103a6136899081c7036c1818a43147228fc5208801232e32f41608acb02420bdc48d40c580e628cc06280e301e203a450d40f180021754313867b0b5e16ac0a682091ea213f430f8dd5166a4ea40e382471dbd031606280728197)) (q (ReplayFast.packedGroup 6 0x409c80031ba2033c189815901c200040018dd1062606fa070c0010272000c6e880cf01c6286c0708aa9154e04a455840e1800204e40018dd1019e08a40568a1b07d628cc100865301c21f44095927f09ea00c46ac82cd0fa9038651480e104290566000802102ee176c89d931d24fe05643178f5100624a8c4d041398002286c9068a33144e3d7480d8a2b14520b045bf412b8c4a18740958dc481c3198c55140238ed2345a006c56b0fce20da001c0730006214c1578001001a000c3cc86bb0272008c0704167840a30742bb40f580021d640e88eed011203d2070c9bb02e502d63bc80b48047000c429802280b7061c33d85e100b61b3c6da862080f700043ac8c8c80470abc09c8003145a1e843d194fb00f60dec42b8139145a28cc0118b7d1442288c053c581014d01ee01183eb0006215c0b740238006214c09c80e1004500ae00092c70e061c24a068bf70b6616ac9dd85ef060a0c1c2798166804700ac00680231f9a000c006802b004601ea0b3c6c71d6d01ee0008b8700f606cc0188181048e1c7c4d2402b8056214c001402b805604e41f58166805700ac0068003055e1e64000807b169a06ac0d9818122ca1c7c0448199134906ce000940d0bde07642d941ab80021c1465a8b87119a072c9dd863310ae54fc2a24139801a00ac09c80028307298c3a889ea82fb27f43a88a7482df036c51c84cb147505861de820d1465054e00087531919052e0008b69169a1d4c07b8031011245940b08633061616bc1958857095104e63a980f70fc62c7473a8f151d4642e442b914f0e4d037e00088eb065647b40c382c7059a354c211804102be1a0406f868b01063022088ca371472333c520400d801a0162027ca63150e044453b400d8006013c4298801001a28cc001870d024b050c51140fd82fa289a006c00d00b1025e971872080b7000419585e1030e48640de400d800206ac5f1802b1002016c04b8003024a013c0a587991ab206b41f1836b0c5a00345198345036a0c2c32981b2801b00046ac862d0512060c041813901fa0034716830e81fb356407e80410fc6128c56c81ef1cc2209c393414b8002000c0d5805b024a1f8c0a9879107fe56940a5816f0c3e501c6b8826b048e0c241878b0f068905be5f181ab28f5052e00083ff0f1e13d43c8814b006209ac123906082970ffc07e942915b104965f1820502de0aba04bc1ab00b6000c3f18be310ae025ca3d814a80b700040d5800317c600ac3af88c5039a215c02d946f0ca603bc3cc8d59035a18b41b5861f29ea04941fe925081df1f8c3af81530f1e1e441ff8b5b08f636140f68ea300820b2c0778ae1167e1b0c30f41cd80021f8c0e68d590f6a022431985b3219a300c21e8ea31b09073600088570fc61e3c3c883ff16b611ec6c293bb03da23d475141ab80220004027802b000606140d587e30f1e1e4427a95a5169a14ac18741b58056286c001870d041a085c1498a1f13c627141e58237184106ae000804f0056000c0c283290ebe0b3c7148b4d03521ed40d5801f267a4cac7518b4309fa075a0d5c001059e0fac5f191ed010106a63f18400830b00043f181a903561ecc6ac87b5169a0224319927f0a8a0a242d988eb24ee0614601800d04a60a6ca3141ab800201ec3c883ff2b4a2d3c0448199277506a600087e3090210020b9c28d13f100ae00188530055059e519813f147e3d9455540e19466047c50d402b800603840158857143606ac51941579466286c5138a2d05ee08cc4ba414d839a075a070c003005601fc02c407b805e18bc1dc406780ce2b22015c07b00561e6407040f59f9206b2015c00301ea01ec0b5802a81ef429c00040f581ee1e6403d80e1851a06b200dc0010aea1d742f9832f0036362c995884f092e03d458780e081ef01ec015857500061d74400870d10ae231459f82cb28de194c0a68d7101ed05360a1955081ef2cfc16587e302a61e3c07a84f502e600c207acb4525d60102075c0010aea1d742f284d901d603a49dd8bf727b6310c59f40eb800201fc0f581c3173e06a41238dd480f7000c03d802a816700046c48d6727b101ee47587e3002203d2015c04d0055016e157879900f626ec10280030fc620d446282a728de376c02d402b8056013c4dd88c5144e08c4511409780f6081400180b3012e2982059c00328de016c04bc16f22c501ee03d8a4a80570fac015804f010328cc0ab8a26809f215c001402b8002000c03f8857019e286c51189c507d62004256870d1466289c5148bef1d8a2c8c9778f5d05262654583822b0a6a254c4b185c305720f4405989e30e8e3902001c073270a0004101804f03c600ac5f1889f000621545928a21202e414c2cc82af00be0dac222879926860772001c00104061b9402781e300562f8c44f84ad03c2215459280811c0a28842cd811520a63d74157859900be0dac489879900060c3c7928a2b09ca03ac1a6933a81030fac10c87a3055d013e9c28203009e078c01580810002025c0d8830114cd02060278203000211bca06897880b303dc516404f80e600ac5f1804f051a4a72027c16703c600ac5f1804f029a02045548aab147e274c5348a7b1c0a160c652859900b21b8473e408183c6013c0158be3029a0abc10186e507d64a7413282191eba06d4040414d944e013c0158be3029a06d642a8220829b) (ReplayFast.packedGroup 6 0x29ec07d8a7f2b964bbc5b382bb01ca419cae18edc807f13f43c5816d044900b61288e6f223e1ecc20a40218002000c1c8832b00423b8c0e4865d061600b4587803f17c62c6c5bc83d7021e40740bd8b31083d00fe03980010656000c1c880210616017c32e8ee303922c3ca368083010a010c0c39017150e0004016800307220c247e691110b764bcc3e8803f083d010e041808507d602b40218a32810b000419580030722008418581c9161e3b8c04281870c52356c125938710b60102042c0010656000c1c88021061607245878ee30cba00bc10582d325ca05ec68e40838002008419580031dc60e4418581c9161e119ca3683eb015a20043e181df192a020c067818711d6534c21183d50cf2037c519408380020084001839106563b8c18581c9161e119c3e18c9500cb006c1aa402180e628a404180730002000c0428b1b10020caca368391015a077c0108065030e23ac8f694d3084628841ea86790bee02aa042c08500e50276000858300060e4481588c4810b00040018391013a02b4a36832b10f60214032c80107d60194067c5f7024e2a1a042c001059e0e445bc83d711aa4c12032c00100060e44064801b15de01941de81930419006e00083910329000e00180850036031a01ecc670001006e042800315ba01cc000803d061a0744510800100362f8c001831315960dac5238310810b000c0428dd100e600f4042801b17c6000c18980e11442160c06788d7030e03bc2cc8acb088a0dac13984c50e1103be0708a21003602b407740cf8002038451080cf143e006c5f18a1b015a0fac51380ef145a31ac2ae82af1596393c32d87a306f6042a077cbe3100217da070c001007a006c001831303f90216000801b17c602140398a210b0600f40e88599088a34ec1574085836200f601e8a2d145201cc00d89ad17c500f6026801b800600f400d8adc80bb038415083250551006e00080030626006c71580ee803700f4519801b1d2e28b201ec00300ba00f46e8405b8e664bf2027c9eb064e273201ec001009e044402e801b00060c4c0568a1b146601cc0678a2d0256288408f803d14460aac042403d800200842f0805b007a18a40d0411f823e01ca095c07314660fac51381f10401013e02e80031ba2000400d8a1b146601cc067804f145a287c5119143010b02144ba404f90ae013a057ca3304ea0a1c13b865f015e0c52088c05d00063744001831300ba077c01081110002061c63e411180e6006c0ab405d8036017403d80b680bb07e41f5801b009e01740ff8073146628ac1348a1b1eba0f2451687d3029e045410a8b071a623e3c406409780020a2427d862d0c52025c31240ef803602de02c8072810719fc516405d80021dc4646404f81ae006e0008003016e01744dd8a330222215c56e80c700e604ac00d92d90626013c106865301de1e646ac8d3501060dac185412ba3f6000200dc0012c02356400d4111816e28cc02e88571fcd02de000812b000604446e880cf028226d40c388eb004228cc03980ad0626013c05b4141800204440018dd1019e28cc039805d02560fac5138141010201ca0a0c003062605043a981f3029505061f5813f03090446000812b00ba000c189875f059e0534475815900e6050400f89b3107620f45a281110902147c0bf83fd1efd05060a080b302c70dac0d64159800223ac167875f013a26d43a7887b169a15cc69c8f2b168a058c345414d80ba05340398a33197a1e640d441538002145c28a86b0829b000402e812b00060c4c06781590bfa1f8c00082cf0ebe38a45a6816f029a125c393820f06110536167875f1c5204a40a98001169a0534184416f80020b3c3af8e29169a054c99e821d25be213c7518041006205e45ba816f092e1e4423c882909c505be2708829228d05b6786800082b30f4400041398fda159c41b412b90ae0172094c00103d6127a027c05d0e1a20042fb804e824f17dc073c13f14f5017602e938500e503866998a6081a7279c1f789f0811b1e3c3c8816d09ea13ec1a5933080bb01cc000880100060384046805d01a6374451980ad019e26d406fc5f714fe29dc8be8a6281a7000402e808d01c223ac00183131ba228cc0678187004202de0558fb5084e2d341de88710ae630c410640ab800226d416382cd014235c406f91330d15028633e81a480bb000404680e1241a02845198a2b1452017405b826e81430b3c07088eb00060c4c0558a3301a6039c2ba8777014104460008b4d2c0e4f649fb82a32439039e00080e10156034c475801f136606b41b5812b27b1034e00082cf11d61e6486d801f1366049c34080f08157000404680e111d6000c18980cf136a1d3c43d83a5169a18a42b9868b0d02034c1f440a1835a0dac055408d800203844758003062602346e88a33019e17840c3802101ce028433c82c70852109c5a683bd10e23dfa065c9fd064e277a055c83b22ea1082046c00101c2000c189920d015628cc04680cb0222582c515819b1451032e16788eb0aea0b640788cbc811b000409482cf11d6175471880cb011a08bc9fb8bab02fe483c45e4129800217840c3874f10f604a40b183e9169a15cc8c98f7e8157038400183130cf604a4055801f024e0cf2095caa502fe0fa4151840a815723ac05541298002351443d40e186aa0fac00181391ba202b45198a27043e))) (q (q (ReplayFast.packedGroup 6 0x30600380b91441028e05182ae81630ac405840a3810a028c060803b01de1e843d18acb00e2028c51040c181462f8c05487a314660214010801704d2288451182c90ce6160403485ea8153005c51640a381160234003801703d20c040da91fe811702343cc80030186074c045408d802e218a042c085055d016e02d8132810b02b40018021002e001c06d8799010a041c11687a115960994510858300e101de3bc80768117043c0f081bf040605da042c5e117c619ec10980850c5235c40b181bf02221a6c0b7815b018209142e98709087a06aa042c67b0bc2028c30f8d5b0da21b34081850d0a72058c0df8031008203440888241030a09ea003c2af000e02140fd803b002e02b4085408597c6082c5194007810a348400b808d010a001c0458853146602a40ae8803145902360428d210006008404580e10f32424c565836b03de56948eb815a810b021c0018085019a16cc04684710e0205ba066c62f0c6605bc0888030811b021c2d785b303da11a40af81cb019a323a042c003010a2f8c519808701160474084808d197904760c08339089502363cc80788117005c05681fb0116023401d82af021708b456587a10f462884038c0ad0b36048c0148913131e24ac6128070811b2f8c0fd8354811707ec045808d0216289c00b81e90602021c6908acb0f320dac65a81cb023a41b48a4831a823b008400b8d21159609945488a51151e33bc08a8d228217005c0fd808d0216081c157410b802e000c1a382dd1a420c6c0b28acb0caa162408e893b04ca08442828904811b2f8c1aa408b810e07ec00b80210006074c04681730392061c085879902c6022c0a984f50c5e0d642328c8683f707ec105c021002e28745138a2d05ee093415880d984aa0362101c70927a6119c89181aa81b7016400bc04d002d025606d809480032f6c0004201881e00020fec413000107ce20c800083e3334c0004007800e00020f7d1a3000107b65a0800083d72a6c00041e3954a00020f0cc790001077e59a800083bb2eec000415582aa0002028c0510001075e1a7800083a70c3400041d1a03a00020e6d45f0001072e8b280008393217c00041c781b6132a0e1c8b3000106fe7718000811f023c00041bd9cba00020dac8cd000106ce7c4800083632de400041af9dda00020d6d3bb000106ae5878000834b38c4000407581b601d20d1c4810001068635d8000833722f40004199987200020cad0d10001015e02b8000832732140004187a36e00020c2d3db000106064a8800082ff4424000417baaf200020bcd407000105de8da800082e74ecc000416fa7de00020b5c6890001059e06d929482c7447c000415f9f9600020acd1210001055e68a8000829b268c000408981120002043c0870001052e577800082930c3c000414186160002038c0db00e104ae1cc8000824f0e6c000411f87220002088c1d30001043e0e880008217070c00040df86520002061c32f0001023600081631881005e03980171465011e10280c929e2023403e8bfb0f1a189200cc7af02cd005e00180170042200405680df008e030c00c80010ea6429c0438b69223e0142023c0df0006005c37288010186011c1aa810780021784043931d034611c49d240c38002037c00b8021100208140778007020e02a2055c0010f5e53c44668f68808f288406d8021015a000c1a38583197a414c1328a1d04aa3c8c4ea850b0a0a167c131804705a901b66b880328097008450e401780e628cc061806d009627cc00b8801015a000c0558acb055e0dac3cc826502161f8c5128363077a41bc42b85f714ed042e056810b0bee29f2085c021015a17dc52780fb94fe1de408540ab800602ac56540c38002008400b8003010e535c0008bf70732310c06140b98002189ca6b404b802e01b407d8a33004202e402582ae81734a641578a2900422b2c1328a1d0ef20e1405c8a2a81f7000400b8003019200cc3148d71223e3772055c36b002b032400a803380660002025c79902d5010e4f5874714f900ce06480aa802b00541b34017804220040568003040a012c00b8033055e17dc3cc8043150d00ce0258021040a000c07d82af0f3200ca07dc00100da012c1148021040a000c565836b234656941b0815b15fa17d414a401780da012c4f98021100203ec02f8021015a2aec4fe8a610646005a07dc0010006012c04380fb242e1ac47a880c90c4503ee00086330c5e00c40648950809703ec51940179562012c54382971fa22b2c12a8191121e242c4c980170dde06bca9d40fb80da200406f80fb01dd042e1c280b881f702b400180fb0ad202a414788a7144e288c6908a29043e1624ae58c6481f700040438f39263a11ac88f8319115e4fba06fc02100bd034e06989ec80df01bc52a40858002021c2f693530b6218cc317846100624fbc0e38adf12a101b603980df010a00048fd806c81df02b400c40df800202141978801015a037c56585f706d63f2c54340df81be02140708021040a20040568003055e17dc3cc80438066010a070c001065e073c7e540df810a28cc000802110be0522042c08500e5033e0009579019235c4055c623013e13d419b40a38cf61872042c021010728cc02fc003007e00b600080c9005900fe00180c9039e0d9c7398363077a2e6c1f38d950c4a057c3e8803e8087028c5278a7d14c6) (ReplayFast.packedGroup 6 0x122016c0050006055c1f5803f007a001c2ca81c101da0c0409f81af005a149455589d314d2045c01b8115012900fe01e8005000609a43298a2d008e00fc1de82231455011e27a87b907b2448c31284eb15bd00fe0b1836306c2040caca403d86aa00f401f8005000e000c023905306d6291c0f840478f5e53c40e280c9002a011c02a8bfb0c4a14440b1402f805e04440ac4001821e1dac0008369178602240b7403d86aa288400287af038a00fc0038003068a07d40bf803d009628ca01ec5d5034a00f40d9404b80060634513403d807a0444436403f807e000c1f5880100ca012600183470b06414c2fb82af1e8632942858166807f288400283550376000c1f5801b031628ca01ac58319490056036812b002900160028072801301340018035002e051c08f835501aa18cc30a8090800b002442980048067000c00882008013002402c402981f2188c5cd84f5032900260198009010600a4510403b8fc622345fb85e501d2213c22e40338012005c002885710021c3409288c4802f000c00b803e80130024510802901090086001811f000e1d7c0cd82cf034604e40aa938711d601741b14009800600143f18011111a07f48d3938703ba022418f400580b2013406b8005000e008400480330076012401489cd14fa29fc4f58a7725de0bba024c007000a2a1c4fe8abb1586277c0658a9718b6315436c8457089e01ac031909f0de642848438b5d03222b9a019c0030192012401980531ae101260258005000e1544010800900be2a1c4fe8abb1586277c5588a61152e4d8c62a82550db2122ca0a95ab04ae113c024909c8097000c010800907d6047c03e80d501420202004c021009600241578acb04ca00a45278a8701f629f2004c0030192013c004805382563772027c04b000a001c2db80211002017c54389fd15762b0c4ef8ab114c23f4436c8c6102e256ac12a81370d5e2cac2948e3c8097000c08f800500420fac00d804b025a23ac03e8007055e2b2c3cc8265009e0b642ba85dd2546010407886d509221cdc20d8056809f001401083eb00962004003822900520754098804f150e29f453f89eb14c604ec70780130176419a025c02901ce2a1a01fc1b70192058c01f8366804300840028003055e2b2c3cc836b2222056c01fd5a502d500d60db80c902c639cc1b3805504920762010c02106a9009608f81bd07aa0462010c00500060fac1a3801b055e2b2c3cc802502021e940b38117007e175c01a8020807f001c6e8802d00060d1c15781010f4a059c01f813f146500fe4e9814514d100b64fe813f13e10096012802d031100d618c802f0a22146c89181c2805b23ac0b44021800616ac2d780891ab200846e38251037a4a8a010c1eb03be00c4124812e800b00145f180210053160c001834700f22b2c2cc83850706405c157850b005224144c7893b04c610b409a402180422882002c0d700ea008401f81f900062004025802d000e000c1a380690076405c829807103aa09541c18599055e018c28582d11e4600a44828005053208ec4c7893b006a14cc029403f81ae16dc03a802103f2200401f804b0b06414c15782650bee01e480b8f4304aa018c2858f231a16244c595823b0dd2113c0ce898505ae1c5c515404b800e27345278a8714fa012c53f405389ce014a01fc00300ea00b6016803f146501d6001807d000e008403a8a2107d601e404280af013e02846b88097270e018203cc079055d0216001811f019203540a5865302c101d603a82ae80fb0f4c12781d080eb008451083eb00ea01e62c18003068e2b2c2cc82650a16048203ac0030036035a010c2af102203cc0108a2c80970c9405240218f3200841aa80070096031a010c02106a901c65478143158501a60038003068e29844e48a5714a2296470780e501350176689814c804300843cc804b1456000c0bd87990b2a07e40038a1d00d22aec4ef87a70f4a1b640388acb06d60e140c88913125601d402e8ab080eb264c0b88c6100ea4164357818f027901c63d2800713be1e6400181630062045c0448191029205040e68fcf1326086c1028ab129a205c4256905880d30294514405d9f9e000c03e8251035a119427985bb18b2110a025c00302f6001c08f80df059e075c0cd81dd03e653c423284f3088607dc24e8495270e007c0f18db1046900863cc81f9000e000c00b8abd156a4f74010805d014a296a010c11f01be075c0cd819903ba18bc0f983d9222203e42328dbe802f000c00380cf02f606dc0648163033600c41b180890c66389a003c073055e028c003802100061e64054804b011a01e44298017010a028c03485890f461e84543807120a501e60438051005e04440b7405180a22fdc0f6406990a62a5a025c0a90f46005c034804b018619a410b87db04aa02d2034c0a90f36005c04280070006021c5148a2321961f4468492f0809702a43d080850042000c1a38a51149e071c5654017855e02a400b80070042012c56e800317c6028c35180ad0f321e843d1806914c227bc12a82b3004e01e44828163027604244a2836302ea32ca034c021000e02e40548a210f46030c1648069014d005e05482af010a001c05c801700422f8c8f293dd0f361e8c52b8a8d04aa0ac4053404b97c6022c05480c11466030c2c088890556403408a82bd0162012a061c0851445)) (q (ReplayFast.packedGroup 5 0x13402d400d801e2f8c0058005021e003401483dd0b06414c1b580148053002c0018157005100960078be30b06002c0878025002b2ce40a4400f8016001400781db0e661cec0f281c5032d003e0058005001a016c087801507ba07fc5198acb197a0dac3cc81490892069a006c00d0016001400780e3004700143948007000606d43d78fb30046058c0188345011d00960028729000604ac0938044801f0714005400d800a002c001815701c6016c08f872900fa06d40fa87af1f6605fc0118031011e00940078041029610140064015802a00a2015c089013100a600580050e52001c001803f035d005600580050e52000c0ab80e3262a0d52009c005000600542fb8f4320a632f401a850b0dda491a005c0bd000b002c42980730052004c0058be3000a001c0e7810d03e100a6009800b000a001c001804d005200ac0f88089033e06bc7e6803102220924017827b044e05aa015c163024e067a014c0130016013442a8be3145a2874126811504aa241449d8a9d000e000c1a389cf02ca274a009c02b00162f8c1f58029002604540018347055e1e8c0908a2080570014001815700160f5c0e8802916620f5c0d8811f005607f458688b502a209c2015c11f1f9a3a840c94029809a002a013c00302ae047c03f80070ea62da407b803110ae022429d81490e0216c42d9863d0951002e039800b000a009c00380c6804f000c00381571ba1004e0248a80801728cc002802d10ae1c3400180130016009c0148067163a1d4c0e287e301ba3c5405584bd0e4d00a60018347022a00a45278a5120a6071c65e402984aa00a2013c005005a004c0058007000600dc50e834504aa00bc0138a2d0053093403b402780061d4c3d7804b035e0224028400b90ae001c001802b007200a41a2802f009e009c6b881630062040c005404f945a011c158824d018a0aec06c404780de293a014c10f03421ee47e68163020605e473980288073000c0038037068a00bc01c803f824e02240f840399f9a06bc018871b017d00de07a8799034100ae3a981c50f5e00541028038802700140168003068e0fac01e8033145a045401b802d0066001442b800307d6001c09f8a27007a28b488d811500f61b942ca807f00560ef40898d95041a41bc3ed866f13da2994483801312fe353c40182ae8057047c0308bf70056064c7e6402b823e0d840a588ed1a3601ec015878f08d20414985403d80f62c743a987af0fc6037478a82010f1e1c9c6b08ae5012500b6519802d06a900de5109053197a0994090402d807e00f40168a2d143a09541588a2b029e02d2016c03f00060d1c1f5802d1442414c65e82650412) (ReplayFast.packedGroup 4 0x6bf80730002215c001800b000a124c00480070e5228b413c881a80070004429800d000a002c0be800f1002004c005800900060034002872901ee0062007c0070016060c00240038006002401e8000801b00240058001000600f401140078012002c00080050e52001c001807f105e2da401581630282009c1a24009801600143bd804d0016001451986b50ef6000400388570012010c006801301a6011c3a3935d0af9003600580050012010c000877b14661ad4009800f0065002600580050ef627cc0008a330d6a001c00e8003001200ec007400b8002002c00881a0801702dc0e2804d002a0034000800b118a215c40080010e1a001c0a18a1d1442273c6708013144d0056041800d80162884006801500020014001811b013a116200ac00701be000c000801f267a04a408f801b019206a406a814b06ce35643b1878b1b7a1d9c221816c801b000c000811f0166003440088c5001f000438680fc801b000c00080ff055d002e006800b0002215c00a400b801a002c00388c5001e287467089c4802b2004000870d000a23140a18a290e8a2992007c00101d6289a006c01700170084000c0050006002c00681db0e661cec39c81e5032e06e4000802503cd00360078005001a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h64 h91 h113 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z972 u148 148),Z4049,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1616,Z2274⟩,⟨⟨Z457,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z457,Z457⟩,⟨(R u7 Z1116 7),Z4119,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2412⟩,⟨⟨Z613,Z3323,Z613,Z613⟩,Z1306,Z1905,Z2586⟩,⟨⟨Z777,Z3642,Z777,Z777⟩,Z1494,(R u57 Z2067 57),Z2697⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2895,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z992,(R (R Z4066 u27 27) u91 91),Z992,Z992⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z507,Z3225,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2434⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1392,Z1952,(R u123 Z2638 123)⟩,⟨⟨(R Z814 u145 145),Z3756,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1517,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2767⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2924 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨Z556,(R u123 Z3254 123),Z556,Z556⟩,⟨Z1193,Z4156,Z1193,Z1193⟩,Z1828,Z2472⟩,⟨⟨(R u7 Z694 7),Z3470,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1424 u91 91),(R u71 Z1997 71),Z2659⟩,⟨⟨Z872,Z4015,Z872,Z872⟩,Z1537,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2790⟩⟩,⟨⟨⟨Z424,(R u123 Z3085 123),Z424,Z424⟩,⟨(R u6 Z1074 6),Z4101,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2389⟩,⟨⟨Z575,Z3305,Z575,Z575⟩,(R u57 Z1235 57),Z1850,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3545,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2034 u8 8),Z2681⟩,⟨⟨Z905,Z4032,Z905,Z905⟩,(R Z1581 u91 91),Z2256,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2880 u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u148 148),Z4053,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,(R (R Z2297 u46 46) u173 173)⟩,⟨⟨Z466,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z466,Z466⟩,⟨(R u7 Z1126 7),Z4123,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,Z2416⟩,⟨⟨Z622,Z3351,Z622,Z622⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z786 u72 72),Z3661,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1500,(R u57 Z2076 57),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2899,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z996,(R (R Z4070 u27 27) u91 91),Z996,Z996⟩,Z1639,Z2357⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1168,Z4141,Z1168,Z1168⟩,(R Z1797 u67 67),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3413,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1412,(R u7 Z1967 7),Z2647⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3810,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2161,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z2928 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1039 117),Z4088,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1696,Z2377⟩,⟨⟨Z561,(R Z3261 u125 125),Z561,Z561⟩,⟨Z1200,Z4164,Z1200,Z1200⟩,Z1833,Z2479⟩,⟨⟨(R u7 Z701 7),Z3488,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u71 Z2003 71),Z2663⟩,⟨⟨Z878,Z4019,Z878,Z878⟩,Z1549,(R u123 Z2202 123),Z2794⟩⟩,⟨⟨⟨Z433,Z3096,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2394⟩,⟨⟨Z579,Z3309,Z579,Z579⟩,Z1274,(R (R Z1876 u5 5) u53 53),Z2547⟩,⟨⟨Z746,Z3598,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),Z2042,Z2685⟩,⟨⟨Z925,Z4036,Z925,Z925⟩,(R Z1586 u91 91),Z2262,(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2886,Z141,Z141⟩,⟨Z981,Z4057,Z981,Z981⟩,Z1624,(R (R Z2301 u46 46) u173 173)⟩,⟨⟨(R Z472 u66 66),Z3204,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1772 u3 3),Z2421⟩,⟨⟨(R Z630 u69 69),Z3373,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),(R u70 Z1940 70),Z2606⟩,⟨⟨(R Z791 u72 72),Z3689,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1508,(R u57 Z2083 57),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2904,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,(R (R Z4075 u27 27) u91 91),Z1000,Z1000⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z529,(R (R (R Z3236 u59 59) u64 64) u191 191),Z529,Z529⟩,⟨Z1178,Z4146,Z1178,Z1178⟩,Z1806,Z2463⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,(R u7 Z1974 7),Z2651⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,Z1528,(R (R Z2167 u105 105) u122 122),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1048 117),Z4092,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1704,Z2381⟩,⟨⟨Z565,Z3294,Z565,Z565⟩,(R Z1210 u72 72),Z1839,Z2484⟩,⟨⟨(R u71 Z714 71),Z3498,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u157 157),Z2016,Z2667⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,(R Z1560 u27 27),(R u123 Z2216 123),Z2806⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z3111 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1097 70),Z4110,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2399⟩,⟨⟨Z596,Z3313,Z596,Z596⟩,Z1281,Z1883,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z758,Z3608,Z758,Z758⟩,Z1485,Z2049,Z2689⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4040,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1595,Z2266,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2890,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z987,Z4062,Z987,Z987⟩,Z1629,Z2311⟩,⟨⟨Z487,(R Z3208 u125 125),Z487,Z487⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2430⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R u70 Z1947 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3703,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2753⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2909,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,Z4079,Z1004,Z1004⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u123 Z3244 123),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1187 u8 8),Z4151,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1824 u44 44) u164 164),Z2468⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,Z1420,(R u71 Z1988 71),Z2655⟩,⟨⟨Z863,Z3854,Z863,Z863⟩,Z1532,Z2181,(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u123 (R Z3050 u91 91) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4096,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1715 u2 2),Z2385⟩,⟨⟨Z569,Z3301,Z569,Z569⟩,(R u57 Z1223 57),Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,Z2023,Z2677⟩,⟨⟨(R Z895 u66 66),Z4028,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1569,Z2252,Z2814⟩⟩,⟨⟨⟨Z450,(R u57 Z3124 57),Z450,Z450⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2408⟩,⟨⟨Z607,Z3318,Z607,Z607⟩,(R (R Z1292 u58 58) u154 154),(R u117 Z1890 117),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z768,Z3632,Z768,Z768⟩,Z1490,(R Z2060 u72 72),Z2693⟩,⟨⟨Z951,Z4045,Z951,Z951⟩,(R (R Z1612 u64 64) u160 160),Z2270,(R u117 Z2845 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u148 148),Z4050,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1617,Z2275⟩,⟨⟨Z459,(R (R (R Z3180 u58 58) u64 64) u190 190),Z459,Z459⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2413⟩,⟨⟨Z616,Z3325,Z616,Z616⟩,Z1307,(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z778,Z3644,Z778,Z778⟩,Z1496,(R u57 Z2070 57),Z2698⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2896,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,(R (R Z4067 u27 27) u91 91),Z993,Z993⟩,Z1636,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z513,Z3226,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1794 u67 67),Z2435⟩,⟨⟨(R u6 Z650 6),Z3388,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,Z1958,Z2639⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,Z2154,Z2768⟩⟩,⟨⟨⟨Z368,(R u57 Z2925 57),Z368,Z368⟩,⟨(R u117 Z1034 117),Z4084,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨Z557,(R u123 Z3255 123),Z557,Z557⟩,⟨Z1194,Z4157,Z1194,Z1194⟩,Z1829,Z2475⟩,⟨⟨(R u7 Z695 7),Z3471,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1425 u91 91),(R u71 Z1999 71),Z2660⟩,⟨⟨Z873,Z4016,Z873,Z873⟩,Z1538,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2791⟩⟩,⟨⟨⟨Z425,(R u123 Z3086 123),Z425,Z425⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2390⟩,⟨⟨Z576,Z3306,Z576,Z576⟩,(R Z1237 u27 27),Z1851,(R Z2511 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3546,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2035 u8 8),Z2682⟩,⟨⟨Z911,(R (R Z4033 u27 27) u91 91),Z911,Z911⟩,(R Z1582 u91 91),Z2258,(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2881 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z4054,Z978,Z978⟩,Z1621,(R (R Z2298 u46 46) u173 173)⟩,⟨⟨(R Z468 u66 66),Z3198,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1127 7),Z4124,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,Z2418⟩,⟨⟨Z625,Z3352,Z625,Z625⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R Z787 u72 72),Z3663,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1502,(R u57 Z2078 57),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2900,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,(R (R Z4071 u27 27) u91 91),Z997,Z997⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1170,Z4143,Z1170,Z1170⟩,(R Z1798 u67 67),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3415,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1413,(R u7 Z1968 7),Z2648⟩,⟨⟨Z845,Z3811,Z845,Z845⟩,Z1523,(R (R Z2164 u105 105) u122 122),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4089,Z1041,Z1041⟩,Z1698,Z2378⟩,⟨⟨Z562,Z3291,Z562,Z562⟩,⟨Z1202,Z4165,Z1202,Z1202⟩,Z1836,Z2480⟩,⟨⟨(R u7 Z703 7),Z3489,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1432,(R u71 Z2004 71),Z2664⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,Z1550,(R u123 Z2206 123),Z2796⟩⟩,⟨⟨⟨Z434,Z3097,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2395⟩,⟨⟨Z580,Z3310,Z580,Z580⟩,Z1275,Z1879,Z2551⟩,⟨⟨Z749,Z3602,Z749,Z749⟩,Z1481,Z2043,Z2686⟩,⟨⟨Z928,Z4037,Z928,Z928⟩,Z1587,Z2263,Z2837⟩⟩⟩,⟨⟨⟨⟨Z161,Z2887,Z161,Z161⟩,⟨Z984,Z4059,Z984,Z984⟩,Z1626,(R Z2302 u173 173)⟩,⟨⟨Z474,(R (R Z3205 u122 122) u125 125),Z474,Z474⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2422⟩,⟨⟨(R Z631 u69 69),Z3375,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u70 Z1941 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z792,Z3690,Z792,Z792⟩,Z1509,Z2086,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2906,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,(R (R Z4076 u27 27) u91 91),Z1001,Z1001⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨Z532,(R (R Z3237 u59 59) u191 191),Z532,Z532⟩,⟨Z1181,Z4147,Z1181,Z1181⟩,Z1812,Z2464⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R u7 Z1976 7),Z2652⟩,⟨⟨Z856,Z3818,Z856,Z856⟩,Z1529,(R (R Z2168 u105 105) u122 122),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u123 (R u121 Z3036 121) 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z4093,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2382⟩,⟨⟨Z566,Z3298,Z566,Z566⟩,(R Z1212 u72 72),Z1840,Z2485⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u157 157),Z2017,Z2674⟩,⟨⟨Z889,Z4024,Z889,Z889⟩,Z1562,(R Z2218 u105 105),Z2811⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z3112 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u66 66),Z2401⟩,⟨⟨Z599,Z3315,Z599,Z599⟩,Z1283,(R u117 Z1884 117),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z760 u8 8),Z3610,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1486,Z2051,Z2690⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4041,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1601,Z2267,Z2841⟩⟩⟩,⟨⟨⟨⟨Z187,Z2891,Z187,Z187⟩,⟨Z988,(R (R Z4063 u27 27) u91 91),Z988,Z988⟩,Z1630,Z2317⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3209 u122 122) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2431⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u70 Z1949 70),(R u123 Z2625 123)⟩,⟨⟨(R u1 Z804 1),Z3750,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2764⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4080,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1661 u161 161),Z2367⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3245,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z1189 u8 8),Z4152,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1825 u44 44) u164 164),Z2469⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,Z1421,(R u71 Z1991 71),Z2656⟩,⟨⟨(R Z866 u2 2),Z3866,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1533,Z2188,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3052,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4098,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1716 u2 2),Z2386⟩,⟨⟨Z570,Z3302,Z570,Z570⟩,(R u57 Z1225 57),Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3519,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2025,Z2678⟩,⟨⟨(R Z896 u66 66),Z4029,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1570,Z2253,Z2815⟩⟩,⟨⟨⟨Z451,(R Z3129 u53 53),Z451,Z451⟩,⟨Z1105,Z4115,Z1105,Z1105⟩,(R Z1745 u66 66),Z2409⟩,⟨⟨Z609,Z3319,Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),(R u117 Z1892 117),Z2579⟩,⟨⟨Z771,Z3633,Z771,Z771⟩,Z1491,(R Z2061 u72 72),Z2694⟩,⟨⟨Z952,Z4046,Z952,Z952⟩,(R (R Z1613 u64 64) u160 160),Z2271,(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u148 148),Z4051,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1618,Z2276⟩,⟨⟨Z460,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z460,Z460⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2414⟩,⟨⟨Z618,Z3327,Z618,Z618⟩,Z1309,(R u6 Z1915 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z781,Z3645,Z781,Z781⟩,Z1497,(R u57 Z2072 57),Z2699⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2897,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,(R (R Z4068 u27 27) u91 91),Z994,Z994⟩,Z1637,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3227,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,(R Z1795 u67 67),Z2444⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,(R u7 Z1962 7),(R u123 Z2640 123)⟩,⟨⟨(R u65 Z824 65),Z3769,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2156,Z2770⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2926 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4086,Z1035,Z1035⟩,Z1693,Z2374⟩,⟨⟨Z559,(R u123 Z3256 123),Z559,Z559⟩,⟨Z1196,Z4162,Z1196,Z1196⟩,Z1830,Z2476⟩,⟨⟨(R u7 Z697 7),Z3472,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1426 u91 91),(R u71 Z2000 71),Z2661⟩,⟨⟨Z875,(R (R Z4017 u27 27) u91 91),Z875,Z875⟩,Z1543,(R (R Z2196 u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨Z428,(R u123 Z3087 123),Z428,Z428⟩,⟨(R u6 Z1077 6),Z4103,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2392⟩,⟨⟨Z577,Z3307,Z577,Z577⟩,Z1269,Z1852,Z2541⟩,⟨⟨Z735,Z3550,Z735,Z735⟩,(R Z1478 u125 125),Z2038,Z2683⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4034,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1583 u91 91),Z2260,(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2884 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z4055,Z979,Z979⟩,Z1622,(R (R Z2299 u46 46) u173 173)⟩,⟨⟨(R Z469 u66 66),Z3199,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1129 7),Z4125,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u3 3),Z2419⟩,⟨⟨(R Z627 u69 69),Z3353,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2594⟩,⟨⟨(R Z789 u72 72),Z3665,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1505,(R u57 Z2080 57),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,(R (R Z4073 u27 27) u91 91),Z998,Z998⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z527,(R (R (R Z3234 u59 59) u64 64) u191 191),Z527,Z527⟩,⟨Z1172,Z4144,Z1172,Z1172⟩,Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3417,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1414,(R u7 Z1971 7),Z2649⟩,⟨⟨Z847,Z3813,Z847,Z847⟩,Z1525,(R Z2165 u105 105),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1043 117),Z4090,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1699,Z2379⟩,⟨⟨Z563,Z3292,Z563,Z563⟩,⟨Z1204,Z4166,Z1204,Z1204⟩,Z1837,Z2482⟩,⟨⟨(R u7 Z704 7),Z3491,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,Z2005,Z2665⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,(R Z1555 u27 27),Z2214,Z2797⟩⟩,⟨⟨⟨Z437,(R Z3104 u122 122),Z437,Z437⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,Z2396⟩,⟨⟨Z590,Z3311,Z590,Z590⟩,Z1277,Z1880,Z2553⟩,⟨⟨Z752,Z3603,Z752,Z752⟩,Z1482,Z2045,Z2687⟩,⟨⟨Z931,Z4038,Z931,Z931⟩,Z1589,Z2264,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2888,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z985,Z4060,Z985,Z985⟩,Z1627,Z2304⟩,⟨⟨Z478,(R (R Z3206 u122 122) u125 125),Z478,Z478⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2424⟩,⟨⟨(R Z632 u69 69),Z3376,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1386,(R u70 Z1944 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,Z2117,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2907,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4077,Z1002,Z1002⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨Z538,(R u123 Z3242 123),Z538,Z538⟩,⟨(R Z1184 u8 8),Z4149,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1820 u44 44) u164 164),Z2466⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1418,(R u7 Z1977 7),Z2653⟩,⟨⟨Z858,Z3823,Z858,Z858⟩,Z1530,(R Z2169 u122 122),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R Z391 u137 137),(R u123 (R u121 Z3037 121) 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1057,Z4094,Z1057,Z1057⟩,Z1707,Z2383⟩,⟨⟨Z567,Z3299,Z567,Z567⟩,(R Z1213 u72 72),Z1841,Z2486⟩,⟨⟨(R u71 Z720 71),Z3501,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u157 157),Z2019,Z2675⟩,⟨⟨(R Z892 u66 66),Z4025,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1563,Z2250,Z2812⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u57 Z3117 57),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u66 66),Z2404⟩,⟨⟨(R Z601 u5 5),Z3316,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u117 Z1886 117),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z761 u8 8),Z3611,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1487,Z2054,Z2691⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4042,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R (R Z1609 u64 64) u160 160),Z2268,(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2892,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,(R (R Z4064 u27 27) u91 91),Z989,Z989⟩,Z1632,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z501,(R Z3210 u122 122),Z501,Z501⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2432⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R u70 Z1950 70),(R u123 Z2628 123)⟩,⟨⟨(R u1 Z806 1),Z3752,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2765⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2911,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4081,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨Z554,Z3246,Z554,Z554⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,Z1826,Z2470⟩,⟨⟨(R u7 Z688 7),Z3449,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1422 u91 91),(R u71 Z1993 71),Z2657⟩,⟨⟨(R Z868 u2 2),Z3868,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1534,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3083 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z4099,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1718 u2 2),Z2387⟩,⟨⟨Z573,Z3303,Z573,Z573⟩,(R u57 Z1226 57),Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2028,Z2679⟩,⟨⟨Z898,Z4030,Z898,Z898⟩,Z1575,Z2254,Z2823⟩⟩,⟨⟨⟨Z453,Z3158,Z453,Z453⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,Z1746,Z2410⟩,⟨⟨Z610,Z3320,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),(R u117 Z1895 117),Z2580⟩,⟨⟨Z772,Z3635,Z772,Z772⟩,Z1492,(R Z2062 u72 72),Z2695⟩,⟨⟨Z954,Z4047,Z954,Z954⟩,Z1614,Z2272,(R u117 Z2847 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2875,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z976 u148 148),Z4052,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1619,Z2289⟩,⟨⟨Z463,(R (R (R Z3183 u46 46) u58 58) u190 190),Z463,Z463⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2415⟩,⟨⟨Z619,Z3328,Z619,Z619⟩,Z1312,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z784,Z3651,Z784,Z784⟩,Z1499,(R u57 Z2074 57),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2898,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,(R (R Z4069 u27 27) u91 91),Z995,Z995⟩,Z1638,Z2356⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3231,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1163,Z4140,Z1163,Z1163⟩,(R Z1796 u67 67),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3412,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z830 65),Z3773,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2158,Z2771⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2927 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1037 117),Z4087,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1695,Z2376⟩,⟨⟨Z560,Z3257,Z560,Z560⟩,⟨Z1198,Z4163,Z1198,Z1198⟩,Z1831,Z2478⟩,⟨⟨(R u7 Z700 7),Z3473,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u71 Z2002 71),Z2662⟩,⟨⟨Z876,Z4018,Z876,Z876⟩,Z1544,Z2201,Z2793⟩⟩,⟨⟨⟨Z431,Z3095,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4104,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2393⟩,⟨⟨Z578,Z3308,Z578,Z578⟩,Z1270,(R (R Z1875 u5 5) u53 53),Z2542⟩,⟨⟨Z739,Z3553,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),Z2040,Z2684⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4035,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1585 u91 91),Z2261,(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2885 u64 64) u184 184),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z980,Z4056,Z980,Z980⟩,Z1623,(R (R Z2300 u46 46) u173 173)⟩,⟨⟨(R Z471 u66 66),Z3200,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1130 7),Z4126,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u3 3),Z2420⟩,⟨⟨(R Z628 u69 69),Z3372,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2600⟩,⟨⟨(R Z790 u72 72),Z3670,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1506,(R u57 Z2081 57),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R (R Z4074 u27 27) u91 91),Z999,Z999⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨Z528,(R (R Z3235 u64 64) u191 191),Z528,Z528⟩,⟨Z1176,Z4145,Z1176,Z1176⟩,Z1800,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3422,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R u7 Z1973 7),Z2650⟩,⟨⟨Z849,Z3816,Z849,Z849⟩,Z1526,(R (R Z2166 u105 105) u122 122),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1045 117),Z4091,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1701,Z2380⟩,⟨⟨Z564,Z3293,Z564,Z564⟩,⟨Z1207,Z4167,Z1207,Z1207⟩,Z1838,Z2483⟩,⟨⟨(R u7 Z706 7),Z3495,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1449 u157 157),Z2011,Z2666⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R Z1557 u27 27),(R u123 Z2215 123),Z2805⟩⟩,⟨⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨(R u70 Z1095 70),Z4109,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2398⟩,⟨⟨Z592,Z3312,Z592,Z592⟩,Z1280,(R u117 Z1881 117),Z2560⟩,⟨⟨Z755,Z3606,Z755,Z755⟩,Z1483,Z2048,Z2688⟩,⟨⟨Z937,Z4039,Z937,Z937⟩,Z1590,Z2265,Z2839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2889,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z986,Z4061,Z986,Z986⟩,Z1628,Z2306⟩,⟨⟨Z481,(R (R Z3207 u122 122) u125 125),Z481,Z481⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,Z2429⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,Z1387,(R u70 Z1946 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3697,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,Z2126,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2908,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4078,Z1003,Z1003⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u123 Z3243 123),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R Z1186 u8 8),Z4150,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1823 u44 44) u164 164),Z2467⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1419,(R u7 Z1978 7),Z2654⟩,⟨⟨Z860,Z3824,Z860,Z860⟩,Z1531,Z2170,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2384⟩,⟨⟨Z568,Z3300,Z568,Z568⟩,(R Z1214 u72 72),Z1842,Z2487⟩,⟨⟨(R u71 Z721 71),Z3505,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u157 157),Z2022,Z2676⟩,⟨⟨(R Z894 u66 66),Z4026,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1564,Z2251,Z2813⟩⟩,⟨⟨⟨Z448,(R u57 Z3118 57),Z448,Z448⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u66 66),Z2406⟩,⟨⟨(R Z602 u5 5),Z3317,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u58 58) u154 154),Z1889,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z763 u8 8),Z3613,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1488,(R Z2059 u72 72),Z2692⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4044,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R (R Z1610 u64 64) u160 160),Z2269,(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2893,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z990,(R (R Z4065 u27 27) u91 91),Z990,Z990⟩,Z1634,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z504,Z3211,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2433⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u70 Z1951 70),(R u123 Z2629 123)⟩,⟨⟨(R u1 Z808 1),Z3754,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2766⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2923 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z4082,Z1031,Z1031⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨Z555,Z3247,Z555,Z555⟩,⟨Z1191,Z4155,Z1191,Z1191⟩,Z1827,Z2471⟩,⟨⟨(R u7 Z691 7),Z3469,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u91 91),(R u71 Z1994 71),Z2658⟩,⟨⟨(R Z870 u2 2),Z3870,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1536,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z421,(R u123 Z3084 123),Z421,Z421⟩,⟨(R u6 Z1073 6),Z4100,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2388⟩,⟨⟨Z574,Z3304,Z574,Z574⟩,(R u57 Z1234 57),Z1849,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3524,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2033 u8 8),Z2680⟩,⟨⟨Z902,Z4031,Z902,Z902⟩,Z1576,Z2255,Z2824⟩⟩,⟨⟨⟨Z454,Z3167,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4117,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2411⟩,⟨⟨Z612,Z3321,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),(R Z1900 u69 69),Z2583⟩,⟨⟨Z775,Z3641,Z775,Z775⟩,Z1493,(R Z2063 u72 72),Z2696⟩,⟨⟨Z957,(R (R Z4048 u27 27) u91 91),Z957,Z957⟩,Z1615,Z2273,Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)

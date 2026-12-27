import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13429788191944442740780) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (node (lf 11658617006051033448476) (lf 16644735060) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 14564384981)) (node (node (lf 647215) (lf 132507057856689) (lf 647215) (lf 647215)) (node (lf 22542605918217) (lf 3482023) (lf 22542605918217) (lf 22542605918217)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 7822230220957683957892) (lf 141304359002353) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 1105937) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 1585320401457348640)) (node (node (lf 1286173) (lf 3490073) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 100065759117336) (lf 34638307581975) (lf 34638307581975)) (lf 16175079633) (lf 61029808365607))) (node (node (node (lf 1597603) (lf 139104127590573) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3473749) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 138553095848026) (lf 139100905971885) (lf 139100905971885)) (lf 15101272217)) (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 15637749927) (lf 3473789) (lf 15637749927) (lf 15637749927)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 118209782161559) (lf 17249018097) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914795126800) (lf 14630469639) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241755205) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3178789) (lf 10805813397) (lf 10805813397)) (node (lf 1499305) (lf 117659019165736) (lf 1499305) (lf 1499305)) (lf 14698602707) (lf 1908841))) (node (node (node (lf 1122439) (lf 132507192058063) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 139653412798566) (lf 17114325179) (lf 17114325179)) (lf 121510733439179)) (node (node (lf 10403094675) (lf 1711436586065690716) (lf 10403094675) (lf 10403094675)) (node (lf 12550758563) (lf 10200743941) (lf 12550758563) (lf 12550758563)) (lf 12027664488512300269574) (lf 69825364451415)) (node (node (lf 1261021641035644936) (lf 3482023) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3959873587) (lf 10200743953) (lf 3959873587) (lf 3959873587)) (lf 5436465223) (lf 1859779)) (node (node (lf 6375596055) (lf 3309867) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (lf 119311307530389) (lf 132506789388457))) (node (node (node (lf 1417361) (lf 62129856913457) (lf 1417361) (lf 1417361)) (node (lf 88859811084653856798556166) (lf 3359079) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248542909) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 69826438225983) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 15033171973) (lf 12684992683) (lf 12684992683)) (lf 15638143175) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 15033171985) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3506487) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911276699) (lf 116560715481146) (lf 105015911276699) (lf 105015911276699)) (lf 52232641372183) (lf 16040681643)))) (node (node (node (node (lf 286739) (lf 16175177901) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3162443) (lf 6644129827) (lf 6644129827)) (node (lf 12685107357) (lf 123159664394326) (lf 12685107357) (lf 12685107357)) (lf 136904298930391)) (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 57727649128485) (lf 3424627) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 141304358969569) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 11274616839) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 123710025212121)) (node (node (lf 6241361947) (lf 3244315) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973036613654) (lf 119856968712216) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6107603027) (lf 13208337187768711561254))) (node (node (node (lf 172037) (lf 62129856897103) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3408215) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 131956428636256) (lf 34638576148527) (lf 34638576148527)) (lf 1794139)) (node (node (lf 1712273) (lf 17249018089) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 3383707) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369543875) (lf 9298167940976408625308)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702697) (lf 15301640199) (lf 11879702697) (lf 11879702697)) (lf 13758980293) (lf 6778806339)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (node (lf 16711606441) (lf 126455112319016) (lf 16711606441) (lf 16711606441)) (lf 14698569875) (lf 62129454227497))) (node (node (node (lf 1122313) (lf 17114718439) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 3440993) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 16913465468) (lf 17114325167) (lf 17114325167)) (lf 122610245001371)) (node (node (lf 12013723795) (lf 1711436585126035516) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 12080021509) (lf 3020251173) (lf 3020251173)) (lf 14430101703) (lf 69825364418591)) (node (node (lf 10268893333) (lf 3178761) (lf 10268893333) (lf 10268893333)) (node (lf 12282405043) (lf 12080021521) (lf 12282405043) (lf 12282405043)) (lf 6375989323) (lf 57731139264581)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 139650057355316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307415701) (lf 16712081641))) (node (node (node (lf 1679493) (lf 13577312605488510992464) (lf 1679493) (lf 1679493)) (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (lf 1548465) (lf 68725718605853)) (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 15637979273) (lf 140202699579599)) (node (node (lf 87421711769747) (lf 3490067) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387137825643986964) (lf 15435874321) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8781650092566125297862) (lf 128108474179749)) (node (node (lf 10805829789) (lf 3440955) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844221082) (lf 125356808634426) (lf 855787295844221082) (lf 855787295844221082)) (lf 1540278906820018198) (lf 130857723052202)))) (node (node (node (node (lf 1204357) (lf 16980484301) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021045) (lf 16644751446) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043033)) (node (node (lf 1433759) (lf 1007715) (lf 1433759) (lf 1433759)) (node (lf 10920940888539839889416) (lf 3252619) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15235342531) (lf 123709890928845)) (node (node (lf 47832446984211) (lf 17249067233) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 12214255623) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3440927) (lf 4093878293) (lf 4093878293)) (node (lf 12819292311) (lf 131951596797976) (lf 12819292311) (lf 12819292311)) (lf 5839151171) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 69826438291535) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3539287) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (lf 104576584825608357357961290)) (node (node (lf 3422724115) (lf 8523849851) (lf 3422724115) (lf 3422724115)) (node (lf 1342104577880981547) (lf 3506559) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14295867589) (lf 69825498701915)) (node (node (lf 7896026205551489900678) (lf 3227907) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686381) (lf 16107044871) (lf 16174686381) (lf 16174686381)) (lf 14832771277) (lf 13060754226330580041762)) (node (node (lf 2214846491) (lf 3408169) (lf 2214846491) (lf 2214846491)) (node (lf 2039989) (lf 139649252048936) (lf 2039989) (lf 2039989)) (lf 51132995624981) (lf 128108608659625))) (node (node (node (lf 6198790635083801870468) (lf 17114718383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56627600613411) (lf 3195235) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 7748434236364146507923) (lf 140754468831452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 12482723845) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 140202833862875)) (node (node (lf 10268876937) (lf 3195149) (lf 10268876937) (lf 10268876937)) (node (lf 12550856883) (lf 12482723857) (lf 12550856883) (lf 12550856883)) (lf 7449862223) (lf 55531981545509)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 119858981978166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573217428) (lf 9150666052579048063144))) (node (node (node (lf 918828892453732484) (lf 13577312605488242360368) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875364007) (lf 3211631) (lf 127005875364007) (lf 127005875364007)) (lf 2105505) (lf 68725987057741)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 2031621) (lf 1433647) (lf 1433647)) (lf 1044949476048404616) (lf 9371954918371161194654)) (node (node (lf 120407060603027) (lf 3227925) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 2031633) (lf 99517816152213) (lf 99517816152213)) (lf 12396644407632502292496) (lf 1044961022799544484)) (node (node (lf 123705863938201) (lf 3277117) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 68727060930661)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3342673) (lf 15235113123) (lf 15235113123)) (node (lf 12685058205) (lf 125358956118106) (lf 12685058205) (lf 12685058205)) (lf 16711885013)) (node (node (lf 1187857) (lf 811059) (lf 1187857) (lf 1187857)) (node (lf 11342766245) (lf 3375485) (lf 11342766245) (lf 11342766245)) (lf 1613893) (lf 139103322218653)) (node (node (lf 84023517546408279781031942) (lf 141304224686305) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 14227767303) (lf 1450033) (lf 1450033)) (lf 7315497035) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3391779) (lf 10805813403) (lf 10805813403)) (node (lf 1499317) (lf 98967321215016) (lf 1499317) (lf 1499317)) (lf 14430150867) (lf 1071984270166999206))) (node (node (node (lf 73735) (lf 17114734831) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3490139) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732696719070832476190) (lf 139653278580836) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 104576584825607806998102042)) (node (node (lf 3422773267) (lf 8523833403) (lf 3422773267) (lf 3422773267)) (node (lf 12550774955) (lf 1089543) (lf 12550774955) (lf 12550774955)) (lf 8412670172895966150788) (lf 53332690001951)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 16912449543) (lf 3691421747) (lf 3691421747)) (lf 15906611405) (lf 15369789603)) (node (node (lf 2080595991) (lf 3162411) (lf 2080595991) (lf 2080595991)) (node (lf 2039977) (lf 117659824472116) (lf 2039977) (lf 2039977)) (lf 1531274456545771540) (lf 16712016103))) (node (node (node (lf 368669) (lf 1974385) (lf 368669) (lf 368669)) (node (lf 56628003266595) (lf 3424613) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 53332555817045)) (node (node (lf 46731190509587) (lf 139104060407996) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 14027382981) (lf 123710025162911)) (node (node (lf 32437539397651) (lf 3326221) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 14362001425) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 13134568226422340206660)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648939) (lf 131953610063926) (lf 103916399648939) (lf 103916399648939)) (lf 1761367) (lf 15906660523))) (node (node (node (lf 253959) (lf 132507192107217) (lf 253959) (lf 253959)) (node (lf 8486322024707362447494) (lf 3375473) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 117110136348821) (lf 140754602934462) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 17046683653) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 1843297)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 17046683665) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506252353743) (lf 61029942616163)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 123159530176596) (lf 68723570860077) (lf 68723570860077)) (lf 972895731106496662) (lf 68727060930605))))) (node (node (node (node (node (lf 155655) (lf 16175177957) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (node (lf 11658900734477227884572) (lf 138552693194836) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 136903762043093)) (node (node (lf 9961593105864873607174) (lf 141303419347153) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112241189) (lf 3506545) (lf 57727112241189) (lf 57727112241189)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 7822230220957885309060) (lf 141304359002337) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 1187975) (lf 7449600047) (lf 7449600047)) (lf 13893214411) (lf 12986944728738600452128)) (node (node (lf 2214830107) (lf 3522841) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973036711974) (lf 102264782405656) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 8855446076609906966672) (lf 56631493189671))) (node (node (node (lf 873787397950718084) (lf 9298240007367613317292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3490133) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 139652607492186) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930329)) (node (node (lf 1187977) (lf 1728691) (lf 1187977) (lf 1187977)) (node (lf 11879653541) (lf 3506557) (lf 11879653541) (lf 11879653541)) (lf 11953868503918561476612) (lf 9298167940976811344028)) (node (node (lf 100615985488019) (lf 17249018081) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914660876304) (lf 14630838362) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315497029) (lf 9445746396616225063072)) (node (node (lf 12684894365) (lf 3227941) (lf 12684894365) (lf 12684894365)) (node (lf 1499289) (lf 119858042454056) (lf 1499289) (lf 1499289)) (lf 14430134467) (lf 62129454243941))) (node (node (node (lf 1237127) (lf 132507192058031) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3342687) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 16644964464) (lf 12819292335) (lf 12819292335)) (lf 121510733439131)) (node (node (lf 12013707411) (lf 1711436586065690684) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 10201636888) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106338197510) (lf 69825364451407)) (node (node (lf 1261025489527685128) (lf 3514795) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3691405347) (lf 10201735192) (lf 3691405347) (lf 3691405347)) (lf 6376005711) (lf 1859747)) (node (node (lf 6375858207) (lf 3457325) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399003) (lf 131953475846196) (lf 34638710399003) (lf 34638710399003)) (lf 121510330785941) (lf 16712016101))) (node (node (node (lf 1679505) (lf 62129856716849) (lf 1679505) (lf 1679505)) (node (lf 88859811120685952352403462) (lf 3408231) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564849) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 1720444884832075870) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 15033475168) (lf 15906218155) (lf 15906218155)) (lf 14564335813) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 15033573472) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 130307766132963)) (node (node (lf 53328528777241) (lf 3522871) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (lf 1540282755446358086) (lf 15235375275)))) (node (node (node (node (lf 548883) (lf 16980484325) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3195211) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091067) (lf 125358687682646) (lf 16980091067) (lf 16980091067)) (lf 123709622509721)) (node (node (lf 1302663) (lf 9445818464107209818288) (lf 1302663) (lf 1302663)) (node (lf 57727112224777) (lf 3473779) (lf 57727112224777) (lf 57727112224777)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 30238650343447) (lf 17249067257) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 11275395112) (lf 11745452199) (lf 11745452199)) (lf 13893198019) (lf 123710025212113)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 123155503644696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933443) (lf 13208364209916567142438))) (node (node (node (lf 303109) (lf 62129856897071) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3424599) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148511) (lf 16644833376) (lf 34638576148511) (lf 34638576148511)) (lf 52233044189211)) (node (node (lf 1204243) (lf 17249018073) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 15301927012) (lf 132503030849705) (lf 132503030849705)) (lf 14832738507) (lf 6778806307)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (node (lf 16711606425) (lf 131952670539816) (lf 16711606425) (lf 16711606425)) (lf 8043744303020015894674) (lf 132506789404901))) (node (node (node (lf 9739988966106397196292) (lf 16040911055) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 3473761) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 17047683198) (lf 17114325151) (lf 17114325151)) (lf 120410684874907)) (node (node (lf 14161207443) (lf 141304224653533) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 12080685108) (lf 4094009387) (lf 4094009387)) (lf 15503843527) (lf 105784551419033653416149022)) (node (node (lf 10268893321) (lf 3211529) (lf 10268893321) (lf 10268893321)) (node (lf 12550840499) (lf 12080783412) (lf 12550840499) (lf 12550840499)) (lf 7449731147) (lf 57731139264549)) (node (node (lf 12819112095) (lf 3244337) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330671253) (lf 136905372803241))) (node (node (node (lf 1417373) (lf 13577312605488510992432) (lf 1417373) (lf 1417373)) (node (lf 127005875314855) (lf 3539303) (lf 127005875314855) (lf 127005875314855)) (lf 2105533) (lf 53332555767885)) (node (node (lf 99516071190675) (lf 14093884496544365527102) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 15638143185) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3522835) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 15436226662) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 3506491) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844155546) (lf 126456320278586) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755446259734) (lf 129757540335786)))) (node (node (node (node (lf 1335429) (lf 16980484269) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3457359) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 138552827412566) (lf 139100906021037) (lf 139100906021037)) (lf 15101272277)) (node (node (lf 1695903) (lf 1007699) (lf 1695903) (lf 1695903)) (node (lf 10920940892388331929608) (lf 3449251) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14161633475) (lf 139103322218709)) (node (node (lf 47832447049751) (lf 141304224751857) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 12214919222) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 123710025113761)) (node (node (lf 6241361941) (lf 3178785) (lf 6241361941) (lf 6241361941)) (node (lf 100617327796375) (lf 16644243480) (lf 100617327796375) (lf 100617327796375)) (lf 5839151123) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 69826438291503) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 3359067) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216672815) (lf 131956697071716) (lf 69823216672815) (lf 69823216672815)) (lf 104576584825608357357961242)) (node (node (lf 5570207763) (lf 8389615707) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 3539327) (lf 11745468587) (lf 11745468587)) (lf 15369609413) (lf 53332690034719)) (node (node (lf 7896026205551422750854) (lf 3260675) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16174686377) (lf 16107233392) (lf 16174686377) (lf 16174686377)) (lf 15906513101) (lf 15504023779)) (node (node (lf 2214846487) (lf 3424553) (lf 2214846487) (lf 2214846487)) (node (lf 16711590057) (lf 100067638165556) (lf 16711590057) (lf 16711590057)) (lf 46734814781461) (lf 136905372803303))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 30239724216359) (lf 3309923) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 990912328639266970)) (node (node (lf 1220629) (lf 140754468831420) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 12483338298) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388643) (lf 12483436602) (lf 12282388643) (lf 12282388643)) (lf 100949364644900102929465414) (lf 59930430971941)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559987) (lf 123157516910646) (lf 105016045559987) (lf 105016045559987)) (lf 972894631594852500) (lf 16040960227))) (node (node (node (lf 253969) (lf 13577312604388730732592) (lf 253969) (lf 253969)) (node (lf 6715398561535624495238) (lf 3285391) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153025970829394080) (lf 68725987057693)) (node (node (lf 117110136283283) (lf 140203773386943) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 2031749) (lf 3288719399) (lf 3288719399)) (lf 1044953874094915720) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 3277077) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058197) (lf 2031761) (lf 12685058197) (lf 12685058197)) (lf 12396716465226540220432) (lf 1062975421309026468)) (node (node (lf 15100813469) (lf 3277119) (lf 15100813469) (lf 15100813469)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962176198) (lf 62129722662989)))) (node (node (node (node (lf 1597575) (lf 139104396091597) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3375445) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091061) (lf 126458467762266) (lf 16980091061) (lf 16980091061)) (lf 14564368537)) (node (node (lf 139273) (lf 679987) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 3391869) (lf 92919941079177) (lf 92919941079177)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 87421443301523) (lf 17249050865) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 14228185172) (lf 62125695688745) (lf 62125695688745)) (lf 5436448837) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3424547) (lf 10537361557) (lf 10537361557)) (node (lf 12282405033) (lf 100066832859176) (lf 12282405033) (lf 12282405033)) (lf 14698586323) (lf 8781695141208057757862))) (node (node (node (lf 188423) (lf 16175194319) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325111) (lf 131956831289446) (lf 12819325111) (lf 12819325111)) (lf 122610379350227)) (node (node (lf 5570256915) (lf 8255135803) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 1106053) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 16912539772) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 1892579)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (node (lf 2039961) (lf 119858847760436) (lf 2039961) (lf 2039961)) (lf 1531270608053633044) (lf 15638257833))) (node (node (node (lf 630813) (lf 62129856946281) (lf 630813) (lf 630813)) (node (lf 56628540137507) (lf 3457381) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 1153060608667254972) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 14362386518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253893) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 14362484822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040730831) (lf 13134568226422340206628)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399648923) (lf 16644489270) (lf 103916399648923) (lf 103916399648923)) (lf 52232641470535) (lf 15906463915))) (node (node (node (lf 647175) (lf 141303419363561) (lf 647175) (lf 647175)) (node (lf 8486322024707295297670) (lf 3408241) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5570601027) (lf 105181121531399715726917660)) (node (node (lf 6641530511650192507012) (lf 1153061708313116862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 17046741118) (lf 4228243499) (lf 4228243499)) (lf 50032947060803) (lf 53332690051153)) (node (node (lf 120409073868947) (lf 3375385) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 15101206733) (lf 61029942616135)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 125358553464916) (lf 68723570860061) (lf 68723570860061)) (lf 999917878962077846) (lf 68726792429645))))) (node (node (node (node (node (lf 286727) (lf 16980517101) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (node (lf 12685107381) (lf 139652204838996) (lf 12685107381) (lf 12685107381)) (lf 119311441764505)) (node (node (lf 1302673) (lf 9445818464107210014928) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 3359091) (lf 26940786663433) (lf 26940786663433)) (lf 6644392003) (lf 123709890977949)) (node (node (lf 1237015) (lf 17249067261) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 10200743943) (lf 11879702699) (lf 11879702699)) (lf 13758980291) (lf 1585320401457250336)) (node (node (lf 1946378261) (lf 3162395) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973036711958) (lf 116558433779736) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1728595) (lf 13208364209916567371846))) (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3539285) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 125359358771296) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711884953)) (node (node (lf 1319057) (lf 15168323762) (lf 1319057) (lf 1319057)) (node (lf 128104984289445) (lf 3539325) (lf 128104984289445) (lf 128104984289445)) (lf 11953940561512599404548) (lf 9298167940976811278492)) (node (node (lf 118208171532435) (lf 17248952545) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 15033171975) (lf 11879702701) (lf 11879702701)) (lf 7315628109) (lf 1859683)) (node (node (lf 14832378013) (lf 3309861) (lf 14832378013) (lf 14832378013)) (node (lf 2039991) (lf 123156577386536) (lf 2039991) (lf 2039991)) (lf 14430134419) (lf 57731273498665))) (node (node (node (lf 1368199) (lf 140203907735759) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3375457) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 138554572243056) (lf 12819292319) (lf 12819292319)) (lf 121510733373595)) (node (node (lf 14161191059) (lf 1711436586065559612) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 11274616837) (lf 1417261) (lf 1417261)) (lf 14430036163) (lf 69825364451359)) (node (node (lf 1261025489527668744) (lf 3547567) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3691405331) (lf 11274616849) (lf 3691405331) (lf 3691405331)) (lf 7449747535) (lf 1876069)) (node (node (lf 86441664369572614550798358) (lf 3522861) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064487963) (lf 16644472884) (lf 33539064487963) (lf 33539064487963)) (lf 121510599237829) (lf 136904835899561))) (node (node (node (lf 1286277) (lf 62129722695761) (lf 1286277) (lf 1286277)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 1564833) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 1720444884832075838) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 15638077637) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674136125476) (lf 15301640209) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714439) (lf 128108474425541)) (node (node (lf 10625473221738958618640) (lf 3359035) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (lf 12617996332616565440534) (lf 130857723248842)))) (node (node (node (node (lf 548899) (lf 15906676941) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3244363) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 126458199326806) (lf 103916399665325) (lf 103916399665325)) (lf 16711885015)) (node (node (lf 1433735) (lf 9445818464106941382832) (lf 1433735) (lf 1433735)) (node (lf 10920688686960707141640) (lf 3506547) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 141304358904033) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 12080021511) (lf 12819226795) (lf 12819226795)) (lf 14698537163) (lf 141302345490653)) (node (node (lf 4093911069) (lf 3440925) (lf 4093911069) (lf 4093911069)) (node (lf 12819292339) (lf 125354526933016) (lf 12819292339) (lf 12819292339)) (lf 5704933395) (lf 13208364209366475784230))) (node (node (node (lf 565253) (lf 69826572574799) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 3473751) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 138553498501216) (lf 69823216705591) (lf 69823216705591)) (lf 51133398278171)) (node (node (lf 1543675923) (lf 16712016089) (lf 1543675923) (lf 1543675923)) (node (lf 32438613270563) (lf 3441023) (lf 32438613270563) (lf 32438613270563)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3195139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686383) (lf 15435874311) (lf 16174686383) (lf 16174686383)) (lf 15906480331) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3309863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1482921) (lf 16644374568) (lf 1482921) (lf 1482921)) (lf 1744981) (lf 136904835916005))) (node (node (node (lf 9740061023700435124228) (lf 16040911023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841275035683) (lf 3490145) (lf 25841275035683) (lf 25841275035683)) (node (lf 105015911309487) (lf 139654889193596) (lf 105015911309487) (lf 105015911309487)) (lf 999920078253867210)) (node (node (lf 12013756563) (lf 141304224522429) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 12214255621) (lf 7315234859) (lf 7315234859)) (lf 15503909063) (lf 123710025195735)) (node (node (lf 14563877015) (lf 3227913) (lf 14563877015) (lf 14563877015)) (node (lf 12148170915) (lf 12214255633) (lf 12148170915) (lf 12148170915)) (lf 6375989319) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550600218) (lf 116560447045686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 990910679573217476) (lf 16175145129))) (node (node (node (lf 1679517) (lf 111225344864161882050265136) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 3309933) (lf 127005338427555) (lf 127005338427555)) (lf 12685025441) (lf 68725987057749)) (node (node (lf 117108257235091) (lf 141304358887647) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 1044953874766020804) (lf 9371954918371161194702)) (node (node (lf 120407194837147) (lf 3178773) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136010772) (lf 16107044881) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62128917192783) (lf 1062977070778040516)) (node (node (lf 15100813471) (lf 3522875) (lf 15100813471) (lf 15100813471)) (node (lf 846779546229620890) (lf 131953878499386) (lf 846779546229620890) (lf 846779546229620890)) (lf 12617996332616565440534) (lf 130857051963562)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3178833) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021021) (lf 139652339056726) (lf 139100906021021) (lf 139100906021021)) (lf 136904298930389)) (node (node (lf 1695919) (lf 1007667) (lf 1695919) (lf 1695919)) (node (lf 10920940892388331913224) (lf 3187075) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15235375299) (lf 123709890928797)) (node (node (lf 84022336846697872777953286) (lf 141304224751841) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 12482723847) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 141302345490593)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 138548666662936) (lf 105015642742935) (lf 105015642742935)) (lf 6107586627) (lf 131407143297191))) (node (node (node (lf 1613957) (lf 13503521126143398363182) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3391835) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672799) (lf 16644866148) (lf 69823216672799) (lf 69823216672799)) (lf 104576584825608357357895706)) (node (node (lf 1812127763) (lf 8389615675) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 57349) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 53332690001999)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 2031623) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 1876195)) (node (node (lf 4228128799) (lf 3457321) (lf 4228128799) (lf 4228128799)) (node (lf 16711590041) (lf 102266661453876) (lf 16711590041) (lf 16711590041)) (lf 51132995510293) (lf 16175145191))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 999919527894007962)) (node (node (lf 29138736029715) (lf 140754468700348) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 14227767313) (lf 12282388627) (lf 12282388627)) (lf 14027448523) (lf 57731139018789)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 125356540198966) (lf 105016045559979) (lf 105016045559979)) (lf 990909030104334484) (lf 16040960203))) (node (node (node (lf 385041) (lf 132507192107241) (lf 385041) (lf 385041)) (node (lf 8486285992611741450374) (lf 3309935) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 140754603065566) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 16912449541) (lf 4228259887) (lf 4228259887)) (lf 1044953874766020744) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3211543) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148056213) (lf 16912449553) (lf 12148056213) (lf 12148056213)) (lf 15101206735) (lf 1062977070777794724)) (node (node (lf 15100813465) (lf 3350935) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 8191327264458147414166) (lf 62129722662957)))) (node (node (node (node (lf 1335443) (lf 139104396091565) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3391829) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 131956025983066) (lf 16980091053) (lf 16980091053)) (lf 136903762026649)) (node (node (lf 270353) (lf 1666398938913718322) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 55530505150531) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 17249050849) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 14362001415) (lf 62125695672361) (lf 62125695672361)) (lf 6241787981) (lf 9445746397716005191840)) (node (node (lf 12684861595) (lf 3457315) (lf 12684861595) (lf 12684861595)) (node (lf 12282405017) (lf 102265856147496) (lf 12282405017) (lf 12282405017)) (lf 14295916739) (lf 1044962122311188646))) (node (node (node (lf 319495) (lf 16175194287) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 16644882534) (lf 12819325103) (lf 12819325103)) (lf 122610379350219)) (node (node (lf 82814444134824463330082835) (lf 2072701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452195) (lf 1089553) (lf 11745452195) (lf 11745452195)) (lf 56630687883331) (lf 69825498701855)) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 17046683655) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 15504007363)) (node (node (lf 6375596059) (lf 3244331) (lf 6375596059) (lf 6375596059)) (node (lf 16711491737) (lf 123157382692916) (lf 16711491737) (lf 16711491737)) (lf 12544200348022960848916) (lf 136905372803301))) (node (node (node (lf 9887797121271134814212) (lf 62129856946257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540203047) (lf 3506533) (lf 56628540203047) (lf 56628540203047)) (lf 1564861) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 2089087) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 15637995717) (lf 140202833862815)) (node (node (lf 32437673615379) (lf 3211535) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 14630469649) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 13134550210374361710628)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (lf 52232641470487) (lf 16040878283))) (node (node (node (lf 385055) (lf 132507192074417) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 3441009) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 105181121517887267174711324)) (node (node (lf 7822122132367603810436) (lf 140203706269886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 139271) (lf 7449468971) (lf 7449468971)) (lf 50033081278531) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 3408153) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680295) (lf 92369177608216) (lf 34638307680295) (lf 34638307680295)) (lf 16174948557) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 126458065109076) (lf 68723570810925) (lf 68723570810925)) (lf 999917328870719638) (lf 68726792429613))))) (node (node (node (node (node (lf 548871) (lf 16175177933) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 3342663) (lf 6644097059) (lf 6644097059)) (node (lf 12685107373) (lf 119861129461846) (lf 12685107373) (lf 12685107373)) (lf 15101272279)) (node (node (lf 1433745) (lf 9445818464107210014896) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 3391859) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 141304358969585) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 10201653272) (lf 11879702695) (lf 11879702695)) (lf 14698520779) (lf 1585320401323032608)) (node (node (lf 4093878299) (lf 3195163) (lf 4093878299) (lf 4093878299)) (node (lf 1396146124410372118) (lf 117657945423896) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 5839167571) (lf 13208364209916567371814))) (node (node (node (lf 73733) (lf 69826572574823) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3359063) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (lf 9150593986187843240088)) (node (node (lf 1450129) (lf 141303956185305) (lf 1450129) (lf 1450129)) (node (lf 15637749925) (lf 3359103) (lf 15637749925) (lf 15637749925)) (lf 14295802051) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 9482770506747171700960) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849709) (lf 15033491552) (lf 132503030849709) (lf 132503030849709)) (lf 14027432139) (lf 6913040483)) (node (node (lf 12684861589) (lf 3162407) (lf 12684861589) (lf 12684861589)) (node (lf 12282306713) (lf 125355600674856) (lf 12282306713) (lf 12282306713)) (lf 14698569923) (lf 62129454243881))) (node (node (node (lf 1630343) (lf 140203907735727) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 3408225) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 139654083887216) (lf 17114325175) (lf 17114325175)) (lf 122610245066955)) (node (node (lf 10403111059) (lf 14020088513050138345532) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 11275378728) (lf 3288703019) (lf 3288703019)) (lf 15503777987) (lf 69825364418639)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 11275477032) (lf 3959840803) (lf 3959840803)) (lf 5302214727) (lf 59930430972003)) (node (node (lf 10805829787) (lf 3178801) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (lf 121510599237781) (lf 15638241449))) (node (node (node (lf 1417349) (lf 62129722499121) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 3457383) (lf 127004935774371) (lf 127004935774371)) (lf 2105535) (lf 68725718605901)) (node (node (lf 83418980732527781374738436) (lf 1720444884831944766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 15638143173) (lf 140202699612319)) (node (node (lf 10404369013426501156891) (lf 3391763) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1387141674136125460) (lf 15302008932) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 16040845519) (lf 130307766132933)) (node (node (lf 10625756950164884652048) (lf 3391803) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 855787295844221098) (lf 123157785346106) (lf 855787295844221098) (lf 855787295844221098)) (lf 1540282755446358038) (lf 130857723248810)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906676909) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3260747) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665309) (lf 131955757547606) (lf 103916399665309) (lf 103916399665309)) (lf 14564384921)) (node (node (lf 1695879) (lf 9445818463007429755056) (lf 1695879) (lf 1695879)) (node (lf 10920940892388331929636) (lf 3539315) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14161600707) (lf 139103053766813)) (node (node (lf 47832447000599) (lf 17249067249) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 12080701492) (lf 16040452267) (lf 16040452267)) (lf 14698504387) (lf 123710025179297)) (node (node (lf 6241394717) (lf 3522845) (lf 6241394717) (lf 6241394717)) (node (lf 12282388631) (lf 126454038577176) (lf 12282388631) (lf 12282388631)) (lf 6107619411) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 69826572574767) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3490135) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (lf 52232909905947)) (node (node (lf 1812111379) (lf 140754200363224) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 3473791) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125908377182403) (lf 53332690034767)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686313) (lf 15436144742) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 6913024035)) (node (node (lf 1302559) (lf 3375401) (lf 1302559) (lf 1302559)) (node (lf 1482905) (lf 138549740404776) (lf 1482905) (lf 1482905)) (lf 51132995625029) (lf 15638257893))) (node (node (node (lf 11342651529) (lf 17114718415) (lf 11342651529) (lf 11342651529)) (node (lf 30239321546787) (lf 3514795) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 999920078253867162)) (node (node (lf 14161240211) (lf 139104127525053) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 12214902838) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 10805780629) (lf 3178765) (lf 10805780629) (lf 10805780629)) (node (lf 12148170899) (lf 12215001142) (lf 12148170899) (lf 12148170899)) (lf 7449731143) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 94905178115550791936065562) (lf 117659958689846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8117540287063797563540) (lf 16712016041))) (node (node (node (lf 1679533) (lf 13577312605488510795824) (lf 1679533) (lf 1679533)) (node (lf 127005875298467) (lf 3342701) (lf 127005875298467) (lf 127005875298467)) (lf 1450145) (lf 53332555767837)) (node (node (lf 99516339626131) (lf 141304358887615) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972891882010476680) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 3195157) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058227) (lf 16107315312) (lf 12685058227) (lf 12685058227)) (lf 62128917192781) (lf 1062977070778040484)) (node (node (lf 10805813401) (lf 3178813) (lf 10805813401) (lf 10805813401)) (node (lf 855786745484361882) (lf 16644522042) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610110881991) (lf 1941613)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3211601) (lf 12013887651) (lf 12013887651)) (node (lf 12685058221) (lf 123159932829786) (lf 12685058221) (lf 12685058221)) (lf 123709622493337)) (node (node (lf 927837191354318982) (lf 811091) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (lf 8338874188302428700867) (lf 139103322218701)) (node (node (lf 84023517438318590189256710) (lf 17249050873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 12483354682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 123709890896033)) (node (node (lf 85837127663781805736280084) (lf 3277089) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855784546461073558) (lf 139648178307096) (lf 855784546461073558) (lf 855784546461073558)) (lf 6107586579) (lf 1071984270166999238))) (node (node (node (lf 1105927) (lf 16175194343) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 3440987) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732412989545260630046) (lf 138553766936676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 104576584816600607743361050)) (node (node (lf 5570224147) (lf 8523833435) (lf 5570224147) (lf 5570224147)) (node (lf 11611234467) (lf 1105925) (lf 11611234467) (lf 11611234467)) (lf 125908377247941) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3293443) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 2031751) (lf 1466419) (lf 1466419)) (lf 15906480325) (lf 15369789635)) (node (node (lf 6375612447) (lf 3522857) (lf 6375612447) (lf 6375612447)) (node (lf 1384601) (lf 116560312827956) (lf 1384601) (lf 1384601)) (lf 1531274456545771588) (lf 132506789404841))) (node (node (node (lf 630801) (lf 9372026984762097385646) (lf 630801) (lf 630801)) (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1810525)) (node (node (lf 46730922074131) (lf 1153060608667254972) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 50029859676187) (lf 3293453) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 59930162274341)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559963) (lf 126456051843126) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 16040960171))) (node (node (node (lf 647185) (lf 141303419363565) (lf 647185) (lf 647185)) (node (lf 8486322021408760414342) (lf 3342703) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 140754603065534) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 16912523388) (lf 7449485359) (lf 7449485359)) (lf 1044953874766004360) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3227927) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 16912621692) (lf 103915996881045) (lf 103915996881045)) (lf 16174948559) (lf 1892455)) (node (node (lf 8264866511433774596240) (lf 3547567) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (lf 999917878962176150) (lf 68727060930637)))) (node (node (node (node (lf 1597587) (lf 139104127590605) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3424597) (lf 29139809902627) (lf 29139809902627)) (node (lf 16980091037) (lf 16644784218) (lf 16980091037) (lf 16980091037)) (lf 16711950553)) (node (node (lf 401425) (lf 1859795) (lf 401425) (lf 401425)) (node (lf 11342766217) (lf 3441021) (lf 11342766217) (lf 11342766217)) (lf 55531042021443) (lf 9298167940976811344076)) (node (node (lf 118208171548823) (lf 141303956250849) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 14362402902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3522851) (lf 14832345243) (lf 14832345243)) (node (lf 16711606453) (lf 116559507521576) (lf 16711606453) (lf 16711606453)) (lf 14295916691) (lf 1071983720075411622))) (node (node (node (lf 581639) (lf 140203907735783) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3277151) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 138553901154406) (lf 12819325087) (lf 12819325087)) (lf 122610379350171)) (node (node (lf 10134659219) (lf 68726792364093) (lf 10134659219) (lf 10134659219)) (node (lf 12550791339) (lf 1187973) (lf 12550791339) (lf 12550791339)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 1261025489527685140) (lf 3449251) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187603) (lf 17046757502) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 15504007331)) (node (node (lf 4228112407) (lf 3260715) (lf 4228112407) (lf 4228112407)) (node (lf 1116992775226982552) (lf 125356405981236) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 1531274456545656852) (lf 16175145189))) (node (node (node (lf 1286289) (lf 62129856946225) (lf 1286289) (lf 1286289)) (node (lf 88858040197222780681601030) (lf 3539301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819341473) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 69827243532351) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 15638077639) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 14630920282) (lf 33538661834789) (lf 33538661834789)) (lf 14966972619) (lf 13134568224772871192612)) (node (node (lf 53328528793629) (lf 3473719) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911276715) (lf 139650191573046) (lf 105015911276715) (lf 105015911276715)) (lf 47834326425623) (lf 16040878251))) (node (node (node (lf 647199) (lf 141303419347177) (lf 647199) (lf 647199)) (node (lf 26940786663461) (lf 3457393) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 7822230218758660702340) (lf 141304359002361) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 1187847) (lf 4228243495) (lf 4228243495)) (lf 1486230763086635074) (lf 1585320401457348688)) (node (node (lf 981871590655615122) (lf 3424537) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680279) (lf 98966247473176) (lf 34638307680279) (lf 34638307680279)) (lf 132506252353741) (lf 61029808365639)) (node (node (lf 3422855203) (lf 3342661) (lf 3422855203) (lf 3422855203)) (node (lf 68723570810909) (lf 131955623329876) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509781) (lf 13429734148748914294828))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7268cc92b13720aba68bcaf911622bd268ac35506a6008a4d5ca911355344e41b87989a230e945664d0f879227964a389e49a1b24144684d0b805600a41b44d09899a26fa683c7bf1a0b12d427b4d0387620da45644d018f5a22ba67fc80b11a533f64858cfb8c3222ba67cc4bf0bc615443c24cf794562a4c5564cf5899a1e72679c95f140b2a445024cef810633bc4ae4cf18b1e1afc25f85e299df24bc4dd82ae99db16242dd49bf8b3218042fc4935931624d44df82ae99d7247c4574ce98836234a673c4cd0f7218343ce889f0bf1339653989be99c70cec1fb836499c30ce412b83690f12337e4e68cdd9552298266dc53500e13366393875a99af1fdc3fc805c998f14ac6634cd58b32180c2fb4ccf8aca333a669c2c10fd9334641b87ec999f0c5404b4ccd920e23d2665c52d0ca533261cb83ab0259331e29688d0998b228c1ed864e9987211448088f49983044c0888c6299632e2c0708bbc99530e0c3c38c9793be323e5408a669917034c2dc4c89991232c46174c89992e30b46448c8b057e0b0415c8b63164e2b8c45b8c8f182e143c2868507191a008c04b807102f60d643478ca8996311046458c89192e30b43f08cb0992f322464582bf05820ae45b18b2715c622c44598c2f182e143c2868507191a008c04b8071192e05ec1ac845503560fa2654c3e903b2193a64bcc8919160afc1608b63164e2b8c45888b3185e305c2878ca9004632560bd864e9913322c1608b2715c6325c64488a3191a305c45b8c2f192a11041f44cbf9282296a65ec10f070932ee12b838299732e2c659c10f01c2179c2dc8cab993e289a64acae3164e322c1608c89191a305c4598c2d192a22dc61783e3196132565718b2719160b046448c8d182e22cc61688b7185e325c6594c8999160afc15c8b63164e2b8c64a8c89185e22c445b8c2d182e05e40bd8173012e31ec63780710fca1a342b3864c9913325464582bf05722d8c5938ae3195630b44598c1702f205ec0b98ca9191231ec038864d196f14e43f24cab992e32ac65ac90511a932ae64a8b6315c6067c6378c9711a623fc6154c95996a322c64b8c950caa305c45b8c2f116630b46558cb71196110447d4cb7992e325432a8c17116e30bc4598cad185932d66458c97192a195460b88b7185e22cc6168cb38fae32b648288d2995732ac46c87d711f932ae1ef88d90fb2229264acc9719160afc16082b9192a305c45b88b3185e30b46568caf195632cc47888d49967322c15c82c1057e325460b88b3185a325c45b8c2f195e32c648288f6995f1f5c47688d2995b22843ec88d311e20fa2655c7e5119623dc1ef88a4992b2d8c5938ae30ca632a461788b1185a32543478070992f322c15f82c116c62c9c57183dd192e30bc2058c2d1166305c646865519531b9c3728096994f24f44e78366994b1cec4524ca3925a003a650c0db0b71327e4a38a1a993b1dcc3b687c5048531d6007822b18e9325e64583dd05820ae45b18b2715c622c445b8c2d182e10540388c958d1a194c646c5a90b4e008a645cb6315c6322c646889f11420fb464a8c97185e22c445b8c2d182e1054209865319331a340384c97992a322c64688a107da0fbc44f8b63164e2b8c22a84531912025c3f48c9b185a22cc60b86e50ca932566458c8d11420fb41f78b63164e2b8c6478c2f08aa114c04b85030a1a3252646cc8b16c62c9c5718c8d185e327464487ed19320fb41f5835706b2325c0114c99964e2d8c6468c2f193a32243f687e719162b8c64d8c99185a22cc60b850d012e114c64883ee993b32346178c8b16c62c9c571845507d60fbc451835706b2008c64c87eb193630b44598c170dce195264dc41518dd32665b18ae30a1e141464acc17116630b420a841300e132366458b63164e2b8c45888b7185a305c646850f191e0fb4648c35706b2008a647c8b1185a10546474c8d8fd631bc20a868f07da228c3294c8b96c62c9c5718c8b033a32440bc817b18f6324c6448c2f1162323c6168c6f1919324e3f387ed05da14b40384c919926322e645817b06b2305c1f388b7088230ba645cc2b15c62c9c63d8c9506ae0f840118c8b182e326445b88b303a630bc6488c2c99172d8c5938ae302f205cc63e850f18de1fb461688b1191532565718b2718f62d8c1f381d1192a1f9c3f6852d192e008c64c81730a1a01c404b82eb0622086a64ccc1702fe22dc459819f185e30b447f88d4992f2d8c593850f0a16305c04b88b708a630ba64ac1d116c62c9c5718315012e213c2b08c2f191a22c445b8c2d182e05cc6374c93982e22cc2058c2c992323fc47c4c8f96c62b8c45888b7185a305c209850700e132365b18b2715c61fac3f487410e86008c0bd8175182e22dc645cc2f191321444278096990f2574642c05d190724bc4a84c819256036c63fc929001d31f63a0850f0fd531ee3a08743004531e60718c77801e31d602e8929152a253a639ca95125131c655489d898df204c408807098db1434372864c98d70d2c20283e898ab228462a4c69885a2392633c4cd0be53196284849698c7096c12e8c61801e020c4968a9712b9317e4978c5d92ba020a62dc93f153d316624584890fc9315e133879c98ab09ac3ce437184720d3c1b88023095e174a629c0f70ba5314661a8c3d0f46310a627c0310182066c0be808500e1) (q (ReplayFast.packedGroup 6 0x346e1148d1a9d1b1264745c4bb09dd3a261d88b4a9d0f161c0708e6d1d0b286c4a38a270bce043c7384e83909223da740c10f0bcd39de50d810f128e289c2f34e359cee0d9a24ac089010e018447b88f511a6234424a83d50586085c10c8e350fc9125604480630fd21f9c31e84950a2139fe402888a9cfb20944444e7b8b0e16da73cc8250f0935266a483849cef37544e64e758b5205f2739c4bb09e139c61d28b4e9cdf1adc5bd4e6d8b0e16e2735c1e10e0939a6137879e9ccf09bc3ce4e658d062352731c90111a5398635b88e29cbf043c5a14e5d86820e1262dcc5b14b1396e213842d1cb311cc2058b529caf16444954e558fde2362729c2570f1139462c5858d18ed393e1a6834f004539360a189d9155225ea496ca971259328e0f1813e925f24bc24f8ca2990f321c0414e4b821e0e1a724c0dd06cd35b60708d6c9c8f171c1bc4e458f761e5a721c6ab0c9d39064a7805c9c7f11042394e3d8c1a18945ad8b431a63161c62fc0e10b71254662f895098ff34c43ac492b925631fa71dcaa31a6616e271cc0e106cd359e2d08d669c6f020c41a8963148229d271ac8a50926387c32088d09c6734943ad4e31952a2822717c4890a5212e26adc59b0c9d206e48d8e2f1a6a206c6ad4e2f91aa234c34e8d929c5b1c9c41b8c3c9c5722c44628a99128e2a9c6344dbb8afe36ea714c0c9025534d620f8d349c4f210c712c26d0f3138867108697103e2342710cd631c41388e0f986990e39388646888d30d3234d270fccc70a21387647a88f90896333a70dc7a7099a30f26fbc4d51bed386601084d30f2e1e7442182729c2f183430f8c089c2b14d425c4e1390862232706ce09103e20847064e118e661dc2707ce09103a206c706cc9900e2382e20f88d49c132344469841d1931381e3588c1e9c0b168432a864d0bfa031c347817c839307240ea847299331a3c64c4e03888e23e2700c6210e4137fe26587969bfb227c2e94d4d8c0a35326fdc8370f2d37e636a84c90bf537de42087969beb1fbc3b64df3869632926f8c24b0f3d37be26e85d29bdb12d42eb4deb885a36aa6f4c2e900e129764a18a5c9bcf1cec3cb4de59182378e6918a98999b20e46664ddf9bbe2bc26f0caa914a9377e1bf8ddd87762b026edccf70bc537665498a2a9baf32ac2f14dd59552289a6e9cc9f11c5374666e8a54886f020c21b89f392c229cc4f94dcf900a23426e6c73511490dfe1bf8af09b6f08fc3e08d958e6a363e401876e8a8b150c2a24d5f805a00a46af4a438c0217da4b2ca431277020c49d89649b170fdc1e5437f9b6e0dfa6c4c58f0d5a18ca4dac8a10fcd0dfe0828ad9136a0dfa6bbc17b0ca9345e2d08d94936b183468b889513690dfe56c860d06fd340e4e883cb127e27a21bfc37f15b204141d88ac9074a2b3419c89b5936a25044e98d02936b22bc4da83a51aee3624566437f95b218346c58ad9020a00b40148923122e2b8457a8d8f15aa19b42df8a23128627540158029074a0ec45668ac906fe0da26c7c92115da242c57c8cd50b3217e425d86ab099a363c5744d8b95b204144918917121624845708af515f22bb4016802b0052362c56a866d0b7e288c4a189d5074a0ec45668ac906720da26c5ccd5137e1aac2668ae9104e239c556893f13ba29941d28d8b1599372e20888d89b9305ec1f74d91902e01c24dbc41b11a925164a289b69b1f209c4718aad127e29941d28acd1b221e2c3d38d8e9b1726fc25d8d911b15371e41888e293672a4c4d94dc59a4629526e1cdb911893706016802b1a3536fe25a876c9b7b206c4474dbb902e223a6c9c81b1b2536e662d89d09b6f043c6884db598b6287a6d9c8270e4e1e126d8c7270f1136be39388270f461e1a6d6c35108a20fa26d5c6b711cd36a63748da790a623d26d2c4cd0f2d368e4718d23148936860158029004e05141b68d9f939e25f26cec53f09fd366e1888096993f327c5534d998f6622ba6cbc4bb0f0915162a288e293df27bc2014d778056009c3d087cf1aed273e54e89ce9b2b1b342fb4d03805600a46814d898c1a362252bca9d14ad364e40e80709b2326fc2668ae904ae363e1dc8ac49303293c4c04d8d8f9222ba6c5c38311321e326c4c8af0496339c6c44985952a26126c4cae90f9e095c5624d8791ce1544472495d810605944ae8987952e261a6c0c3511b0136163f887a319b135e66bc89cc9b07143c3294d8188160fa26bfc83911ed35f62f1854f11c535ee41688e29af3251c55388e69aef0a445624d75805a00a46b64d738db635ba6b8c23f0f8e1dba6b7c84f11e935b62c385ba9ad725044da4d69913a27345548a849acf1b7c6b2c50d0ca9358e41080709ac313142fc4d5f8cda16fa4bac987152e25d26aec6ab11c5356e34d88d09ab32a7454d4d578c12355649188ae99db00b40148cec9aa7180c4574d518d56239a6a7c921115d35362cc85f89a9718344574d4998e227326a3c44118d5351649e8a629a871f3c4574d418d5617da69fc6e30bf934f641287989a6f166c69b4d3b907223d269cc50f0ca931562638c549a6f19fc32749d7928a275a69ac41d00e134ce4a18a229a6316ec697ca5b1502288268bc90b122e345a696c3691a57288c694ca4f13a9349e54e8a1c9a4b32fc4e94d2395522a9a690c6e10bf9347e49a81649a3b19744624d1b8e4e) (ReplayFast.packedGroup 6 0x34e249fc90b16e524f6451850f18fa0f9432a470d85820fba24ac58f1d0109fe3868b73074a2d3c6398b77092a2d6c32b827f084e11045a98341127a3bfc744493d9532251c4ec87098776397c1c2427f892a2d6c3868b73074a2d3c4858ee316de31cc05380a500c2017c23983b107720eec1f8842516962d1c5a188f70672043c412870915322a6c54f8947127a24fc4ec8a7b13a20e1c1b28257043a08a4141827f16d62d9c43587ad0e663c063f7876e8e130fc43848ee316de31cc5bb8657118a232445987ef0fe22d7c5b387350c7a3bf41ec87ea9dff22d41fb88c49dfb166c4524ee38e1a243c639870d092a2d6c32b8ee29dbb02a40538edc9dc73b8c77cc3b116e53b8e5bb80a9014e2d2c77c88f3088222344458b530fde22d41fb88c7153e24fc5b98a59077222b47718b469df33be45a78b4b06722ddc05380a508e60fc477e8a99128e2dcc4ec83b9077623dc5a38b43107e043c5b58257070d3bf605480a71dea232277cc4471afd3bd63f7883911153b7641c888c98e712543848089010a1a2434986ee8f97003c63989928e1b12543848089010a1bd433f86f6892b1c3477484951dba2ddc5bd87090d56195c3e58b729dcf209c4714e53916202a40538ee68f972d3c45885990c0622bc3d08ef90bf212ec3e58b670f7a1eb43e28b6f16d62d1c413825711c63adc3c547cb91621f2c77a8e888f971e845538aad128e24fc54c8a6511821fc45b787cb0f662d1c5b587271ca53be630188af169e22c40828ef916ce22c43e48ec716de2dac3f8882711823a3477dccdd15313be63d087bd0f5a1f145b78b6b168e209c12b88e3155a24fc4ee8a65070e3bde44c8786829302145818149017e04aa77ac3391162029c05288e7084e11cc1dc83f1168e23141148aa51de3275c1b2470d9dd2125476e86ab0cae0224042870d0de618f431f8ef116e53bce5538a79955229e2778cb7b16ee22c44908b6f11520ee41d8846708d62d2c7788aa7128e2a6446288c107ee1fbc3f88b5316ce0fa439a8ea10edd3bc65a780871606238c4738825104e10b45b58b530e761e6466982729ddf215c3f24eed86960fa2775cde311893ba61d28b729dcf223c44687ef104a3b964608de311c53b8e05480a7115e1e843d9888b0f7a2dac3f78ea516cd3b8638088c51dbf35645234edd8e12022404286890d261bca24ac05f00c61b5c37086a50e122dcc47f8603115e12543e78b46892b23fc30188af1d8e125476dc7c316cd12565b588ff115e1e8424a83b1169608a476e88f71bc31c9c47f83a508ba2d3c469825706721fbc76d8de11d493b765a588ff014e029447983a508e62d3c1f8833906c939e60aa863294b70d441f349418fde234a24ac7a11d12274c4a08a5b139a251c530872711fe02a405182291d4a1d743f7849909de125425d8e789d93034c7644edb93b229841c18787084e209447b4ed981e60de26a6c1211a993b2624c85d29d4b08a466c4e879bc22762384c06300be3a1c38486d70dc21a82384cea50e122dbc76487c916e53b5e114875c9cb3029c05288e911c6109c45c8e589dab1f7c1f74ec9900a02a4053891b111d3b0e3d9888c8e133a1c752870900c6017c35085a10c7a195c31f8ec3169e3b245b94ed3904a238a764cb7b10b21aac05480a30112021c5818063157e18347638b6b10ae209c7648b670f461c9c76984b909de12ec2f8878514ca24fc55688e311d222e42138b5306a222941cb8743075209d2769c08700c200843a087ed114a0d441614ed184fe21aa767c73b16d53b26043806110161cd43f588a506a20d4c1614ec396f61aac7618b7316f622e45a9889311222d5c7638b6b104e3b22766c0a90146018c55f84ef09ea12643d08e8d0f8629845b384b9128e316452a8ecb8fde1d62764cec716d6183405480a31d9613bc27a84991d1a3b242db4ecb96062afc25d85f1098a32444528c7b0e6a03445b380d30f4616e43c28ec999ba286a679ccf301053b0e5b98ec316d63b1e05480a31d8b13343dc860d09e93b0e41388e3155a24fc5328b731d1a183448b88ae9d8303841b44e8d8f421f0c3e78b67168e1c9c6e9c2570f0d1c265bd8ea51d0e2d5c35586570e121c343668b5f0b1222dc5b988af1d662dac1d88b4b1ba63a3475fc3b9168d3a367468ead8f922dba746cb6b16ce1c9c3d088271d1a2d3c19c8d4584ae22743c38d45150d3a3641380a901460eac5a180e111c62a9c5568947127e286c53285bd1d1a1e126e9c7a1116e16243e287bd168e2dbc4138ead169e0eac5a180e11ba616e2756c827116e162412b83bb168603842dc8a1b128e28cc5308aa70c621e1c27c8eac9d7b0e0c75dcaad1d732a4c4ee4eb7955a3ad65498a649d671ee44574eb1873e2d3a757c80b0fc93ab6392872716ce202c46987e5081620945a9842d11d53aae05480a7100a223a754c73b0fc93a9e40288d29d4b3a1c031805f0d521b343534ea383161c02742c3bb1d093a860308abf0422090a742cb5716b62d0c74485871d0a38f274fca2f149e278274eca29153a2a1a74dc0a9014602245818063157e135c25c84f09d330d2474bc73311493a1e5b98b5b16ae1aac32b8e871d2b0eec5a14e9386d227544a1c943144639b26ebcdd71cd93a1e1d88e8716953a46114836c9d1f1e8425d80a901461f0c2778b670932))) (q (q (ReplayFast.packedGroup 6 0x2dec5a988f913b2251a646c619154d31ee4858b7a954f09fc05480a500be018c79886a8928703844a18aa2944f209441388f516f5278e3e184f709ea12a426b464384fe2a9c7a383710e762a9c51388a3157e2c0c64686410c8631ec5a989e30d12018c2d384b90b523d9c5b189dd16ae161c3dc85d9010a2dec35b88b9192237ac4738b4f084e09bc6644c918152028c5568a93145639cc2f14c7b85821fac46783ec944f0dc4553868913c63d9c5b187b90e7627742ec827f0cae2294513850f0caa3d2c49e83e11196397c4578e6f1d09289e5ab8abf00c612e468a8b4f18f62d2c2c380a9014613dc27886251c7a12ec5a18a1b021e2aa451385e898f72afc5818e4e954f278c7b38b630e760dc44ee827f00be2afc581806316ee1aa42cd88a5066e2a9c6488d1516a62d3c45a8f6d16f637ac2168aad1d721c22553c73b00c2018c28786551e960f9449e8cd11045278e3dc8f6716c61cec1b889dd010e018455f8b030cae3dbc5bb868910162d5c3b6876f0b0e12642db8a1b1552289c5538c7b104a21245bd86b70bc6238c25484bb11721e745a9820d1922278a63dc73b0f3231ec7904f6f9ece017c03188bd14ca1aa27b6c27f1ed321247b24a658c3229927b3c27f01520294798c61f1e613d865498a1e9ea30f944524f4791fe3c32774cd2f0eb131ee1068c8c94b32a4c52c49e3991a22924eecb5b16e618341b88b5b0b4209fc2f985f7157e2c0c4ee812713c631ea4bfca9312fd278e7a38ee91a29277613f837116b62dcc4ee85a10be612ec2fb868913c62d5a774c48d0ca9278e5a780851606245c1d888af16960eec1dc87a1168638a45a380e1114a1c9439a873b16ce2dac1148ce093bb27745b98b5b00be018c30186090d5127767748b4f16ee2d6c5b983710b4209fc32b85f7020a3d8477c8b4b13c63d445a98eff153e2a4c4ee8f6716f63da42138f6b921623e27b4c33907093d9e5a98eff153e2a4c4ee8b4f06723d8e21683849ea30dc413f8b5b0b4217dc2f98abf1606324424381490ba5278e32b837116e62ddc774827f16b616842fb8ef9157e2c0c4f1811d18f5278e5a78b4b067216842fb8105010e02140308abf160604ac0638f6716f622c47b1838513b6278c54e89f715362acc77f88c1118a23945a987ef07e220947a88f209ecf16842fb80c7114a19543ee8f65921623d27b1c427085a2d4c1f788a50fc619527b0c27f16e602a4052805f00c63cc43544ed78e4e1e9476b4f5f94ca2d9a7aec8b10fe236cc77d88c098e718046394f5b8c0e1c827acc18d0e013d5e4fb89e29eab1cd43b64f21914a1f943f3850f042e3c827a9c90f11e93d4632a87e307d93d3e3f183ee9e9b209c7674e5f84fe397a7a5c08500be3d26066817c9a2b2afc5818d149e8f021402f835106aa05f27a2c5a111493d0e1a888a49e4b20943f34f0b92221c821b8c27f0152029402f80631e160dc43508f250d4d0dc61b88b7298f731ec4524f4184520da279fc5e30f0a3cf66478a2c9d5f02a40518b03011213d427b84a709ad0dc675783711e1609fc79e8f3f16f623d447c88491bc32dac45787a116ce1f3c5a383b11bc22d2a79fceaf1e7a09fc3498f3f16c5396e72d8e709cff02a40538e7e9e7f2d7c35888b707622d2c1d28b4f0672396c4738aad152627741c28709020a33545ad4e5b814e029472d4f3d922e3aba79dc7a31b663adc4734eaf9e1609fc05480a500be018c7574f39820a054c5a14f378152029c3f7883711113cd613387989e670d244524f3192461c82797c34b1b993cb61a88dcc9e0b1eb43cc437184fe02a478580a500be018c1b88eaf8d4a1c84682c92316e529963e18d0486e33abc1b8891b16dd0dc6757891d1e0a2dec1b88f0b16be017c031865716c61a8468287a10f5e29945b54f05920a3abe1b88f0b16be09fc05480a500be018c32b87210d423c145b78eaf1a0b02a40518d049e0b02a40538f049d5f1e8475787af16d53abe05480a50e422d8c47a8b7b14cb209c05480a3116e1ac44718aad15562a4c54e8a65146a12d427784bb0f0a1c9444b863109f23aba249c37109253cae5578871193b2a0453f4493810e018455f808900c6202c39a87e70fca1444010848909260b0c64e8f2986962292790cc9105850dc639a880b1e1609fc05480a500be018c1b88b6b1e421a84792c91d0e413c863d78dbe86e33c84785827f01520294043805f0112018c3bb885706e21a84481872086e31ddc78580a90146018455f8b03096a1db43b984ef0f8e3c941218f29091e0dc44524f29957e2c0c04484d700461664793c34f11493c9604480630042083c28887ea9e433c845b94f238f7e36fa790c8150152029c48987bd111d3c7e2cc85f29e3b1ccc11f87b10ee134a65118d2906cd3c6e24c85b69e173c2c30f8b729e333a7c1c245ab803a00842d54f17821e038419c8e6d070a31c450d4f158f7e223a789c38519820e0a4afc95f01053c4641c88fa9e1f145c27f494f80ba253c504ca95141213fa786c84911e93c2e02f80631e161a8273fc8251cfd3c2e30c8b729e1320547314f0781062584539899703c93c1640a888a9e07239c75d83849dc724147014e5f927e23e2526ca4f149931ce2cc8c6693b3228444f827f0cae2c0c55f8c7b0e6a05ec5b386550fe21f8c46483f107d9251e4528c9107c2) (ReplayFast.packedGroup 6 0x65a4b1c98d032d02f64b380bc92c325ac05e495992d202f2041c963010525564b0808280bb256402e495392a6017249cc95500b9003e49c800e926f24dc00749339266003a498c931001d334e3a18cd29ebb1e8c7ae4439904e10e2533c72714cd386600d8e18998300ec6604c63807a318a70ec0471c39383e48d8e0e925300ac4944fdb8e6a3f6a646c619191937ae45c8dea9e2f1ebc78b4f3986a63ce2752c7a51d49389e39f8e269c47247471141178076045a190c09f0641334639d8cd08647027c19141e5813a07920f3c09d03cd039e01480e698d322e4634431f813e0c7a116c02b0459046601d8118822b00ec08a4261807a098212fc03d04bd098e01e8262898300fc26044c3807e130a252c02d0949128e01684a28ae302842b8404b804e012a2b9c0a10ae50136013804c81cb00a40724ff7916223927cfc9171f3d385601a8e149c53010c71444d7808e135a2c1c0a90b0503ee01880fa81ff00c407f40fd806203f2080c03102010cd6053833480a3010402841f7814a07da667c047199d04ae021812a825b010c0964131808604c2097c043025d09e6022827884e701141394133808604ca081c03102050926019824884ef011413b427b808a09ea13ac04504e912e601a84b8848b00cc12242478066091a121c03304853dfe0528f7e9c5f00d471749298e4e1cb4397800f045a24a454a89a09feb14343264ff38a1a1faa7f8c40b1cc93fbe26a879e9de73bcc4724fed8a1a1f927f5c50d0e76212c3f24fe98a1a15a27f3c5a10be53f9630385f29fc71f5c3b749d1952627427f0c6b71f593f7e7e28e369fbb12a424b4fdb901a1f94294876c9fb3067c1f44fd783a60fa27eac0d5027d3f4e403880900e13f1e63788d299af0ae41f34951916220b44178cd71f8625447e3495b92b6020a66bc8b11f863f2c66b4fd18a061f927e7c6d111f13f3636b88f89f9719cc7e4c3ff11893f1e46188c107fe0ff4338805c9f8b0c0c18083829f8710d47e0c6bd11cd335e4a88cd69f7f1cec3cf4fbd81ba0ffc1b34fbb847a0ae41774fb983260d9a4abc05d1482255a7dbc6c11f6b163c2f14fb3912e1d627d8c65d17ed3ebe4438533111929fe53f8a8114953eb619c810f070e3a7c2f54fab9ab228a21c0c381027d3ea645888c29f4f1c9c5fd4de7899a1eec6f3492d925a003a7d2c3b918013e8e15f831699070c7c02e8c83139126d64da83e693fb2a444fe4fa185ea0bcc1c149fb952e27ea7cfc40b11a528ae5498a2b0bcd3e7642487989f37085410983e69f331fbc7cbc7350edd3e56779886a9f2722cc32e88c09f2333dc7404f8f85be0f9a7c6c84911f93e2e4128de693e7096c3978786887320a4415808313e610e27c4c2c107cd3e1e1a583e69f0b12a43b64f83898a17ca7c0c6e111f93dee25d8f7a9eff071c0cc81f69eeb3dd43c24f7d89323dee2b584ee94f3225c3c34a6194f229827bcc50b092d3dde2c78bf69eeb225c2f44f73924a16044464f7190d6230c7b7cd5914f53db6259876c9ecf0fbc1f3819d1925364640c8d9094032a545004f5f90922ff27acc75b0ec21ca42514f47868210b41e54f3984de0e5a798c59b0d1223546ad8f218c9a0bb40ce8cc700e13c5e3998ecd89961e72758ca9f149219cc7ac88c49d5710d436488e69ccf1cfc7334e9d8d3a1a6c0384e8f8d2e1a640384e8b8d6a1c142a085e29d0b00d43b84a87950e2272654c257195139ce4838e609b3701146cd4e71908e114c47b4e6f806200d42e94e618c1a363272fc7bd0ee9367e6cf83669cb30cec19c8bca9ca7166430185d09bc314c44684c91845232447524cc9966e025a4adca9512b53246692836494cf1e146e8875894bb227474e85e2944f00c401a85d49447212422088fc943f0dc45b94a1d810604544b08a7312f1278e19d836493bb16dc4a3cd2f0eb9190e228839686e333245b7864316d6278c5b387a30e4e287c4ee8371128e1a245ab85870d062d8c13f80870112195c50e8b4b14462dec42b86b7104e3cfc25d8ecd1d61288e47f8de111f128765b387a30e4e2d5c2c380a50146021402f8abf00c6288c5bd88ff11f2289c52e8c910f0a298c5338a9d1502287451685b90bd2034c0708f3894bb12e4717801f0916169c32a88a507c205f2511c7a30e4e161c05480a30d6e209c79f84bb192213d424c87cf0b6e2d1c5118a5d1d1d38f679e85e293c7287c4ee86430bb202a40518b030112278a50fc9dd06e2251c3448b5704fe195c50f88ff11f2109c1d883a516962d3c78b86251685287e4a389170c862dac6648b6f16f6209c1b889470d062d8c4ee86b70cae1a245ab83b11cb22d2c5568a93143e38f2727c8ff11e933264a389130f923aaa553ca9f118d251e4a38b6f06e22a9c33f8b6313ba09fc32b8cc9115a2ddc6668b7b12421adc7294d15920e22ba664c94716de27743218aa70bb232363e48eae98f722c47304a9b916223024a3c64316d609fc4a3882718f6289a4a3c9dd0c862dac5bb8aa7191a17646648a651d5e2d9c39387f1128e324424c875914aa2aa45308e8d1ce1251e5bb864316d61c9c32b89dd154e32342ec8cc90f0a3d745318b7b153a2a6c49f894699931e847574c918152028c74549d98f461d624a3c65716ee2a9c646894711821fc47af494796ee0dc4553859b04fe2afc58188b1116a)) (q (ReplayFast.packedGroup 6 0x257a83ecaab203a0e945ea50778676415483b858920fa2e945d88b45158a2c2432c90971a4e284c2db875120e5425e555901d212b0e945cd5093a03a42465098aaaa0fb08a42c4905520fa420c6178c2d211a2aac80e908f874a2f4a846cb6115c22c9419d8d27139e284c394872b21130cec1b489e301c6036c1f883f3126223544a9865720dd420e2c48659210628a452385e30bce1bfc3808ddf036602842a0803f0452162484487290e56422c50d8a2513da275c319863113c6056c0b0851520c1422e39587290e4e00fc73680db20fd422605082290b120cec4cd899d113a28dc69989d70c6618c473689e302b6145407083f3210f0794842c939132d420e32c85890676349c4fb8a1319da16dc73686330c621c9c394872b0942038c07080db02be42042f18dd5148a1bfc380853f03ca13fc5078996a10300fc2a3907f8986003c503507d8452162460a8c0920f22aac80e907b874a2f3a83ccb1d16b22b648395077a0aa308c60b8ba3180e161c1148b5d16422b748398aab203a41d61d28bd0a0e70cec69389cf14260da44f187290e56038c06d83f312563904838c66b20df12842db4a0d89fe24c4506505f91f2417a836cbbd20d72eec3568bb8a0d32fe45fb86ad17e9419e39390630d5a41964248c26a0c72124606505fa0aa312c82b8c0115e230ac5d68b35186a307c5f78c11178a19642c4833b20c62ab45558ab11ec2266c4fb8a4d20be39b2831cbef06761964114903907462e4c749c0e11d2541861f98c76a0bf1ca439586330e0202bc0c280e11256057c82ec99303c9416e2c486590dfe1c042a28955132e07940c1818b0c6616e47b08a36a0b3261c62e5057917222dc5f25055a0aa415c60b86c11811415e35886b7180d41566178c150d5a308a829c3410705414615987e8a09f30ac32e8c1ea09b1ba4375801aa09715642b184f4a0930b047b3504795e230ac59a8b7118862e4c38086ff03c60784822c56f0ada321a821c10f0bd540968128b96a08330bc32e8c22a07f12dc3b9503d861e0c4c10d503b84da1e7a81ccbdb17de4074625503785823f4c3f350359fa61f92819c0950abe40c63f68af7058540be3da8796a05b158c2af8496a057011c02185f8a0531f44684873d0e7e010a813c1d7026140965c1901d1701408e2b184d6a043074c0be501f8112021437a4e8580663a1280ec42d11cd406e2b388572033024437a50178e861bc61a688a48ddb1bc404986eca02b023c04586f4a02721ec43f87e4a02322d44588bf2a01f16743a088a4a01b075c096500b912622542f390099d3e0e1a803c4b109dd401625384eea0071cf43cb50018f5230d27ffc59b0e6a12bc28785d50fca2bdc329880d189d3ff6008801306b53fee5d68bef178a2c8c61a4ff997aa2c2c5d94e21980e19746044c918e821d0c0114ab7967e2adc64888c09c3336cc35285cc9b67174c0d485cc9b030d3c2cf88a4960709fc3438b029923230c1fb8bbd0cba2eea59fc8b3116a2f9259dc33505ce2cde16e87e6966728d432e8a86965f12242558b16965722d477f88c10fe22efa593c79909c21e7a591c3f7116a1fc45858db911852c7e036817c9637011c022879e8bbf177c1c34b178fca2bdc4114abb841e2aea589cb7f07562eca587c7350fce1dbc10b8aba961708a46714b078b36174c2e88535160718f43458af700e12ade55b8be511662302580c50f092d2bde3f282e30fd92aee16f8242956f2f9c32e8be49553089c66c4a7f8e0629fc4394a9d8f4a324254bc91d1c412a5639e8e1895271e8c6d9402395de008a547cadb151d2a3656b8a8c95172b3c5454a8995ee2a22543cae3150d2a165798a8495032bec5404a73959629ca529cac314a529465758a50949f2b9c5274a41958e290251ccad3147128d656f8a34952310ec6c04097957e025a519cabf146528be55e8a2e808300bc0204037957200da4fac02513e9014601780508097026c025404d81360132025c0390095013601c804c812f2aec04b401b8036025a00cc019012d005e00b809680472ccc0114a8f963e008a546cb1b00452a2e589802295132cec0114a87964e008a542cb3700452a0659f802294e72c3c0114a53960e008a528cb2f0045293e595802294832c2c0114a39962e008a51acb23004528ce5818022945f2c04011408d811a008a045c08b0045011e0238022808b011401140418082008a01bc037004527d655b8022811f023c01140438086008a02ec9f500b9003e4fa800e810729040414937948224da4aaca7312a924e65398938926729cc4994a0f94e6283a498ca911261268e54889a292ef2a444bb4971952225c24a6ca9112991cc654b873094172a5c50549bb952e26ea4b7ca9712dd26e654a89b8934f2a544d3499b9526266a4b4ca9312d1284e54e8a8692d72a744b540bd953a02f24fbca9d1469279e54e89e693332aa44cc49ed955228ca16dc9f705b5259e4fb8966832f27dc0cb496193ee25824e2c9f713d9260e4fb898292b3293c4ac49c3949e28e24cfca4f145d154e5408552931b2a044c6420b9502082a44eca8f11392676546889c93372a2444e4999950a22724c8ca8b11391cc65288730931f294c39845539426154a16dc9c505b526364e182da84172674105496b9332082a4b4c99b0415259e4cf820a838b26440e24197931e) (ReplayFast.packedGroup 6 0x2dec5895077959e2d3c589506d8c323aca679c03f085e238c2a78cf3098541a6050809d0e09419e5758b6b16254196616905f95c62d8c589d0a30d3a1a6c507cc6f140334d4469496da0be109c846896d173a2fa45da8bf117de2f945f38be30d5a2f842c482290cb2393c41283151402283c44a8ccd1092213c5f68beb0f522c4c52b89cf1d4a1fbc46983f106c92c4e79f84bd097e2d4458a8ad116a628a45238a630bce1c043c381b304aa095c1288c5d179624b422c80ab0036006451c4a0f9c9e28045f38be117ca162432c8a0f1a4e284c2dc8e5901c20eac5c14a0f9c9e28045f28be717c61ab45f085890cb228a452385e30bce1bfc3808a0f1dc63962507c54117c22f942c48be70cb226644ce8a1b138616dc31986310942127c858898b141e13fa500c72710922faa4b6c96d20d22c4c5008c1f18561ab46084a01940222ec8448c209627309460586ad18312806836833b084e28046098ba1180e302472782290b12196483390791332276c50d8b1294030cec213858720ca1ab456e8b2116ba2e8c61082291401419619d8427164a30b45708b61174a41dc727822913b641944cc8a551436273484f85b7088e127c857496d92da22ec6108c1f2113393c18a884f089628265af801b002e006451a496d92da282461a5083949a178c831cf5f0dfd28266008c1118562f1460f9083175925b64b68bfb186e2b945948c25177e302c60c8e4f0cb20cec2c38a091a4e27dc50985b90b6e18c424280db0a2e42242f18dd5148a1bfc29f9062a13b129400789fea11319642db85170b72036c2428b2915ca151c8314a098b0e0cec32c8a29148e178c37f8541211226644ce8a1b138616dc31884770a36129450489f8a113196437f854116522b942418f5f143627b4319863102c21454831d0630e5e2832831c84918613d7e24185410b7216dc06d851b213925b64b68bf717ea2edc601858f0676393c7af899d133e111c5e68e8107762e127afc7271ebd25b6213896d18262e846038bb91812393c11485890676196483c89db1626286c4cc872720c52c4e2dc80e1170e189445783ab0f722f3c65d8c0c92db109c2c3896d15ba2c845ae8ba317763084114833b1403393c5008999113a295450d89cd213e16dc223849f17a242241278f57070528063938849183525b62c38427216642d45e38e4f104a28044b68a1306823b8c5d9496d961a2b2432c85871452291c53185e30bce1bfc380854112da286c69989ed0c6618c40b0847f0a2a42b44ce4a018e4e21245e0496d961a2b242dc85b7015a04dc0c5849f16fe0394312896d115e28044958b130f4227cc26150b58cb2161c19d9083175e393c85b8a13133a29744ed8a471a661bfc2a090b4a16f1c9c4248ba8a16b2c245628b450b0e16e42db80e1093e2df431288af07561ee45cd8f13175142ce2c38427164a30b45708b61174a2ef47278229067641dc4ed8a290bc641944ce8991113a34cc4e18cbf13ae427c318844708fe42be5e98383049e422284fc65711a223543f783f10ebe16d41b550658e4e4192846d08d213d42a619d8a12a13f41545f38be117e62b4458a8be9176a2f945f1865920ae239c8548589155a349c4fb8dd91cf639b43198631093e038c06d90b2a11b4154850908d16ae301456b8bfb15aa2fdc5fa8bb71806239c2c7833b155a2aac6ec899b13ee1c9c394872b2146195c319863102c242042f1508da14241548468c0b182a2e846038bb91812239c114858920f22aaa846d0a10b0e42346118c1718322b745908b5d17462eec473822920e62aaa846c587211a2b945948c25177e30e432c833b11ce2ab45558f611bb2266c4fb85b71cda178c24186310a2e036c84f508d8b0e42345e48bbd15922c344738659155a2aac7b08dd913ee16dc73685e30bce18c4250849f015a42ba846d08d11ce30bc8418bb0a11b0cec2c38aad15563d846ec899b13ee33b42f190770cb218c42a3908aa0ef30b45d282292119417e82f88f920aa41dc5f38be117e62b4458a8b5117d22ed45f28be30cb2415c2c490a91a4e27dc2db8e6d0c6618c424f80e301b642cc4cf8dd51562291447388e30e0206d42a5830320b341640b150b38bc6179c85581b91426058c19e8931131142a65f08be717ca162482b865916a22c545148a471556178c2f386ff0e02239c471854103660c0c49d8955140e28644c590b10c6628dc7b085b7215212844138572a16306cc05a818302c542a65f08be50b122f9c32c85b7093e130a83bd0a120aa41dc5e48bb7177a2efc5648b0d16922eec5dc86590b1242a469389f70b6e18cc31884a1093e057c0b090af0bc6267c55888e711c610bc1e3854b18ba284c395892ca15f151c8558a13215b0d1c50650ab8e4e1cac84050a99556429e80e90a5874a2eca850c8b91176308a83bc33b20aa41dc6028bfb17ea300c5fb858f16322d5456a8ad716ae42844fb8a130e4e1ca439590a30cae18cc318815f02c224b484085e3133e2ac447388e3085e152c62e50a391a2235420f8c6ea1432aac84dd01d20fb0e945e650778676415483b8ae516522d946128c391816306432c858f20fa349c4fb8a130b6e39b4319863108fa038406d815f0a2e426c2f1909f8a8e427625289f9140224ac39784c2a137267c6ea8ab1148a239c217905aa13310bc50e509792ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce419d8aad15562ac47b0899b13ee293462f86310c662e540ad816102be18446ce910096bf42845af90250d622fdc60f910d1832183445787ad0f7a0e9460d8c1d17a2444e4138c68a223087c1128e50a21f1f0c457510da21a1ac48838229067603841b489cd13321c9c3068eb31835443635886ab06761614883822901c20da44e98c8f0c1a3acc73085f31836307425d8a92a21734941b45025a14240748129075183d44261b490e59a5616fa812d0a111ce0f048128c01207241dc84dc3a31725409685088e3104a239c19d83c12136162432c902520ee440430890e5171941de32c85890676038462f8a1b144a27b44eb863307860d9a812c2291a5a0e941dd90249a5b03846968c5e96bf2ac45268aab13ee2ab47b0833b07822d7c6008af1166a307c2c486590d62266c62f86330c621c940ad816102be13e46ce8c3521ca202c46988d10fd606ac170830f0d420b0c29a820f0ee53676242872b125a003c4ca8a1103ca1c0c28a8d9c96bf41dc3588bf716be3064871c7c31a9541de83b8bf716be438c60c50b58b1616344954b5f96be2b7c5568f61067642d444b90a30cae317c883c3bb171142d61148aad1556284c30689d114b222bc3d0875d0b660da283bcaad1ec241dc85a85890cb2317c3069101915e0e941dd8b8d17021eb48578b8ea16b438c5fd47cb8f96079283bc229155a27444f183f1216a41dc875c7a11a9542d63068727112e2ab44e8833b06d2342c55590b501c20eec5a08b0520e542d67598bfca0ef2ab452c89410eb541965d78bad17461ac45cf86590b122c245628b450676419450d89ed1a462664319863111ce238c0b0815f090a10bc412854b21ca257c5d3872b126141961dd85b901c22df2249d065092642d2833c5971261124e880849312da419c83b50c78eba31742918c84a1731a746375067a18e42e483387a10f5244246a99106a1731ac485c5067a142417c8338c4921d630fa833d0bf20ce43ae3018eb2a0bf42bc87590bf0e4e1ddc114833b0b32180c6a98ec915561f2482f51099aa63122883c5990c0239bc5b9881b188544165b48b2d190d440e1148ec8a20341e46264ec994ae273c3ae8ec906d143fe2cc860521fb04842fb50fb8b2a284a87cc1e50e0d431612a825118c1124e24990c4a1ef1cd44018f22a1eb31cc6848da50ace075c37950f3893243c63b8876d21df0bac12150ed87e608941b250cf852a0a4c0fd8262892725b48508603115e1eb42498c21185a2ebc6268c3f0d62418e857908c8927180c2cc8e6f0926418c5bd8e1ea0c7418c3588b631c3d418e5af8e1f9016387c74e88d08927180c2cc8e6f09262d2c58948db8b2e16540af8c608927180c2cc8e6f09262dec8318603115e16642e6876711a1124e19d8603115e1eb43de85991cde428482f8aad13a2236c24990639d3a387e410873511a60ba417087730fce1fac25785611c3d253e4cd86310c661cb428a853f02b6253a46dc603115e166472985cd01a61d9c1b383f111b5417e86788e292db428482a896d0e8a417c8318c03184230b45e38b3915ea304c62686590676420c80e90eb97ba0e9462450838b0e2ab45588f611bb2420c4cd50e9a03a4232831d0e31896438c60890e320aa428483150e7949a1bfa831cbc5183e30ac19d874521ce163c5568ab11ec237644cd8a4d0bc6179c01f8ddf1802196483150e791c62094872c73510161f9446888d3198e4372871c7c321bd43862dd83690932087470850df8e6a202c46888d30eda14d486ec1ab0d41436e67b88e2a1b3038486bc6590b71417e4b690552142431482f8c21182631342c787c3074a2f7480e8aad1bb23a04457861d172942be80e842d04ae422282fd05f16f62bec3e1873510161dbc46888d305d23a7282fd05f215d422675d9052a0bf422482f50c18f7a1dba85ec42d1975422682a90bd2142422486050d59426434655588e2a113422439290d0a1a73a045ec50d1896a1f0c866c80b0ed942262c7833b14ba284c4cc899d097628a45238aab139a270c2f388e711c6377c8448825043a432c86690cfa0ce209c5b78aef1625433640a87bd1f2d432e39987ad0f2d43262ce84af092d4186399876c92db1bb41e0896d20c2431e61b8ae716ce2c4a830c6ed078225b483090c5a17e312285ecadb2179430e218842f190d430656f8b5f162542fe5798b731625418682a906115b6304c85ecb5b162542ee09b8700a0c3418485ccadf16be2c4c61050b786824242830d06520c242d65e390af96962b2c589508182c231da830d06120ef2ebc5638b471625418619d858f214241dc83090af189a36ac5569081133542be19d858f216a284c55590aea16b4204857c8e720f1420639587290e4e163c5568aab1bb227dc2f185e70c6618c46ef81612101418619d858f0b5a41844cc899d142629144e6899f155641a42f388e7215d418632d865f0cae08a42c787290e5642d459c8b7515ea31346d58aad077627446ec8b950bce042483089e2a16b41e41148dab155a274446a90b387e2278a857cddf04520cec2c7865f0cb60e945ef8e810222278c1b480e707e642b64b88952a11306fc834803f085e238c2a7895b2112197c32d8e4107e6278a83bd077189a427e216908d874a2f7283bd07720f142268448632a0ef0e942169076a1130f0c4f1507995f6) (ReplayFast.packedGroup 6 0x25544af897922020e141c180b5022e093c498858b1a5941ce8a1828320e60dc472d88d511ce0fc455689d113c541ce83c914320e64074875914aa0e71fbc705833b155a2aac5588a5913a22934685836901c245443ad889720d241cc55c8c6ea287234c46883f1083a0dc44f18c99139a348c80e90eaa0c718347594e5f843a08a414188d311a210741b88c99006a2b9c3ba8e5f0f5a2bbc4138aea8507455c831914a80f341e403c86bd0d6e450c14188e518d2396c87591012297382c637514787760e945c0510191a6234420e8c9921d70e94567428386762ab455789d1193a342c62790ed13c60fc446a88d306e21a3c14190eb22010a0e55689d113c60fc446987ef11aa0dc452c868f06760da46858aab18de2ae455e8282a28741e4114914311ca31a472d914aa28741e41128229005601e435b86bd0d560cec5568aab155e27444f38c9d189e34648758e0b22020dc45ad88d50b420fc432781551cb60f2a705c68f1c1543ae3f78ab9157a2b9c56d881515de43ac8a051019c1a450c8758c0a9a33234c46883f1083a0dc41b38c99131303840d8c3bb158501e683c833b11c62ab45558a5913a2342c876898900e601e40d889e306d20fc407088d511a6195c1b887ef0506420c8a98e0d15b62b0c3089100850703848a8875b112e41ca0d8c43111c601f403c8073155a27448768c4f0676342c5588a4d1556279c10e8229043e453414188d507e20f2c1e481b10e0219ac68c8e40850708a419d88e3155a27446858aaf193a3ae432b83710d1e420c14187ef22b2383440a802f006a451a8accae718dd45364688371229945262b78702931341e44718aad13a2313c19d8d0b131210b472d915913c60da41f880e111aa234c32b868f229245448a551598452452e1d2914aa2af202c573514d91a6234420e8c99006a2b9c3e18774851321a4144886e931318a483c88e3155a2aac4f389d1189e0cec8ab83f113c60d9c1e5822901b603840b289891316107c8a6837116ce455640588d0a29b08a48aa821f0452087455689d1189e0cec685803515722af457389311272162c335899b229a1c943b95157a0f2238c55689d1189e0cec68588d511a6195c1b8868f229a0da407091490f420e948a89155006600d45738acf1c2242bc57551559c1a454e1dd8b8ca2a31ea43d291511c1e2b0c57586251b3145465c88c3b229f1894759514981c21fbc5588a4d155a29648a48761094241a48438700a29b2ab44e88c4f0676342c75c822922920a0e14183a520a6452e5ea8acf1c1945263f78aaf193a450c017803515722b9c8418815228f2b6c57788690ad61f0c8a2c60d09ed450e3f78d931c1a2ca45b28c33228321ac434831b208944fe3a182b70fcd44f62c385e6a277161c4cd5079958e2d1c5074c4f86760fd4071836692db25b445c8c4d20f230124b6c49312da313c6245139839a11ca89bc01b002e011289ac367030a0f2a899c7710eda08348775131930e26ec15783cf015e0592895c733100644aa897c735101e1dca896c73322571eac3b7511998e630fa627d0bf189d431e3f9856f10d1428611487271d4a20cc863506390162d9a82fc2290ec125b6249862912da300c5d78c4d0b36417c35586bd0d761adc60986031aa633540829063214230dc3de87ad188a30fc4138c69211942863d08af516ea2ce419d822907760e945ca8bdd085a31a41c289db139e3b241b487290e561c9c06a892d187e31743d9882f1889418e19d8aad1d720e947b18bdca0bf2ebc82f8c3721d2300c19d8aad1d72418c60983a517ba10b41c283bb021e2e52831cd530f5a418c61f505f975e300c82f8c13214237ac84650a1975e08a419d8aad1562274475c8a4d13c60da41fa83f32232427c850912987762e5288ccaf516ea1c04382851d0cfb017451e867ca1430cec09b83852119417e3018d530f42417c80fceb3187d25b61e0896d16f635e4602496d92da313a790c2fd12b9390e46a88d11e42193a627cad716ae283e851868d0d1e283a4b6c33b0782166c34488d511a20bb46bc8063203e394c4b68c4f1c85407e34488d507e22d6c80f8d5b1cb605546d58f31a2560f2a6bcc68911aa2344176859b144e3cc46bc81a700e2331c32980c1204135e62cd868916bf18642e8496d85da0fc451386031ca6173406981a70a6e01c41b38e5b1af1124e850896d09262d7c5e48bc5176e2ef45dd911921c62efa88cd1190682429288cc6b1161a2b2485386590b122ab45558ab11ec2266c4fb8a4d0b6e1ca439586330c621bfc25081610a7e28325afcb5f223230aa893c72d0e5e318288cc49316be2fe460b8589185a449c61283bb1716038488c89d51a6616e432b9128a2330cec88c512b938a2aca893cba5224e275469991290cae317c891512996c62b8c851512784520cec1b4912581c2448e1dd8b8aa2431eb43de8c27104e30a288cd12106cd2d7e249896d16be308c88c8c4aa2430fc467f511f90161dca88ec22920e5446660286590b122ec488c90e31871446e32c8589067634b462f821f044a286c69389ed1332291c31986310dfe056c0b084850a2a31da88cc33b0452445e696906587762e5a5afc49312da42845af9064a22b19bc3358c84a1db0cec876510d86d2409644b85b30eb92d7e8508b5f1806308462486b121d21ac432c858915ea)) (q (ReplayFast.packedGroup 6 0xdaa8c4c33b07ee461c6c39183955a2aac4e88d5913ce313c8768eff079619d48c189851c81461e19d83f712aa256c4c591871dfe230c33a86771c82343e87682cd1a1e27328c3c33b153e2a644e889e523060f2a49ac66d1dfe2a6469188e70d761af447283f7067627941e482fd07962a7c4e88f610c52357c6508935168a2c244aa8c5d13160594071836b0b7207f48b4518581c60daa87ec5a10c2243f249ac8e70d7a239417e89d10c52278c8769183043e24d2874c6bd21d22eb28c1c33b189e0d9c8c0c0db02c945fe1b585b922f3087c8b44ca18b1a3282874c66d1dfe2a7c7b08d5f1546293454c8d2313a20cec1fb89e3189e43b48745177878201e4808842d22ee45e4847517d9b5e323c4c84d7d8d8e35f28bdc54f0bc5376e3638ddb1b8d45e61fb866d1dfe2a7c4e8917906760d9c07083bb16f945e63368eff1546293454c8d23153e27447b0842f08620cec1fb8d0b13c6313c8768367043e036c07083bb16822c146795177975a45d461551598d561adc8ac8c10a2eb19b477f8aa3149a2a646918a9f13a23d84217843106760fdc4f18c4f21da342c874c367043e036c59a8b7119e7124c24dc6bb19e5124e4ad849b18b901e6249807921d145ce5e188271781346632b8d18a2e323544698821193145be3da8da4a1d343a45e3449b9c82126c496516d899a17f28adc2cd079d24be8a689990eba0d1c497514d8e561ca449650e996962b2c507496d8d6e44f203cc49300f225b4616509f8e6a45327c8c7bf110d25b65b18ae3141d01e6249896d00f22ebc626915b172a312407088b915ea2dd459c833b1f220d9c4e689d513ca348c699909f043e089487486bd0d7645ac62e842f07920bf4472516ba22a317c8b4c58b0b1a24b284fc0e1067618a46248f9106ce27544c089cd1a46279445c8b751672427c1e583c91b56239c47281bd05fa304c35586bb0b4231744c39165027e041430685f6a2cb06f40f186fd02ca16346965163816a0462773c6b71dcd3e4645c9163213e0e945ee916518261adc2c38f911b5545961148c3722ca352a8b3c4990ee1459645c87bd0f5a311461f9089904e095c84488e4a2c7038419d836913aa34cc4e68d2318e20fcc1fa88b915ea2dd459c909f11ce239435e86bb074a2f741c283831f8a041c127895b18ba257c4988e41222a126a8b0c213058542662189098a2b70eec6244d4193b62aac1c288e7194704146a0407992da124c03c88b9194501e603c8ca2a29b202c3b7514b8c4a443a8a1c587182944066948e6ca0f3266452a875a99472dec57d8a0e91af32fc3ad412182420b1e30784cd0bf101e603c82c720f1218e04d809f05290b1e6518431085a10bc5b98af32296453416388e310c620b47078c4290c7452c8a682c711c62dcc5798e0d22862dc459a8af1067618a4041895f18ba26b453a88d713a627344ea8d6b1baa34cc4c08a4d10c6161c2f189990e561ca48458931222a036c3a4486393ca2dc459a8c5d130e020c53a89ad12b6264c4af8af106764404431805907e61d242c5858d02ca24c48a8c2ad079d1d262dd89990e561c9c3a48263106a0c74147486392b628544a48c5d222a425c8ad86ff00b6012c2b9900110c60a52880cb7315e6038c07081e50e02195c85148d7a2022f6a163cbdb22862dc459a8b7315e62bc419d86ab0d761adc0418c11135a168488089d3139a275465f8d6b13ca34cc4c091591726456c16283f31932193c3268155079e0b1c15682cd1d4a141c1318d35051e235c3d49150a2b703844af897718ba445484b8d2d03c6163408c813ea2b31684839510186760da4070909aa1d70e145ed4ca3a296453447388e51b561aac35d86bd182216845b98af30676456488089cd13ca328c16283f319320f2c0aa864e9947450c88089d3197e27546998981139a27946388c110b422dc459a8af1067618a48b087ef1d4a30f4266915b0be617f42dc860f020a225c2c5858d1726328c875516196e62bcc704515f8792457615587e6a1d7425c17e8301041643aa8adcc1116e22cd406d80e122b62e4a880cc110b422dc459a833b06d2036c0708b932202276c8adcf4b20e62f6a17bc2f706020a3a880d14316e22cd45b98af315e2295c880911ca2b32dc459a8af10676195c337866b0c9e05548ac89cd13ca0f2c1e883f305fa321a8acc65716e22cd457890ed13c644541f88c5d11ae20bc8a8c805188545368a18b71166a2dcc5798af106762ab45558a5913a244748808368a29708a48a150eb926624c44c5895f02ca43aa8a1caf316e6383461a5101912e16cc3af87ef1c1143ae17e83d0a12f256c62e8e41222a12842df507382423d3630785f68937162c24d85b69cff0cec59a8b711cfe273463889e5070a3d2c05a83ca9cff0cec627836701b62cd45b88f4b1cfe276a7a5c3851f8a425c08b4e7f93ce0f2c79083c89cbf16dc39284990ee534661f888d499e7151437f4283890633ca03cd079078201e472f90730d561af435d86b711c2346414183711cfe2d6c5b785a11e9a193c7a588a485070cec14188d507e2278c4e689e50796055432786510b42331c56d8d3485070a0c3f7865722962b6c1dd8ac301c234b41b4889713a632fc3ad87a91cc22bba68cc33b11a6234468c83f1083a195c1b889cd193231c44f2802515722af41e583c905fa) (ReplayFast.packedGroup 6 0xb240fe80af0ce2255c49c89c1131636840b24f21a26a2c245a2833b07ee1af435d91d7153e2a644e889e51a460d9c1e583c911ca02bc79051d78d6e2e843558eff0cae2eb48eac6031aa6173426e8f1e9a3f0f048088d1ea3a30dac05780e6a373006454250ff97b646e45c94d1fa3a2166c314833b07ee44d48e98d1f1b3f44d419d83f71dfe230c3388d0f0dfa239c5568aab156227444f38a4d1a16278c1e583c9043e41a456cc95723ad1bf677f865706760fdc35b86fd1a922b645a68b590c06394c6a080d3194d35266ef8d0b1a922b3256cc6bd07ee230c6878eff0ce244d419d91c71272000c01d8b1113160e140b289db13ce0f2a37eceff0dfa1adc355865706760fdc56c91d501362d6487f8e5319aa2d0406981051b3e050a8eaceff0dfa1adc35e86ab07ee230c6878671226a0cec8e38939000600ec01c8b1d131643fc0b28b050796050c4bf89e8a26b0cec1fb9134a3a718a419d83f71a3e18a419d83f71dfe230c3388d0f16e2474c8ea51d7a33627046d051d395e2474a68fca9f153227444f28d2313c643b41b383cb07922394473821f015e0bf435e8d1ea3ab239c5568aab13a2279c68589e307960f24720821f233626e46d0c07d055d2b666d08ad921fe2b028e9cb35238d4746600833b07ee0e945e691cf226b3f2c54f8a9913a2279489a51cf96aa2b54314833b07ee473c4738aad1556274475c8d5913ce0e1477f83cb037219c48cd51cf96322d5456a862906761adc8e391c917ea35645c291cd8b4218446a051cb9f9636e47de51c98d761af419d83f7238e2a7c54c89d113ca348c1b383cb0792239406a8f20a38f1aec35e833b07ee3bfc46186711a1e32144ab8c5d14da471c4728aad155627444f3919b0795471e19d83f705fa20bc1e487ff13d227445854d0f8676343a856d0ad01cd1e062168781238b2e6c1d28baca38707f416482ae822b1efc3b740b78bd6178c05b81148f0324d41e0807920221e028e0c0d306d537766428ddd18b946fe198888ea37b238c6e38825187a1ed439d88870f321f9c183833104de0b0a8ddc22506d546e635586b721fe30423c0c747085a1e048dbc3a516991e0621686290f02421c8d991b5874a2c428d9c3f7067627441b38fbd13c6087c8768d0b085e10c48da8a99154627946918a4d1ffe10bc218833b07ee19c48d951b587ee0cec4e88fbd161643b44f18d0b085e10c477f88c30ce2466c720895712b629b435d91b5079e271455988e3105a1ffa8dac9d11a163ef43388e41137246b610f82aea10f10b48a34ddd8d76126c2a28671210e1c123c0c62913d22a7c5568eff0cae45644e989cd13aa35ac6ea89811bba1e0401f803b00722c640a0814301a61bf472985eb16391e068cb8eff0ce20fdc4618fcb0c523f543c051978052009c1bf81408f03238c21686290f02371c416907d074a2f645eb86191b311e06217843112aa31744c587809fab10bc216843106761aec35b86fd12aa31746d0898b12f2321416683cf02ca458c7ea4ddd9bba46561dd8b049bbb18a48ac89d31ad6273454f8eff0ce2195c1fb88c31f962ab44f4842f0862465c8d6919511c637743c0ceff0ce20fdc4618fcb08620cec6428225059a1ff416983cf02ca02ec004800b13321cc43bc8781051d46b6217842d08620cec1fb86ab0d761adc62e91ab1bba46b28d5cbcd170a43f45fa5159953e0cec68591aa8e8f2dc43a38a9f13a22a8c5268a991a4627948ac51b1896a1dd28d7c42f08620cec1fb86bb236145661fb833b06ce10b45ed91af0ce63ef40c58b9322b21c028d7c3f713c6087c19d836721da18a48da8657235d46d659a842f08620cec1fb91b3893646c68988c5c8e8f3bfc32b8b710e8e27448d7c33b07ee0d9c0698b0b180230d42cd9199896a17523a3c33b23321d1c014802706fe342c8c6c9d5130205023a3cb350e8d3ffe8cd918c8e8f18a48d589d31ad6273455689e907ee230c3f78eff0ce2195c7e5842d078230045798bdb0b3646bc47188250e8e0b143fe8c350e6a3ffc45287e706a60d5404682c28e8f2ab4471882513d21fbc217842d086218a419d8c85127231744c58dc7187a1cec3f382ab079e05943a380bb133146be217843106760fdc35586bb18ba46b664282cd079e05546ad51ab93d23bfc3388fcb085e10c419d83f713c643b48cd821f231b255c8c683cea33346645c951a9896a17328d3c9e321da469610f8c76a347164c05a85e6a34312bc2e6519f840e098a3a3cc8512ae24e44d489c918ba29b44c58dc7105a059419087ff001208a43a3919d84c60a3a8cdc33b21da0d9c49c80af131605928ccc42d07462f6a8cacaad149226548ca8c5ca32f2ab4524898b130a25544c986bb232b15140f28704926b01e449a9191a32230ba8c9c1b50e013a2e0f28e8aa32319b477f8a9f13a20cec1fb836718960384832518f933612648c1c72522ef1f0c3b8493580f20f048089177126a30ac8c1833b07ee463c47391251559463e19d83f7037a0f2c4f4912593a244941b3518398562e94314918f16c22b8419d83f71e02460c4724f0186760fdc417883305fa30a461383c90e761ecc4f489c513a22a944f18b0b118608747808c24a31f2e945b08ae1164a18a48c4518d93820aba8c5c33b153e2a644e8899b13ca0f2c1e48209055e0164112816501b6))) (q (q (ReplayFast.packedGroup 6 0x258c62e8987149227a45788629067641143838cf306d245944ea83d11a660aac84b87e71ccf202c61a4cf39376261c19d8229043e0abc8b4916b07a2286c0b2899900161cc24b1c0a1013a026c383814512fe2922142c0e10d760cec6248af1166a464448d8c43050a3d844e88c5f22f20da2142c6bb0d7a10bc59a895f12ee038435b837b050a0fd40f18c4f12c627548b18981027d0a1645c86ab0d7a1aec2178af115e62dcc59a91910d6e30442d089e91c0a29f452488e101c20cec1e08cf312fa298c1424e0586760b141f98225193234b4327916902aa4542142c5a1166a2bc40708c85208a3d54082812902820a147028e6710e2450414385232211399e5b98af30f4240043d38c3d0e661e5c733879d0626158489b42858976386c2668871187a0a143c54f55966a2bc42fb85fd09b6138470d9141218e1fbc7aa8c3499e722e419d8d27139e32848768369043e33ca839d15d079d419600282ae956f1adc60885a10d5641cc5c94495a08a43e203cc3c100f2404424a8bc917322ef455b8bb7214e2eec32e8bc523ce2ab45558eb920c9429e24a8079078240445e48ab7176e2d245648bbd173218a48f690a7155a2aac75c8d5913ce41943388673074a2ecc1a0842d23aa39044c289b9070a414c0dc824f04a60abc1e851d587f2230c16683c8a32310c42178c5ca0cb35648329191177228ec1d28bb3068232f28c8c6031aa60e945d9842d20a6095c5e08d990f5a2cac5e150a7892a01e41e0901117922adc5db91ed0b362ef48c890a70cae1aac35b91d51771464655b8bb7177a464454f8eb923e2429a8f9c7fd155147c635586b71772335408283a5176647be1a08f62a323429c8c88c69214947b624a8bc4a3d7239c2178431118a230437f849b07f2147c64351958c3646a255bcb4915922ef41e0866d232a2eec3588589178a479c5568aab156235644fb8a4d156e2314319863105b214641fd83c500ba266c508848509fe14fc37f51e797762ef435890a6a323231446083f907f646428cacbbd178a28ec8ca8a991ab2348c6d58bb90b420e945d983410c1a35028cacbbd17322f1451d866d16922c3456488c511820fe41fd9065232a239c5568ab11ec23ae452687010dfe147c72083a517660d041c29053026e093c85a85b896972d2c00b801b003229ca8cacbbd17322f14832866d118a0fec1fc88c114762d245868ac90d7a1aec1d28bb3068246444728aad1ec23ae41c29053020e093c1298492a3232ef435b8bb90b421aec35e87ef16922c3456488252322317464287fb0fee2efc5e187bd0e6a2c3e58788a4a3232094419882f17822f0c39d87b31b4941961dd8b7e947710b48524781a0a62eca24ac0790f0228ec5d883f720823bfc19d8495232230145518a4d153e3ae44e88c2f06ce2c2c61c8c4b232a41941d28bdf21760e128ebc4fb0c6147162b28856892b2ec48c88c0520823bfc5518a4d153e37644e88c23185e0cec1e0901121da2c2c61c8c4b232a0eec5cb91cb074a2f7c214842b16f22cf457c86ff208a311c3de8d53092a30528cad0550f86354a892cd591dfd3ec63368fb094771e0403c83c1202228ec5d28ba322ea448621691c494771e0419d807907ee0f048089195182e28ec89089cd13ae27946918aa50796239c3158efea24328ec615912517f20cec1fb83c12022278c87683671616087410f80d3184a475c54c8d2311ca239c8908d5320a9475e60b8b6115c22c9419d83f70782404455b8eff0fde149432b866912a6394c82a8c0911ce163c5568aab1336279c39283cb0ede05843d689310e5a309a892cc1706760fdc3318eff224a2a7a8e3c7331b7d46ce4f391d6a32b1e041e080792022465489a917515ba2c845ae8c1f236627344eb8d23154a471c47351b3a2ea2d745908add226a0cec1fb83c113c643b410f83bb171247244738aab1ab2279c55b8eff07960f242928ad8a32b10b48f3919513ae2a9477f865d20e946568f3842f085a10c419d83f71a16278c8768367043e46cc32e86b11dfe2a6455189ed1a4629348ca91cb01aa1ac483491b523c1465677f8aa3149a2a64691919523d341a424d870120bb256c0c5905ca36710b45908b5d17a245641d591b31711479e217842d08620cec1fb8c1f0cba3bfc54f8a99154627444f68d23149a342c4f190ed06ce087c59a8b7123b647968e580d523c1478e2cc85d2a3c31ac424d86ff18ba321449685150b2a18c28edd09b17b545d632e86b11dfe378c4734afd89fe284402e8afd001d24d68ba8c00837306e405a81648f0324d43c08c050b362ec419d807907ee312c8ed8a9f13a20d9c5858c3901a6301430c91df896a174a8edcc051762166c62583f71dfe476c4e98cbf180a186432b85cd093246a47598c391dae31028eec7270f4a1d728edc65706760d9c0698b5ea3b306ec8cd51d7815e0f3c780c2fb055d1e0649a8629078201e48088781174a28ec4aecb6115c22c9419d83f71856368454f8a9913a227946918367079623944738d87030a02bc78081bd12b9368619d83f71dfe230c2928d0f0cf206240c983cb1a3f0d9c4e889e8947710b45e983a5185519e633c893914751e0649a862900f20f0480887811a3e2e7c2cd8da09e4300645204da1958a2d1419d83f7226a3c844738aad155627446ac89e713c60d9c77f83cb0792) (ReplayFast.packedGroup 6 0x246c1268c3d067622e455689d11c0a43b46218827160e16643d3813516e22bc45588a4d155627dc75a8a590c0233cc32b90470dfe095453c894e960f310c3d38b71166a2bc45578c9d155a37645558c110b1e179c5098109021a1cbc3968d1b12560c6c720856f10e109366218bad155a2dcc09a8051183e3ae445c833b0eee2c1c1268d091b0639260828f6317b5360e5798d09099a31cc30081d7024e1bcc2ac8567209640143d78a85205239a2126cc43155a27448768e05166a2bc46ec89b315560cec608858f0bce284c2f18109021a120c68d8081063641fc10f824d051d346e621813516e22cd45788ab1149a2ab44e89047208a196c3828e41026e39244954b078f42400439984b52199050e624859b00b22ab44e8833b0d122eb40a18b07172533ce2e691a90932346c61a4b078c3617448d480d31e8230d2521cab1149a2ab44e8833b07ea39fc7518366828701e402c8bad156229345578c9d155a3ae44e88a59155622e419d891b160e050c5ed842d215e0e1461e867d820a34220a1cc43175a166c3448a270c52279c0a18c3d0f4e209c33e414398862eb409a859b0d12289c31489e70782290c0a1867d988643b4702813516e22cd45b98af10b5a22e419d867d19e5050e5b9859b0d12289c7338142960f01e402c85ad0c522eb448d8aad13a243b470281350b361a245138ab1149a2abc64e8aab13ce3ae452c833b182219f46c18c3d160e2f6c7aac42d1979360e62190ed16e22cd45b98af111720cec3d3882719e733cc8a087ef11b20fc469a83cb0a26466a583cb730b361a24513814307822c1a33ecc43026a2dc4578807d03c2411c382856f0cf92c1e5b9859b0d12289c39d8b07114a212c1aa83530dea2a140e98d829ccf2dcc2cd8689144e20945834cf396e22dcc57885ad085e411c33e85130a42149469a905f1cce2362521cbad0f42400439984b5114a38443b6835321dd016602c8c2a82871a242cd864d21fe141c3ea8f548233050c06a81188727056c31942838906130a02cc05911720f045218c492072426c1e088b92072238c03c891b1886209c61e873b16e62bcc5d68825026a429c87f8c1f05061664452835506a60e4c58d428398862dc419d8c110b1e44241418cf321d9442619d8cf31c090a0e608858f026a22e44738b3516e2238c621882d2322209c578842f0862321432d904714923764141899aa1ff1cec2cd8689114a19341aa83530a1e2c6a853c73b160e1bb42cc88a506aa0d4c8538b1a960f1cec2cd8689114a0d541a98b1b0a1e1fb457b86530586386c1388b27160d1d2639d8748a1f3074c329439389a617f41c9879ea14f40cc26986f303ae26fa82dc3531fab1d0c4524fb984e21e7a7a5c4830bc5386e0cd80c101f5290e02c88b900f21aac35b8bad1892304452188e51236310c4138c731879340e0cd85d494871aac3588c1f0d12356c0aa86b718222dc459a86bb0d7a22e421688e1232243fc48d8c431c36290c19d83f3063a43b44e989cd193a27948ad886a9487386c344859b16e22cd45b98af315e23d2c4e989d5193a260468180dd03c604fc0828a429a0732148a085131a053d5669a88d89c37386c3008f1e9e970cec1e08f0f8c02166c3448a270ba2356c069819b018205f41b3808507e231bc46c4e7f867639fa72ad1ad079d340e69a8e5480b301646154a758cae26323a4c7af1b49016603c80591c0e1d2460088b911ce41dc60f474998021d2432c8c1e8e9322e4473842f0862238c19d8c49183e2cd45b8891b188620b48c882859416162482d8a49148e3d844cd89f70b6e18c423e8f0e80b301e402c8285175a340c3a48c00931b202c46c47499172239c217843111c64074314833b0cde03846248af1166a2dc448d8c43105a209c62e895f010630f44c39115135629d439d83f3044a0c7487689d3139a27546b589e51a661d241e7898d02ca216c004919c8e932cd4578882505560ab43f3916910161d2461a4e7f87ea3ee2681c8b9203a476a679c8b911c6209c4738431139a37544cc82838506178a142cbad050a30045b886b70d761af435586570c5222e419d8c4915e22cd460885a10c9e055467988e51236310c4178c5d222a0fcc68190ec99e72cd4578866b0cde1bec35d88b911c2464488a891b07e643b462189d3139a275418e8c9d13ca26047ea886e850b30043148ab716e21adc35d86bd117231245788b3517b610b46348e7f07e6445448d8c5d105e310a02cc8b900f20f0402c9039175a0a1460086bb0d7a0cec070896318922bc459a8bdb085a33cc634428598022dc435b86bb0d7a18a445c833b18922bc459a8bdb085a31a473f83f507e6246c621882f12b641144c981e50e0e29247b08eb919423d2a02cc62900f2426c1428bad180222e4473842f0862238c19d80e112c631245788b351236310c4169191130e3d541f9822521da34b44e6858d22d2279415683cf00b205927aacb3515e203844b18135208e29247b089d122d6392610f8368850b2eb41428c009c0b0cec1fa8e48850b1aec35e88b9067603844b1828511ca31245788b3519e7246c621882f19e63d844e88ca121da313c1b4821f092533ce45c86ab01c2258c5788af316e62cd44f486b71822168435e86bb18ba3814412833b104e30f439d8cf303020fd4637915e99e730f439d8b3501c2)) (q (ReplayFast.packedGroup 6 0x47242169074822f1adc35e86b107ee22e419d859b19ca421c8a386fd226a2a7c54c89d11d7227941b38385079602bc08b8975037140a618e87f910d53d8e014802b06d533962cd86bd0d6224841fb88b90676472c7b190290dfa2a7c54c89d113ca0d9c67190ed07960f2406a821f02ca262c6728d2311ca20bc1575045a322430c6ce831d0ff2274c64e886ea05310b445c833b239604d42cd86b70d621aac1fb88ab074a39bc5888b4d169e2f3c4ca86570d0e1a2c77f8071153e2a6416289d113ca0d9c6718fff843e46ba7b1c8b90676472c3588b3115da2db48e48ab7885a0e945ec47cb850a016403c8ab70f96367a7a5cdd90bd93886050809d0e05367e45c9147077610b48ba8b8894870eec5c847cb92420fdc45c833b2396367c3e58aad155627446ec8d5906ce342c77f80d301aa195c338865d1ca62c845ae8e21234e16447a5899a8f9722e4473901d11c620b48da842f086222e419d91cb0f9625fc4e8919721da3cec521865d1e833bfc76f86fe94872d7452147cb953e1f2c751c65d1dfd367e45c833b23960fdc5988aed16da307432e91751dfe10c42178a9f15322a8c4e889ed1a4629341b38ce321da035410f91e0956f016414286290b362adc7518aab1ab2367a79dc0a12089367e45c9147085a367a78dc95704523c3e53687fe9d4722e480e9146816f12ec05b4ab78b3618a402c828507ee22e419d91cb156e2ab45558ab113a235644f38a4d19c6342c8768eff1b3e087c3388431085e41a47ff4ab780b20a1403c89210c5222e4471901d11ce0e945ec8acd169a2c444168a4313a21f2a521cce3043e43b41fb833b06ce10bc21888b9239646448228d9d226219c487389ea8f9710bc21888b90676472c1fb8a49153e41a477f88c312b6456433887f913aa39044c09196850b016403c8285122e2eba3a3c4bb1e750a1602c8079156e245c6018921188a1d1c61086b10f9619643588921188a2dd459c82848e8f24846228a43155a3ad43e586ab0d6e304c2d08921188a18342f984bb099a30fc3d388270f16095c3a347cb8f9644a2703c4bb129f161c2f147cb9562293455689d11ec22bd45ba8b3911720cec0708e0506d2087411487cb186e12644a791831335290e70386b71826248462288b9148623944128827187e1cec745c7b91b490a1645c833b11ce238c218842f20ee20b41428c5c9ccf18346334e4993da2912703c8b9203a1d1a6cece0521da32126c1c4f70eda13cc2998d4d8aae160a55bc05900f22adc6a68d83155a3ae4894833b074a2f741c28383020a043c12b8c131a1230fa6c1c8b91b56304c47386ab11ca360c4908c449b07209c88c4d4d80b2245c03c4d1ba042194a583c33b07e646ea55bc0791486016253ac6192351290e2168746932b394c70d8d5a926b43e43264747874a245c5ee40598e8e0162400c8030ed91d1e6158bad07ee22e419d8747100230043368eff1532279469183c911ca24d4473474796e22cd45788c2b175a0fdc45c833b0e8e307c82786b122ea3bfc218842f153e2a6455189d113da348c5268ce306ce43b410f91e523d124d617e90e8900322e449a47478b5a22e43a391350b5a22e43a391d280b3016461544c38ee62aec3f5414395761dba02cc14300b230045b88b3515e231245d68ab1149a2aac4fb8aad13a23d8445c833b189e130c7038c1f0b12196488d8a130c6218cc39284f902c2057c6ce8c3510161fac55d8f1b0ee5130e03c805902860cec5d68c4918022ab44e890ed189e246c62184c30d7a1aec4008b71166a2bc44ca8ab717b5265635d86bd13a2313c8768eb91ec20cec2168383049e094c62e91151942124a400cb71166a2bc45578c9d155a3ad44e88f6101c220041b48c3d043a08a410f87cb0f4e209c61a916b0932450462e87ef04aa1dcc392878689872eb445c8c011236310c55689d1189e0cec2618c3d215e2f6c84d8b71166a2bc45588a4d155a27447b080e106ce0da41f882290f9630d44a78a7518bd253e88885af0ade1bfa261cbad18022ab44e88c4f067620046008bad17261ddc45c8aad13a2313c8768b71166a2bc475c8aab0676253c6088587223a130a4a7c5a11485130e5568dd91556161c2f190831426445424184c290032dc459a8af1155a27447b080e106d208741148c350e661f2c24c911e8f9716fc2dd866b222109362d483551149050e02c8aad13a20cec1e081430d561ac435b8c49183e3c3c608414380b22abc64e8aad13a222e419d807902862eb46248af316e6307c1268b93132a30f48578bdb1236310c3e587a7104e0b141f98225063a3a741b5886b01a61fd461a861b1bd91f2e5c98b71166a2bc46248aaf193a2aac4fb89e7155a3ad445c8c430f4e209c4a78a1307261f2c393872f0e5a195c32d8c351c82255c4c6892b14da20041f88161228210c41e5494f912e163c3c28c11097635323e5cab1149a2aac4fb8aad1172284c1c98633129e1cbc396816102be1f2c381499580f2246c1268b93175a2ab475c833b18862654608859914870b1c0908e48932b265460f43938cbe0e4a4cac8b915560cec2c78a130eee2dc45788aad1bb2178c2418aad1bb2163c2f185e7156229344e890ed148629e432d8c850987265450184c3156229345568dd900fe3a2a53cc7010dfe06cc0f2856f2109093660f8bad00f2) (ReplayFast.packedGroup 6 0x31223c0c07921d224848748ce517922ef45cc8bc30f021aac35886b717762ee42d08a3a9e5720bc18d8f2aa1fb43e48528e410ce21fdc46050a58ce60fec4624a3b917218342f984bb099a2f043d38827147623945568eb50f16095c852478199ca43a45e48781173143e61fc8ce78ff2230a3c0c8b91476239c5568eb9074a2ecc6738bc104ae1e02673c34107761e041c28b7f049604140878ce7177143be6ec8f61227a04dc7364ed19b5e1fc47688cd88f030e943c050bb9ec237645268e6d217644f253bca7710693cae79588e4a1d333945e250e784ae414a866c72f04a21e1a853c31d0fea089c147919f0eb5426639d880b0f5e050c3f350958c9e386c2ea50778f5e471a672c07900b2339483b50859dbe1c0a672cbb11896339461c8b23213133966258ce513ae2a9477f8657185e19b460290411d17166c53a4ce5989630bc8428c050cda3bfc5518a4d153e0cec1fb8bb11c72313c671821d078240445bc8b3d15f2339484a8e8b2133248462350959ec20cec8c785b699cb2ec43368eff153e313c87683f706762a8c5268eb91c7224846728c46a10f293438150859896338c10e83f706760d9c0698dfd8c321f0c25a8dfd0ee141de02c8079189a245c83b507f929a254a83bc0591895411e37f81b70e0d41162b7852310d13a2e10f9111216a15bc4c98707036e0792710c5890b6d33965cb8b7915f229e438086ff0ade24e44cb81e5036a0e141d18bde92bb166430085cc822f18042e8405980f20164490811700f2016448b8c2d174a2d845708b25117230a4672895d17f238844738d8711ca20bc89183f7067638e44e689d713ca2a941e58eff037a198c8c34e2197f20fdc5b08ae106762ab455589d11ab2279c77f88c307960f248ea86630cea19dc3f787f11272255c6128e079316270439a8ad9043a0dac06d85b102ca266c03e8d9f84120aba4aecd9f0f9616b41fb88b90676257431490550c06347c77f8d591a82423a68fc33b0cae18ac72983cb01a6347a6cfc5ad07ee2d845708b2511720cec4738aad155627446ac89e71dfe230c8ea83cb07921fbc3fb87f1031219e46128e4102c218b439a899b041224ac3968c270f5a1dbc10e8ce299cb016408b842d211d2c1e19d83f71c7210b433a867721862c1c06d9099227925d64ab89c107ee0cec4ba44958fee21a2156c42f086222e467242859b0e239410f81bd05fa33ba08bc05911720cec03c8285117a0fdc08b8b4516120ab45cf866d1dfe2a7c54c8f6113a237644f28d23092a45d41e583c911ce36ac6c388e5037a0bf43558ba118ba261c5d185a102aa2e7c32786550a561aa40c08ca102c9125645c833b085a2e6c4908bab092a1aac35886b717462e8487e8e3916f912564718825104e2ea439d8e8b0f722e847038796855b045c142805900f20ab424a8921175525462948652892b22e48ba8ba30b362c245628b45067612544738dab1b0e239435586bd174220bc41386031e3e33544af8ba909a604144d5873b114a032452081f906a609845cd838b12a2258e6ac89da892b2e8c2cd8ac5168a0fdc19d8aad155627446ac89e71dfe3f2c46183cb0792475432b86710fde1fc40aa82ab12a624e44ab8ba71346262c4e087350fce356c3298561092a059400480af045a0daa24ac1af00fa1bd41578e5303fa4702156c059022e10b484a4117850a016403c8117055a248445c917507ee0cec4b18d9f0d561af435d86b71c4219b477f8a9f1532356475c8d2311ca411c8228b5d16822d648e68494a08f00ec01e8b21160a2c741c590fd1621411619d8a9913ca0f2417e83cb153e27447b1808312aa31744e0898b231616348b48165043e4612710c9631b3e1adc35588b922ea2fdc83b9135239d367e1fb88b90676239c5568aab156227446ac89e7149a3d8c77f8fcb11860f2c8ea8d9f0ce219b43f7895317fe25c43f88bfb0e6a2b6410e91d095b31f0c3b74963917245d41fb833b15b2239c822896295bb36e477f496392c622e419d91cb22ea2b5458c91c895b3258c19d91cb07ee2ab455589d11ab2279c7b18ce321da3bfc1e583c9043e19c456c42ad885a248456e86ab0d621adc710904720ee12541568b21160a2c4487e8b1c892b2d745a08b4d21fa2d62156c42d0d561ac435b908506760fdc77f8a9f13a23d8c54c89e51ec21aec2178431117246444af898720fe036c0718165079e125415691691262266c23e85b6892b0cec77f83f70862038c35d842f12aa265c54f89d11ec62a8c5268494a10b2f645c88c1d21fa303a83fcf6322fd41de8d58bf6a08f19b48d58fb09c430fdc19d89631c422c64822c66d1fff038477f8e559b720d9a4b1cb550cda03844b14e2191720cec8e586b107ee388477f8a9f153227444f28ce306ce43b47ff4e2191720cec8e588e10d7619c433686fb15aa41145ff4add885a2b748a34d9f96aa19b47104ce5a262464256ec42f08620fdc45c833b23962b7454f8a99154627444f289ed1a4629347b18ce306ce43b4471821f01c203545aa8b1917fe20b48c890c32262199c8f04add91720cec8e5842f07ee3bfc46186710cda197456a8b5516322ffc3fc90c312ae20b44e088e3155a2aac4e889e712eb338c8ec8e548f9716642cd90548dfb16442f1411780b20a1403c87cb022e367c3588b5d16422b7445c833b2396))))) (q (q (q (q (ReplayFast.packedGroup 6 0x426a27dc92f07ee22e419d87810df21cc462184fb219d25be3108b9289f725bc30983f70676300427d8e391822182c5c94f0f92ae3c3a398c92f07ee22e419d87810df2310c39890b3219f239c5568aab13a235644f38eff118643e41e483cb0fde1fdc0c4833b07ee3d8c45c83c119c6087410f8b711ff632147208735142e26e43b782af0f424462859c42f07ee22e419d896f1a160d9c87680d321662aac6ac89e71dfe230c5b88c110cae39fc3fb89750cc6320460050b39172238c413882507823fec6088749187941ce4d58039219d1cc63c0892f0e62310a80fc8b91dfe43e4795c6770cea430a4f5c6670cd2430a398c3f711720cec4b78d0b06ce43b439884fb11ce2ab45558dd91ab2279c77f83cb16e2300433b86750b62198c72085e7130a06e227dcb3513d6163c5b884fb1556356477f8e098cc6300227dc8b911c620b4671821f21da0cec1fb83671a1646446008c4f01b6198c861892d1dfe13ec583ca9913da18c24f5c42f21da0cec68588b913d62aac6ac89e71dfe2dc4600867715bf19d44ba49eb966a2dc445c88e3105a10bc2188ce3043e43b419d83f706ce342c8c889eb145230046278b0722623bfc51dc9c5154927ae19d83f706ce35644f38eff1cfe44c24b7c3f711720cec1e089cd13ae27946918aa511ce238c77f88c321f2209441687ef0fee2bc459a8b711ff61cd4861818920e51cc61fb88b906760f04685836701a6422439888e7155a2aac6ac89e71dfe230c1e483cb166a2dc47fd8c1f0cae39fc33387ef0556058431685d10bae469c4cd889f0b3a12dc39687eb0fce30f442585108e630cec1fb836701a60f043988aab1ab23bfc7fd86571bd91cc62178ce3043e43b419d83f706ce16b459188b911c6209c4168a3b183e163c3988b71166a4642398c96f13760abc56f83cf13d227ac4cd89c30e62121431c4adf82c2056c0734a3b9172238c416842f0862338c10f90ed06760fdc1b38d0b1f7a035460f858f14762a644f68b3516e2257c86189310cce475a51dc33b1f7a20b441383f721da342c59188b91dfe230c33387ef14762ca45b290c2947743b421784310676342c83b9104925f1e0451d892f15be2eba6f7cd33133935060fa871c95bf24548ae492f94761e0480f892315be311430f8e09186e08a43d48f2b182630dc57a8b7516721aac45c833b074a355c1dd8bdd172a10b46f7836913a627344e78cbf18e2348c6a08385217e361c2c285990382041c62e892f180537be06980e1180616646f78f1e9e571b0461086c70d92248c30f8e09186e2bd45ba8b390d5622e419d83a517ba10b479589cd18e2348c1c290bf22e93cae3d4822915ea2dd459c88b906760da406990891806161c0709159172a31740fa915b1e5542262cd867f0ba1382645c83a51a022f7461f842d21112b7e8af861f067645a456f8aad13a245e256fc33b12460e9445c9169216610b46a48e0904fe42fc6c3916504521ea456f86c522f2274c4e68cbf1ad631c44319135070a31748918e2303621624083892ea2f3248c13f916504520da489189891c452b7e8b2822906761be456f89d3139a35ac6388863226a0e140e0896592ca1b2a859c27f159e448a704c27f0d560cec3608e09085a35248bc8aad13a22b7e8b28adf045242ca8bcc42d0d821b1c36488b9067642fc8b282290f522b7c1f889e313a627346b58c7110c644d41c2917598ba1774088914d13312b7e89188d50d062b7a8b2cae72245382613f8acf17a21a0c70488d50e3214cc69a515f9246457a80fca3b0f02459430f892311720e945ee90af203d45a6491897710160dc446851659246187c759827f074a448c45c8aeb215e2b3a8b1c923221f187c887515f96de2bbc8914a3b94762ebc3c0891d22bb2b1c5a39123a1461a64891515b8ad61c828acc229067643b46278369190a036c884914d22a332fc4c85135807200f4594822905214476050809f10e142fe45c842f1ac720bc472481f903e358a54bc86304522d924bbca970e6a447205bc977016d09fe13f90be9c4700c401a8ad70d26175a13fc0a5015209fc3914c818b32174251dca3b0f0232043558af316e6312489a8e23182144d65b98af30d82283c60f4e238c0e388c891d0a31f8e1074747511d806600d488f50bf814a02a439050a79c46004456f86830b42448c32781ed02f940e614a829105e60c82640ca3b1886312445c833b0f020f048538af316e62e4c0fa862120722ab45558a5913a2447460890bf1802448c60f85891902266a891c6830d9a1c7288ec781067622e485f8c010b0e2dcc5798a57139e284c640ca971901446e02e8a1899032dc459a8af1186a400411487290e5644246405119810215c4795511186760fd48c24c81867643b4627836919023902884c4a10fe6417a81cc3a320712a5e67f841f152d429e45c833b214e442447350a791720cec85388e322132ab44e890bf1802038471c836907e208a467f8c34a14f10b4217843116e22cd457888b906762094413882d217e30f48c8895f18021cec84c89bb1356038461a900104520da44e989cd197e35ac4f290a722123044266879f04960a3c42f905f0eb61284395914d21860abc0ac83f5079d44266ea8587227a04244974a3b94761e02142c3cb050a0f2287fc61321d319fc2cd91a898cf181c6334a3b923a) (ReplayFast.packedGroup 6 0x2eac8908b09168a0fdc45c833b04122eb413188e7217e23946c38825104e2ea4142873b07ee22e446187ef0fe22e9c3f387ad0285098e5628b4507ee0cec5568aab13a235644f38eff118643e41e483cb0cc619d433b87ef0fe224e44ab8e07174d08265848ac5168a0fdc45c833b0df22e7c5d68209050e2aac85f88e51b0e20944138ba904c60a1654f8a9913a227941e483cb037a020c4e091c319c5098e39d8b09158a2d141fb88b911862acc3f787f117462e9c2cd87ad161d08265628b4507ee22e419d88e7155a2aac4e88d5913ce3bfc46190f907920f2c0c487f70fe219e44ab862d134a266c104822d19c508061b59181079d064e100822c823324bc3c082ad04c60a1408c861f03250a1e1fb88b9067635644f38eff118643e455983cb0fee062433c4193850e064c14583f711720cec249828903260a2c36589cd0aa51b2e77f8677117243e433a895713820fdc331833b13ca348c79583c9217e41922a9c1931dfe19dc45c90f9051619d449c8a3f07ee198c249833b0df238e41b385b10aa6466c79886cb079600fc01d89e91bb217a22a9c8b9037a07041e589e91d720e148a34493917201fc03d80810d8646220c9c28b050e064a145c33b074a3522143cb2311722d941438b6912463402143c7a7104e3bcc88e419387ee22e419d86f903260a1c144ca9f1532274475c89e51a46338c87683c9079642fc10f81bd055e2704041803b070a46d2143c3f711723bfc6d086c115662c6468f8b1c832722e43618d871bc6368208cc61f0231063e07081408233098c142811911c210bc21683f711720cec5918d11236a46dc0c78a9f15422a644e88c9d13ca348c6278ce306ce43b410f80db03260a1c14487f721861b0c4ba42879ec210bc21888b90a8a124a0c9c9d121da313c3318ade831f10b48db91b51a221aac77f901f0cae198c36389231a82248c38e81ed20ea0e945e78bd51a2e168439a8e291149046613188e1085e10b4218828507ee22e419d86f91a2246d48db907d031e2a7c4e88ce306ce034c84490750d861b048c8895b12aa264c4bc91471b3a3ef43fb81e7032625fc08c419385160a1c7b8418f885a41f48db91b51a2210bc35583f711720cec37c8eff118643e432b87f70aa6060473f8193031e06244e689d513ca26041e787310d8e46444dd82af041226642ee813f228d1cc6216907b1ca6335405f83bb01f5154e33c86c321850a161318ab716da2bb4598855307ee22e419d828507ee22e419d8eff118619d433b8d0f12ae321453687ff161627344f28d2307920f2c4728d87037a0bf462e455396da2cc41fb88b906761be42a98285953e2a644e889e51a46338c87682848aa72ffc5b68aed07ee22e477f8da10d82347c60742638c3e098a27ec029004e377c685918d158113ee4c18a3084c70fdc45c833b09f6098c4738aad15562abc4e88d5913ce32747b18eff118643e41e483cb0fee1fc40c484fd117201cc03a8077236e2d9449190af1a02441227ec9d106760fdc671821f03123d8c37c8957190a270450b82af010220bc18d8d550f4215c4438426384c613ea241c72d1335098e217842d08620fdc45c833b236a34448db8263153e2a644e889e513da348c671836721da238c10f882d18ba26ec15783cf030a02bc6429131125a199c46d91d684c722e41fb88c30fee3bfc32b90f9085a34448da842f06761cc4861893912a6255c4168973135627044718aad15562abc4d989d11bb2279c671836712ea087c06991b30cc624c4073859509fa266c241872d0aa6098c4328867052604e42f4907d1ca641ea398c42f085a10c445c833b1cfe06244e989cd1ad6279469183cf11c6209c416885f10b61cc415789c1137a41cc0414731843e080c14744fb87ee22e419d8aed16da2adc4738aad155635644f38eff118647541e581890a4a255c53689d116161ffa156c92f0f0213ec621873121660ab45b88b3515e20fdc19d86c11566304454f860b0bfe27445c98e39180142ce1568b71166a2bc48598a991e5633ba859c2ad16e22cd457883f711720cec37c8eff1b4219dc33a8f2b139a38e47988b930d92182c60842ad855a1b047fd42ad96e22cd41fb833b21662a7c54c89d113ca338c1b390ed043e184c6008e39189e2e4c3058c110d8e0ab2859cb71166a2bc4677901f0d8e3fee3038c1099df184c60047318e62310c5b88b3515e20fdc45c833b1ff61b0c3628ab3153e2a644e889e51a46338c87683c9217e087c6774ab38d8a1b0c1fb88b906763bfc87c862b0cce19a41e58c85138a317455990be9ff7310c5b88b3515e20fdc19d8c1f1ff62a7c54c89d11e560d9c60080d321113fee6218b71166a2bc41fb88b906761be477f88c31b421fdc33b8f2b139a38e45c98f31037a07041e589e907463ae48754f3187ee22e419d918923363cc485f4f2b87ee22e419d89e51a460f2c85f8d87037a461a4f5c7f110d11cc66218b71166a2bc41fb88b906760f047fd8731139a275c4f28aa51dfe230c87c87f71e56307c36189ea9e57195c2168bdb085e2dc459a8af315e21aac45c90b30cee3cac72086c7137230442d08d170be619343278127091a055402183cf03f20aba859d0e918011cc62168bdb07ee0cec1b380d321661b0460887310b32477a859c33b06ce034c2168bdb183e4224398cc011c72)) (q (ReplayFast.packedGroup 6 0x43ac5448a27114639bc4a08913115622a46a6c035005e01a4525c4f31a9a13da4a0cae315ae161c03480650d42448432b83371142005400980110776294c4a088ad1d0a2b9c52583b114e60d6c69683a90452290288cc587066e00540098011142626745148d331d0234c454583491595292e00a801300220d2c1a88a7319662b3a4a0cae315ae161c89088a31142019401a802f002a004c0348011115e1e8484d8ae70f921ee40118a51104e1c9c79f84bb09de15ac2c185550dfe024c2ac8a4b193a1954434817d07b6250284dc0330e8a455c56c507b95b62b8c0088013002a43ac5449121144e195c84d834b06a229cc567911920f62b5a8acc62502a544664518e6ea1370044009801521d62a24513911911460194034909b0dce456284dc0150022004c8758a89223223fc8ad88f70ace426a8adcadb0022004c00a90eb1512446447f8ae322420cdc21381d922b6025c22b8acf1ffa0ed455f8a52a2b723cc45080132065456673786a0a2a323fc47c8e4f062a1154898c84f012d448635586b715f6446647f88f90882111c1d88ffca1d7289c451806500d222f43548e6f8c3239ba7b5c4411ed5289e1d28a26a1d31fc4011507d894241ce24f8c76944f2b3c4518a2715ae0044009801520e62a24571866d15b6228455c8035006641f4485892115f6008c45890e911821fbc3f8877315cd43a635b88b10cda161c54f8a9915463d846ec8d23149a39b47408eab18f620bc8f450cf87622b2a859c999153141f657188a3144e2b5c0088013002a41cc83e8a88a15f0eec6598a52a137214404b507d959e19b456d8015002600441d88a7306b641f457d844111f21aac83d507d95b61adc567866d20f706c4659c587196541ce1d28917206941962af8652a06b2354818c0130022106c205835aa03f214447b4ffb9146180c7374abf957e00540098011021e0e144f0899f1d0244f42c78a8d1af228d27e6c84915d532062ff8c809f2f203c40680709ec7095c3968387022224c279ec5e91e7a1e227aec7c909ed123e247855709ad3cc625e84bf18c13cae210842300e1336e46988d10842108c66d4de991a623443b781ab1bd13bce7ab889c9da335e434488d511a2104c20a853700e1381e2c490d89bf7200c4424ddf8b0e038469485ba9b83160427a4da1890e135a6cec6b52085352653187869a83067c1f64d1f870a329e65389da9a230fa417083ee9a1f0ce43d187271d4a095c52a8cdd18e21e1c1c38383037e10e2683c1c70e3508fe11f876e8aa71c9444f85530eb133ce45280c306ae011a677ca5714f531d652c89d10eb62c3e44c836495bf145c2514ac5a2a21d6255bc8b519122f9a559cb630032005c5434a6d8e560cf44cd4a67844631d2530c73b1bf528fe1fe87fd118525e6395833d14250df645887f10e4e1e8c4138a3f11c60df43c28a671eba298c75a802d0a42295c6ac8a7d19b2230c88e8869032a0b5402e85450df628642b8437d904e22c451f88e512f2238c3d187270fe200fc2a68a6114fa29ec52c8eb51ab233643ac8dc11b5e230446184770a42065416a886514da280c26085db06f929b629081fb13f624b4251858d06fb266c5b8837d06be2d341cf8b4890cb00fc4324a619162209c51f88e30a9a00fc472897903861e8c39387f1223a21a44ad893b142a281c5308759197e2a84460851d0df615c2530c54d08ee146c26086b70ae128fe41387a30e4e22c43f88aad15562abc52c8eb51ab2327466c87591b8236bc76888c11186447443582d50a420bcc0ca8c8290cb32144324979904e1e8c3f882ff05ea36bc530886a92eb31c44cc838507061cb4083810b18c525be1fb866306ce34ac2dc492f92223f3248cc1cf025521962a681c318b9217e1c282ff070d11f606a833f06cd0a2e4509030850f12c44ae4209850e050c3c08925041211f44b78c3507ee22e419d8cef1616275c145447d88fa25ba365c0190036010a23ec3f711720cec23e8cee841310b45ed909b04120a1c0a1878110ca217a104c42d23b6050c3c08287124a09fc1fb833b026a01441048e3913ae2a94365420982861e04492827f026a01441048c0090cf1b0c6e346cb87ee050c45c86cb0f010a2e552858111861fbc145447d81c238e44e689d513ae34cc5528eff118619d43f78d23124a2dc459a87451172160430387bf182222142c388250b762664471847d094a1b1c4fd919090cb0fdc21688b906760f0471c8af1166a2dc45ed8c35139a275c4928d23154a160477f88c30cae19d433b87ef0ffa1c6486186ab23791b2e77f88c30cae1b2a42fc7810286249413f8287026a0144600885f10ca195c54f8efe90cb27445858c3490bf1604492827f07ee22e442d87190e461aac0f981ed10be274c4e689d7197e348c55288e3118620943f7888511161e843da8331187a01c467990070b321674811485f90b60fdc19d836701a642242e8889f0b321bdc2b3855f2069216e01880350bad1b2e3f786ca8e630cc412146cb924a09fc2c087bf09ea1c8c44788851f2e15940f6832d06620064121428782861e0424982868aa712642e644938c3e0ab648f8d8c851738e44e6828b0b0e3fea145c9990e4e38b461e87b511090a263608c0a850f050c3c08c4912322dcc5799122850b162431942638662222a104c5811a0d050e3c0892f0232) (ReplayFast.packedGroup 6 0x2b3c0128ae700ce2bec01a802f0df219b41c08a8f0f8618343ba84f7115e220c6a643818d6e32ca0d8c3bb15e500960098011002a2bcc1d88a73159e0ce40128a5f13ae0ee452082291311009657981b1159e004c008801500f22bcc1d88a7300ce2bec4708aeb077229043dc80250fde1fc457788370e7645a43f34025867203841148369139a31c471189d1153e27544c08d2311622af455c80251a2e28fc56388c104a60ffc3368675127232144cb8c5d03ce0e046c34d17802a004c00889cd13a231c454f838711820414087866d0cc62a3c5718a350c12345a563ce5511852386563837d15de1c9c07088b1067200d4017822904ae1e947528ce106d21ff43fd84bb13a627344ea89d10f92323c6388999149a13cc3c3838322a2161c70b883111c145a615f8837214f09cc3cc41c1886a0e140e088e69f9b1fec82f852111813a9e057816299cf0ff46734e23886a042c1c24d1f92363a9a653c03500621a24569c59b0ba927c635888b711ce2506319842702aa0fa2201c403127227c203cc079002a004c0088a84812f1c9c52e40798026004400a80971512461448b8acf00ce2bec4a08ad3077201e2561c62515852afe3068a8e9283004c0088015230a29cc48b8ad3117210b41a082ad1282347c3048623157e2b6c5298a35021e0384732838507e2329a68fc013002200548c28a73055a245c1dd8a5301c22b2c4ce89991a6627341b383f122fa2352565c91722d22b9c3938eb315d52afe569842d0682005400980110c12188c56d8a530d822afa4a0c2ad122e005400980110b0e16245478a350c121b3485342ad802a004c0088a8d0c2a388a04bcad300ce2b3c4a082ad012e2b2a672c67511810ab600a801300222a141fb8afb085a0d0400a801300220ab430486150c462b6c56b8a53154f043c0708d1e855b0d7457d8015002600441dc8a41055a04624a0c06715a600540098011012e29cc67283b915e5025e00a801300220ec45424067959e0dbc0338031002a004c00880331f9a46244a08a89233e1104224844b0586025c5538acb08ba0de2553c011002a004c3728a350dd22b6c2c786db1666157c56988b506820fdc81987e90e4a1fbc4cd8aa6a33f004400980151f9a466c542519d9eae0e1a8cdc90b11ed25065678fcd2312004400a801312822a128c9c10f1e323a024a0c013002200548c28a730672250456d89050d5623dc2138441157e06c24a0c905128146267e6918892df16244b7518f88ca1c728c4d18911e9460e35c9192a263044c2f34fcd959e44c48c18015002600447e68a84880324e44f88400a31b1b9c47c518b8896244436e88f8a1fb22d487e4fcd889600540098011121623e435586eb03ae073456d918b14a63a045188f57021e00540098011076229cc19c8387158e095c7e6518b806200bc8ac496f81c225ba8c1d1312306112c8c488f8a307005400980110dce1bac8c15189802a004c008890b150944c64289130a30f102c1f3518586de00c4019841b06f1460e51a858f15b5460620283e6a2ff0c2419a4fc1917210c47e0517d802a004c00886570d0628d42c485b88a3b146c28e8e7a832b06540c88e6ca2f333fc573517587b20b0a8b2c8650bd1457e1948316a2bb188438e515b92223f3a1b7c015002600441b78a84a1371f6c1f548e191622af455c802511c20c0c758909b0e01455e15f87e68e9b35643a688c0a2a3225c55e8ab9004a19d433b85af0eb21d743fe82211ca144862da8368a23320dc8b7474d9a4e284c3a685b6a19f0da43ab85bea13706d4643503183b2074c1f54e85889223da1b7c36f219d1c46394872b12550dbe0088013002a1c44544891706de3a146a54ffb9a5216fa742c011002600543888a890f861f3c3dc8ae7148229441148e8514be3a943f788d3074a40c2742c36f1ff62b5c19b8e848e230dbc7fd8ad7066e005400980110e221e843e187cf0f721f245738a4114a2008c11487f119b2297c742c9d7131326241b4494191ee1bac3748449012d1a4e34980228e2322847428ae706de3fec56b8035005e005400980110c1a13cc27b88af0976133452889890e4e0dbc7fd8ad7066e228c00a801300220ee452082290f4a0da467089d115162a7c1a8838f15a617dc77f87110cda2b8a1b7c94121362b9c1b7849315dd43ae3e48e34a137228401a803322ed41ee27d81409ffb1c7c453871a86df0dbc4a08e6f924638d630f88ae86df0044009801506de2a243f883b114e60cdc7378ffd1c6940d68c683689ffb004400a801306de2a241d88a7307ee28e41a88acf0fe22af455c8d0f158f0ee45634e6f802a004c00887cf0f72290454e8a509c6b1ee45754a278f2e1c2e3ce884d04e51a4e1be8a50871b161c0708e351d010dbe1d28941122a40d44a0891515b6005400980110cae1a4c3418ad7146a161c5138ae70c3e22bc75987a10f921f3c528802314821c9c385838d093e0dba385c035005e005438586bfa04613ba1c6c7270b0e00540098011071a1afc1a883ab15a6294c45d91188d7f1c9c19b8acf04ae1afc57d88b722f91afe567833711f245442138ffd157e0ed4561438d866e2af455c80250d7e1b0457d88f922a2109c1c68ad3159e22ec7798f1286df16dc5108cbf0eb227743f7822911a60dbc5654a279142426a4a0cadb20f62bec0088013002a))) (q (q (ReplayFast.packedGroup 6 0x245c5bb478f82f6194a2a9c735115e1e841b8889f010e02140448b671d9e2ddc46a88d107e21fbc1d88b4b0f1e2d5c2e8855301a6297c3e789d71d222d1a3c7cb670112021c04288af1b1a2dbc1b88ecf16ee23443f7878f16f6018c39d83b116962dac3a080a9014616b425c87cf09de2d1c25d8ea51ba22a4a767c78f16f636345b78b6706fa3b3a756ceb711c91e3e457878f1d593bd605480a71de93a2665f8aa111811e3e39a8e8916ce1e3c9118b771d7e2c8c913cb531c7f029c0528e3e8f1f488c5bb88af15fe0264043808500c2017c044845d11ee1e3c39a8b6b16ce1fc41d88b4b084a0e941dc83c1169e343c5a352258e6a2d9a911c37111aa23443e9845d11ed488652b8a28a43f0cec54e521d9426276c65e521b84ae3afa848c58f21222bba90ccf9b04e5485e219882f11d148562ce91a0a42712643b64df5893237d4460521181ee1742907c75d11320da2906c4f51b4213da905c80d095a1f942b28496a4130ccc44351cf8f62473a903c41f18dd3e1e2088f868bbf226c2ef520585821faa207c40d081e01c2901c35706b22a2a900c45310a223f28ffc2bf07ce0c543f342f585ea358a8fec8c1118a1fdc1fd8e40a3f70ec48a38d31176547e64e18ab0a3eb16648fa51f78e721dca8fac6030b9947c629c81ab00e1419e2ca9066a3db06640be51e993ee22dc318828511ce152c0dd80af030a0c0c4aa895f18ba262c498914d02c60d1c50951e78826234a82cc6390c6206ec0c490589b27235446884151b252c3e52c89d1161e1d728f2c5810c261c628f1c7b723c309a43cc51db8dd6476622588f8a3af24148eac8551d09474e5a78019002e006c54551d192360ccc44751cf8f6e208a8e6c5050fd5472e2c089250e454196016802b0ec137c62168c69070620946f8500d8b3641946ad40cb81964032529cb430032006c00b8a52812f0ce404b51c98ade19ac8be448f89ee123c27940c5818a03fa66dc6fd07060e1412b810f171d1bf660690e717c511de23b86fc8023004466d4ed180223b42795c0111e551b2e00886ca903f004440f4f9780223e5a7e3c0111f8d2c4e0088b129bd300446f44cf3802233ca721c0111c8545c60089170941f00445075137802244da851c0112145387e0088e1ea06f004481b504980224122046c01101194056008901496070044581408b8022022a021c0110085023e008808e808b0044022502b802240aa023c011008d2c6e0088b1a9d3b004474e4d9180223642747c0111d1d3d9e0088f669fa700447e94d938022364a40dc011103538360088e0c9a6b004469a4e0f8022383a64cc011193101c60088070992700446494c6f802231ba64dc011193542e60d5819f07d528065008619150928060088a01146631bc45190b90ba2069c46a89171509471e45b86c111c542e60088a01146642e2500ca01150946ee00888a3237528068e08a330d36004448b8a00a383234423588d8a37b14a4288517585c245d28ddc603205546ce0ce817ca35f1fc466c51ad85be0b0a8cfc011233d06860d08472a35706940fb51a5833e05fa8cfc825104e2c6c528518986f20ecc12251238022448a8c2c20304c145f635b86fe9553128424f8a6685a71c9c1138aa9036e0b4a8bcc5e90a9a179a554ccd9155245e2169d0c518ba0a3c1698c84836f095417b8786827f04342f381b7027d448e48e9122844f089c8bcc22118ed45a62c385bb0452447c24f836906da226419f81950eb624c416c8952a2a300440228043066e0ce419d8a8b0c8628e288fc223067a0da2719c10f027d37f630f8eb295bb2b746714d7f8e7621348ab4d4d90f21c7a6a4c129072d34a61ff80dd06d9345e3638dc6994f0c4c47b4afb86fa008a579c58f0d82179a577c8b70d82239a575c58f0d5a179a573c66d1cf52b8e4878d7e95b7161c2f44ad78c9a2b3e2b387e49597213c37288fc958706d40db88e680232bcc1d28010957f243c4c44abd8b32373255cc1ed0e35262622388f692831cd488f48e18e0e150c2b94883821e44f242dc41106f11e6e33188b311891d8e2c486630b711a4e48f8d9887031cec3cd436f81b62582156c66d1dfd01e630291e280d315343c2406793560982032c2bf08a60fba01ac225234900ce24f8930805f239c6c38964804b0afc1f740158d5a3a02009c0e11a5234c2008cacf002a004c008806715f601e457983b114e60ce40128a890816245c46a8657005e0ab473283bb146a294c45b858901c200c4547860915960ee44cc8a41139a0da411491788063162469886c11ced00be03c8011002600540128a8908162bcc48b88d50cae3e7c1d88a7300ce2bec567803500622b8c01983bb14a601942e98599005e2b6a032cae30cae1fbc19c836f00ca0054009806900222b5c35080e107022a3c2d088af114a0ee43d087630e4a290457382291c660da2019cae30026004400a8abf0816245c46a86570026004400a83b114e62b0c017c6b706720dbc00a80130022043c1c08a8d194e28d445b858f0bce28a45188f57070a27dc4a040258026004400a8af300ce2bec0128a8d117a00bc30c8065006a00c403485d310b6166c352402f8c2a248c4578031006637f45738015002600443e487b90d250096579802515ce00bc8b18ae28363095c6a4402f8026004400a803315e60ec453981b114a6) (ReplayFast.packedGroup 6 0x17e0448087010a3be45a5805f16ce2dcc5328b570f8609fc5b18553074a0eec5a78b43067203841b88b77014619b43f7876f0eda087424c90e51d810dc60448087010a3be45a58b73074a2d3c19c83bb16863d9402f8b6714ca2d5c3e18371122e3ecc5a990bb07e211748ac88f9115e1aac306838d16b5456677c9246a1772dcc48b837111a93ece20588d49ecb0ee45b94ef58cda34b276ec89111c53b6e10e84990ee93b1e1a083869d7f10b48294eaf86ae2292750c59911493a56358865d0dfd3a36106879c9c7f007407d4d2195761f9a5bdca9f21762a8a052c8251ec9028e5b983b116e63a345a980a30112021c0428b4b1a422d5c13f8b630cda28947b089d7153e2a6c5bd83a512162d3c71f833907e20eec05240a38112021c0428b4b014634845ab827f16c619b42a98e951d5e317a74ace9516e53a365b98089010e02145a580a31a422d5c13f8b630cda154c45a83f7118e2a7c7b089d11d5e338c10e827f16c619b402f8b670aa63a342db40a381462dca519c8b507ee2b1a051c3371a422d5c13f8b630cda021c04280891466030c1ac80c9069e2d4c5a588b507ee231c54f89d10146029671c8b4281470294051915894670ec41dc827f16c634845ab866d00be2d9c2a98087010a02245a58ea107762d0c0708ebf0ee21264872855307723a8402f8b6707762d0c6908b570112021c0428b4b1d7e1dc419b8e3907ee2d4c1ab84a914653afe02f8eda9d1b12648bb4d2180be34845b34e5b8d76371a69ec3f7118534961ac88a49a4329945b94d0f85aa0b441474cb58f5e1e625b7c5df1d012dae1258d3c968f1e2c57fc339143f467453543898452417c69289e280bf2dcc02f8e948293083c12240a99b2e13ba053c61b0ba1026616087e680c7168469040619a4e295c1c4405f8152287c5bb8b7302922dec04380850112017c1f883b116960fdc913405f8152287c5bb8061014e32fc55085531192230c65a88b516a622941a5805e80c305245bd87f11dea2dba02fc05f02922dec0548e3e80bf02240438085169605245bd806316d6287c5bb8b7301522bfc04c806100be10941d283c108822d3c47b883907722dbc5a38cf38fe2343a50fcb730152287c46888d507e21fbc0318b6b010e0214044841b08160e945a58e59153a3afa65ac27f16c6021c04280890cda19749248b56927f20e4455c90f0553110447b40a7814e2dbc0a48b7b16e6241c3e481491dba2dea053c0a70153052449f8b7a814f2dcc0318b6b0e4e02a45bb87f10f461d648d7821d010e021404483b116963a940538b468153018c5b587a302922dec50f8b7311fe234445587ef00c62dac3938087010a02245a58ea519b21d645a3821d014f029c1d480a8814f029c05187cf055102a624c80630152028c043808904f60a8401088af0c1a135c27848ab883632d2031c06316e50e267d985b680c705245bd884919e61ee472d814916f61d142a980a90146018c3cb84c7097213dc1d287b90aa61e5c5ab8ec716b6161c5a7810f1d1a28c44558f5711ee109c1c4524386720e1a761c9f70c6133ce5b98745143e05245bd85530152028c043806100c61ee47618619115e13dc27a88ff094e208c42487e70f3245849218cf30ba148864858e82a43727346389052a0bb0d246524ec3920e3b0a7cec72b03f61d6a72dc24b1cb62dca757c58511493a3625d84cd0bd22d6a72dc55302922dec3dc8f9c9aa727fc2514cdf881623620a4c14916e5323619c8cbc8e13007c07d41498e122d5c1b88cdf16d632345b7837d104e2ddc48b8e5b074a2d3c7468d531ca647d40a484dd137d3a365b5861904fe2d8c5ad8eaf0d6e3a3479bceb711d132364908e611919337e3848b570c3209fc5b180a90146021c04280891d8e1ee47598b5b07620e941dc83bb09ee13d448b89210d6e2d2c5a78b471686126425d8b7716de3cdc3d490432442417a384c27f16c62bfc04c8cdf16d61c245bb88b11e6e19b454d8a9f15322a8c7b08d23149a3b1c5ad86b71b5631ec73687010936460c18190ef20b91c2666f8b6b122e0ee45a38089010e02141d88b4b1cb608a41d283bb169e2d0c19c8ec1139a3b1c638870916b5337e9298087010a02241d883a507720eec5a58b4f168e2d0c19c822924361e947608cdf2495494e05480a7104a209c5b789210f922232928c66d1535493e76f8a9aa49b1adc2c3866d0bc63eac54d524b8e4e1e1a924c59b14113cde3f88b6f0f663cda923c27f0f0149163fa8e40a4870224031859b0b3e16742888cd314652cbe2578b2ea4830b0c91fc8570fcd48f6473923b837e179a91cc677118948de31888c109f21fbc3f24ec38152029c41f8ec29a0b1d34252427f9a0a09fa91ac7b314c145ee2d388a48aa315448bd4d7d9baa348c6be4c958b523252919c23906f148c65568aab1ec235646fa85b6a45f36d43b145438a861544434522d8a1e193213fcb730c3e09fa915cd2318e2239c44a8cbc8aa7154c5b9522983c21c02248c49109ad4896468846111b1488e1508396a23705ec1f64e9ba23615ca744ca170ae537463f88e890eb1154e2a99224915b3ad43c245539ba21cec3a285530152028c03186191d9e22b474d849109e122b645685529ba318342a9c73b0e6a2d9c9118b6f0aa62dac4858b7b06fa3742911c9210aa53b3e24584b89ba3)) (q (ReplayFast.packedGroup 6 0x481e07680a680bf017c90351f180be47c26c9c05f1b25448e02f91228023017c0084ed180be3b42795c05f1e551b2e02f86ca903f017c40f4f9780be3e5a7e3c05f1f8d2c4e02f8b1292ef017c4bb4de980be37a2721c05f1c8545c602f91709af3017c6bc4a0f80be283a851c05f2145387e02f8e1ea06f017c81b504980be412200cc05f0031005e02f80168037017c00d504d80be413274ec05f1d39364602f8d909d1f017c7474f6780be3d9a7e9c05f1fa5206e02f881a9c1b017c7064e1d80be387269ac05f1a69383e02f8e0e9933017c64c405180be0142667c05f199d01c602f80709927017c6494c6f80be31ba64dc05f19354af616c8400a34b0fb41f381d123494aee2c5858d18c54ae63da884109960e0295bc05f010e005c00d8019008e0e0295ac05f0d161a1c03852b38e6e1ce454252b185d60de28dcc05f003646e2664c05f0dca1b9c66452af97a6095c61352ad8b4a04aa955c91f1cc1103e02f840ea553017c3dc84f109da18940284d4d90ee3532790c05f00363c827b7cf6f10d13f5e2d0865500c619340cf919c93df07647eb42d184ae1e9439382290eba295452f8cdd18e225144eb924b0f120e0c1c381b7051e0d941b4854f037e0b440c8895b13dd4a9e450879d20060c4c13952a38c261742950c05f0d221a54038529991d24a5675b924a9e6f209c79b8daea5270a642d485a7151222c45404299853231344598c22853322c445b8c208463017c4db8ce91016233c6378813033e06a4118834b07da0de41608245875a0912118c05f253226dc949905717e633a4402929510162fa4637869d0352233c29c87ef11220a640108743069a405c1bc85ab043a083c11890f9173a14443d487ed0eb62094428884914aa4a7c5f58cdd254611643c3825717950a6694c89b72526415c5f982991d0b2144742429980be4a644db8ce918de4a4c82b8bf3101606a440988cf053223dc47a81d9253e157c145918917dd0a6602f9299136e33a4637869d17c21a645f3929320ae2fcc402929510162f940d488cf0cae20944278849253e0a648ed8be285332fa45f587a3035e2b445a886ad05321164950429997d22fac3d181af15a22d4447c81d705324a865e592a725422e0a14cc349072e0de414c8274a54f22444498f3f097a12fc7408a29145a349c64785b90f0e035c63152a58fd61f9418782c2a54723e480b86eb0b554a861da8beea53f017c00c8017003628e294ec7e50fd21d0c94dc30d05854a6645d9297936e4a4c1d88c1ea52b2fb445d8c1ca527017c346868f1e563f1a948c05f122e283a28ecaad14921adc4588c7b0cda3f0c68b88330dfe3ac44628a9b18ba147416c8c84902b017c40a8f6d1bd14a3e02f84b523521db43b88db30a720bac03849618aba1234288415980be141c038868502da193a06ccc85125a03640ac896099eb1eec67a528d824e0e5a945c85511f946760e7919ca5131954943c3e30fd54a1618a830d0fcd4a0e3318a9aa50305cc1f6527f899217ca93ec5270a661f9292bc1d924ad49ee49292089d4f18dc31881bd1d4d49e642288f4a4ef1f344475275889611245a55273824a022a938c1d501a13a6e33686b70b0e22c45568aab15623d846ec8d59149a39ec73685e3153623148be84a1032212fc3fe8e9aa49f2234443856b0fde493c37f526f955631a278cc42d06823c62936c7e10ca949ae2168341071547b60e780c723d93b964588ee4a4d31e045da526786fa2f0a932c05f0e2607cc7e9888aa4c702e40b15261a1de1c0292fc6090be549761388798a4b7284c55588eaa4b31b2447381bf0bd9495e3678b4a9c6f348c4f688e711c618c4181854b1c6d49563dc87989ebb017c3e485810c3e1c641dd83b900a23d7427a84871c29494e5da83411765492635686fea48f19b43f892278b0e482e85988c0a40b2fb45f48b9d17d62d445e58b1519e547ce5f4822917393fe67fc8b9aa3c71954326819f02f946be03586a8a35b2fb43f88be8a33b031c0be50c980be23e486488f4a2ef017c00b86ca93b31c9c4ec4fb19f622fe43318c16a2eb458432a864d033e14c435451618aaa149c2c151599c5e1954326819f0a6a1aa289bc11f0bed44262c38a5d113a12fc25e8f571e25441622b901ea1f31ba46b750e580be006400d8017151143260ea8ccea18b0c4c04350bb825217da043c05f010d42ae02f86eb209a006400b91d3008a010c1cb50a59f6223026f8c3411be13d7e44b8f5e84130d74104411984fa04620a1c8dd028501661ae80588a031d04280438d86720e32351c05f033601c234fc69f00da1a8a6eec8b11bb929e68348a78841309f4104411991ba0462113c02b044d2aa60158aa89e6300fc798414386ba050a02cc8dd00b140ee01e90c48a031404905496f867625ba783c09d1e0d2cbe2458b2ea0672ba4882501d916a42927b2c7a922113d1e45a90f8872722ec1c94ef9890a42aa6ffc567206534f645a8d3c9b3f1e948f94d9b9086478a433c8b710cd2dde39f903a96e722e480e4b6791723d1a5b1c74324092d6e4248fbe95bf11e456f4b57859a367a5a9c73721912d3e18591609687085c8ba4a65841e46b248cc0c71231154e24c84ec86e3017c00c80170036294213fcdff0147017c00b801b00322c6a044c05f1b35021e00c9136810b300c626896d1825) (ReplayFast.packedGroup 6 0x2b645424b1fa44a4d9c68d8b1f26b2166c9c68017270a40329c6d3671a362c7c9ac938d08b6129c04783a523714e369b38d1b163e4d642cd8c6d21ca346c58f935926ce166c636801b002e293c94f8a850f921f3c0118a4116464e2e1d88b4aa713098c03853878b36193c9c2d3472707139c2e853679a362c7c9ac859b012a0c5462c808d09ce137427285d1268e02fc6ad89bf08924d9c37a535f986a312c624935f18792c7e717935127022c7c9b4864d1bfe159c767806f25392c7e7178b1f0036194c25c889f00de4a929c0c31520a24a729bfc0170abe1e3e2d4878ea6fb105c76cc34f1db14dee19d931ea6af2fbc62593571759463e233918ea6f32fc46268baf02322f1a37ecbcf0dfa2e829bbc41706f14dd65f78bc506760f2a8cbd19715814dce98b85f8a6e347cc5da536f8dbe006c00b902aa6db091c177536b8dca19349b4c5a70b52023a58fc01b002e2c7c25c536788ce4d8a9a3c0c1268d4d962d385a901194d8e2328722a6bf0df4621535594b21d62997c23505dd346e9978d1b26b24d5400c535983b207446ad53558e864a128cfc1f300e1346e9978d1b233e1ce43b4932326aa0b043f387af0f7e215a9aac35706220aee15d821aa647114c22a8018a33f4c8c68dc021003a467c44f8765097238bc0368d1b0c99467e99784e509ba139c24c93550f5e1f1c25987c30f7e4a1400c919f03b24a1400c81d10396075421385fb0c9e16149ac88570fce0adc038934b18964d749ad8aad1ec24d7c9b0c78117dd4d7e20b81ad01a616ec600535da02222e45f8535b91ce2394998882726694d66942844b00314d5e08c8bc4a6ab4cbc717935100320c543f25353924a222a9a8c1d903a21942997d32f0b361d0c28687e5261619329a6d34d269f1e045f8534d8f022fcc5f48beb06fa2fb29a3c19b02f92b3e2af8ace9b170cec6c5438987ee0e22997c50d265d4d062c38c10a67f2ffc2c38c0ea55f4abc5d2532fa67e1da439c8ad9265e4cfc04980952682116c39c8427159e4d1a9a5cd3511b14d265f1858717c14d1e1a987690126007424c93450ca205f40cd819d06f213742728569104a236462583a3189240444728aad180230445e28b931ec235b29a2c5a12687139c26e85f2a6831b9426e84e5109e15a2992d32517f54cfe99780931c5e007401084b900da05f403786510ace4a7299ec6e50ca1118e233846311154cee4738aad1ec23004615866d0b6d4ce661b8b3916ea30fc5d78bdd178e0b4619c82d0a66f313460986b718594c9e9938c0aa66b309c35b8c0ca6672de459e8bb1187231045e48cf317bd4cc66238c0f0d6e30a2997c50d16c54cb660886b718554cae19782eea6531cfc45253278d6e3092992c66d18494c8e7178b62a6431054038519f8da6072c38d5127a33e209c39d8a5092eb25d44cc8433224d4c6612b8e4aa61b439457dcafb149d4c261a587e7100e3f4c2079280a5fb07540e783ee8267073c0638132a5e330fc3318c1a884b01b40378424a45b169c916528d885210ac62e523780324c3242dc34b10b52dbe51489db16dd42ae73d85b70b12301a700c5811c01420630986caa09b22941a6834f008d3ce62d281250bf935266ac89f7246d262607b807891df1ccc3d8879882b7056c8404795862209ca3c8cc731a121bac37491768d971ccc3d7928e872b0e5437586e90d9623c447687912156228405147918dd61ba43c882710f2a22841a993170f3d1e5613883971a9217c45bb479186aa005c138928c8d9721244c443958d960e5470146cb803a4c24365845708b24bfa365d30906aa23f43ca928c872b0e5447e928b25e23ce498b85fd209a228c0228396872b115c22c88ef25fa4bfc365808f0e7a4c641ca879e8d971b2c3c8531f87ee34f451d83caa63b0d4c045531b82aa36b2686cd0d11aa107c40f527f8c0249fa07dc5d31b6603ea62ac7bb18a94c6600d84cf20994c5e2698046a5e304a49784d499a920e5c94692f125ea4c4c0214d4988b2352298ad0c50f394c4e269879ea62310ec1f4530782524c1a987c4f90c614c3600b801b15014c2e2b381d9062a0062984c1270b4a17f2983c84d109645da982c841108645da981c9a312a54c0628792a4a5ff134c26a8017008d4bf6137873f0032214c7f752fb8036005c00c8a8e8f234adc0518791113e17f297cc05109e94bde03884b70b994bd639f873d00854bce6ac8f92a5e3214c42a9176a09b41342d185fc82b31b4c0ac4da39b461c0a201ccb31d820e34336866f0cd608ac20152ef8b0e2972976c539122e4bb423981a5077601c417183eb07ce3dfc0e383590d0605fa976c53905ce01c485c8305100a0cd210cc7e90fca086416152eb889623da974c6630c6d105e20c841700e14b96972864ea5cf166c6ad92e58c9a05cc28380709e273ae44cd872d1e254b8e44f87ed25c32bdc5a752df8b4e16a45284e619242398278fc6031e3d4b762098cd6a5b718643e48d14a5b308cc3b852d78d2a3f4a96ac91716254b4e11c8772a5a3214400c52cf80a213ba966c2bd00314b2e4828b12a07f1bbc47e45c38b861084211903e8b87228c1bc92cb0b86207c46c52cb914603e41bc52c98812101c03852c7882a104c038503f913e01c440f903ea58b0b0410d52c398de2362960c3e325354afe41d883d002d34763148b3f1a39)))) (q (q (q (ReplayFast.packedGroup 6 0x1faa9f5c16d02ee4f869f08070a7d3073c0bb83970426022a9f3c071058603c404653db8c9a4f6c32953e590720a9c48788f6a7c7193c9c386a301824f8689f808a9ff730ac600866d1ff5494e9a38378873b396492940cb91460e5c1ce80caa7bf10b45e653dd885a44229edc1d3268d3b4e6918ed2a7b32fc42168bdca79f139c2728718a61b08a45e34d778d123852478c32d11150e4633f8e14854f0e4447882a687af1aac32a43d3a79e0f4a153c2a707ae113e3b2876915b10f5e1eb8535054e1f241c883c10cae109c24c84dd0972166c33f8689256a1f3c3dc82b9088245c445087431aee143431e86451e3e0fb41f8840f27b2113c226923706e2005c98653d9a6724e644588eeb26b535de3f483152726159c6bb808ea79f0d2c9e742a7872223c415353cd8caa067c35448f1891612242d387eb250a31641f1865503b223c2479c2b90fd50a9e1eb88f3279a4ad41c88407065e0ae415382eea79b23cc25a839107ae23cc95a843f087a4f343e88feb1fe64eca9ebc8a506b20d5c81553d38eca22929e6c3d711e60e449e987690eca4ad42cd93cca7a70f5c47992b50b960e4429a843d087e101c19893d30696254416f823507da4f560bd8a84a7a70ae47f9936ca7a324642fd53cf86ae091a9d5c8a10e864eaa9e6c2b9114a1f9c43e83d2a7971b944278fe89fcf20e43f34b1f8dc23f9a4a8c34b12a123ce1eb83911c2a1d943d787bf11e62c7a9cbc07122e34a1415c87e70fd6143442b4b1f9c2a2c7c2d48641250a2d8c3f2808f10ad2c7e94293c9163e14349444b1fa50a2c7a68dcc99082645c2479c44107210f4e1ef83d305dd116e370934487230f5c1c88765250a23cc3e1845a91e7008468d8dff03b2006a22dc8f307221d9494283d708b619043f287af0f8e1efc42b93bf272d4f2631e87e50ace215a22dc8f307221d94942845aa78f1e0494f445b8eca1f1c3df93bf08b64eec9ab53bf87324d5a479c3910eca1da41eb88f315b24efa479c63d11e61f929dfd3bf09ce139423253c597de3bfc5e253bf872212d49df53c386b63d249e0cd65002d346e2d38d1aa77f0e443b2928507ae4efc2d486410fca213c22591b8a77f4a1429a844b08c61aa40cf86550a1a4e3a9dec34f15094eee4529017069e022a68dc01f0a1e346a706c9171c194ee65e48e39172d4ed63c08bf2a7631a1403853af9806161c60953a9869a0d3c81553a7811a4e3a9d1cbe1180a050c5db4ffb97de2f141fb8c0117de2e4c5e280e106763fea9d0d39d118a31229ceca991a462394625539b835206ac1bc539781264e6a9cacbe3021e2e0a232c46508ce1c829c0c21b0119118e4828e0c87230f5c23181d90c7a4e041c88c5911e3159c00d439187ae118c31e938103b24e5495a8ff30b9619fc31f863b273a12643d084e511e24e8437a845b202a4e5c1c880d0a7431a240ec865711e61b945818017253e43943928a4f004622d46e848f183b21f243e688f108b60e649b048f191e223cc13153958a6a385476780211bfe006a231d39d07ae137424c84e52746166c33f85cb0d124ad425393a108c64e9c9ca87cf0f724ea4049809103aa07449c9913f011603441a7934ca7534ad42cd845b062a44fc1dd93b0a72b19fc34492b50b36195c3d093a9012602440ea81d1275e022c068834f272a1eec9ab539598964d7461a8c3d0e4e4e529d7d13f104a215c3dd90170f022fc45f18be717e646b435b8ee4a7531a2432b87a12752116a9d3d3a7074a4ebc18a8ff3150a005c7f583a10fa13fce15b80190e863fca9d7c6570f424ed49d4d2850e4a312c9ae939488c719fc2cd87c90f9a4ea4231883d08b6074432a87dd275e4d829d8d3b108b54ea6231883d1076111494f83990f014e9e82d81d503a2022c1aa80d0a7430f5c9d184a7256a1a2427284dd0cae12643d093a1089611249dc87b92752213c00c93a6a7734ed442793b780324eca9dacfe9227e4ece00b8a84a7634a149c0808d0262228432280d0a75f36049d6d01701154eae068808aa7533fa489f93a7a1ca005c94f83710046293c9d2c8b50e4e37429d1ce2f1c2a007c2d38d1aa7430f5c27285351072316425c92b5121e098a9cfceb917de2eb461e90e717b54e761eb853509ba4d140ec863d0dbe4e0400d9177137e12e29cdc09508b54e5e1a98355011d346e68d8654a72b30d46248dd118854e366008e7b18214e1623287209a37067c0e8817c963f215c9c687e687af0f5c3b29285163e346c9c281d926fe1f0c2548a84a70b4e141eb538d87be37324a8c40f06f10f5e58f938d0b364e5446c8413082a0f5c4a88070a72b4e549c69359163e4e5c9cd937f1a36129c527808f15022a249ce87c90f72008c1be8370a73b023c8dc539b887a2c7a9ccd333188d4e5e9c69359163e346c9168c9525ce356c0468a4f011e0ae41eb88d921ca4e5454093970fce1cec1b8837d00461f248dc5397811a023c9c991b8a72b110458f538d963e346c71793510f1e4a1c9c6939111e6159c00d808f150a4e4e3e487b910ad4e463f287e9113e0f8c329538d862a316404652878c9a194444f9286963f2c7c3b292851a364e346ff87c303b2005c00d8a84a6df16849b7538f802e46e29c6cb1f270b1d949428d1b245a1f0c9b38a851feb16a47fa8016a6cf074404585a90c9d489691687690eca) (ReplayFast.packedGroup 6 0x4ddc9ab8c43189630f4413868918022eb45f78c990cae1264210839917b6095c216834118d20c9455693c91ec23ae41c581051cf617ec60853778392118c22dc1c90f5e07243df845aa44b4df49129376a2b74044462445b88b6072461e8c4b1886209c5f787c726ae0e645ed842d10fa31a222dc1010392456c25a85350cae1da424c86a908b631246008c111cf63d8454f93c527360d349de515b854e456a9e7c5a10d9a1932080c1c9020223642598d34a68b3adc63452419a7a2f028a1cbed02862f0a063c0c7008534fe2d08d3e9fe72fc45f3866d17c13d260eb81cf0ca12ae68a18c0483d35014471410183921efc0e487af020107363698651038e1c7a099c0f50ba104069f4810103921da43b282a70f8e12cc55c8927039a07a40998ad78a1a2b5a099c2a703921d943b4810127d2501c3e38ab9124e12cc0e681e909ba139c09986f5114a17e4714811d00860d349ab432585660c94177413383921f1c27484e702021d94327934502664d1c45280cd1e9201ac9f39241077e38b680b808c83d3228c2d49409234e02542868acf1fe61f943f58e2d0ca20cd49e741cd812602449f98857167611cc0f481cd00e2193c89f9408957307243e381010eca2ae4452940b281b0d3c9ab540ba6ae48961a68a84957313942738ab9039204043b48765114616a4a0491a70a1a1b3c9128650a81316a454251a7a59a469aa03c10103921f1c9df53f9a7021b4c9f9864ea7d304040e487c70966105c9ab53818a1a1b3c32651a78fce43149c0885695731b4c55c4ffb879206ec0b248ed981a3a045c741018392118c08047e18e5a469a080c2a711da1b9c7c681011146166c2d488f911fa022c48887e09e030f3c78083ca8fc302440e487690eca12643e384b30fc2086c13c839907463fea3f0c7e1056e19440b68070a57f22d495f415397c64e9c77f410191da1b9c327817702da07240e781c70eca4eec25a84990202139c27484e502a61c6c7fdcffb189123b60e484b511d94f8600b817127c201c29e7c19908e523b6153915b11d948960be819909ce139438d48ed854e23b42d48acb237221449f793648343069c0d048ed83921d9463684b309d2139c24c88a5279e489447693ef2382030c00b834f01924f840388c491ff64f9e0f78152a44b1d944528c6d054e193c47e80cd10a248929e7cc6d054e23dc428938ea74f30243368bf4a44b006491251c18dca4e9a0e4c1c91aee47029cfc34117b52dde0518b7716354cee283934a9a0f044479840bf817e010a0e4c1c9054e1264683889f0b3616a470a84b909ca38bc036806f09ce1f943f592a5042638b499d86d3273d4cee2cd87a126764fe29d5c66d184d4cee2d0859b1146161442487bb26ae4cec06593e90ca14cee625935d17de31249968bdb085a4cea716c17d259a159c3284d079c5a0e449d586d30c9e139c2728d06a757072471693cf27564d7a9dbc7e5061e1faa9d5ce2d280e1b3c1c893ab09ce12c49db873b109a4fbc3f382b327ce1742a03ce2d072219349c38e2ea79f0e44368864d0c9e139c2728e2f0e36071c9c34e2d839238b43dd93cf26bd50169fe882717b22dcc5f653fd97d62dcc5eb4afb802e43941b8801915f648da920c01924814f3e3d08499039238b43dd84e7279e137427293cb27fa1b9c5f78c351992312461e8c43274a214439387f10cae4fbc3ac85d1150a32fc0798aa1280734f45e2540190a241429ffd3ef01194ff624c93f8a7f7304c6018bc71ada2e529fccc491856300433693a4a7ef08bc10d53f38122215c9f553e58122215a9e7c1c91c5a1eec24c87a1279e195c9d253e397da3bfc5e153e190a20acc3f353a597de30d46248c3d274a310a98ec35526394f763f88d3ca79f193c3268e2d09ce456425885d1270e4f8c3ee93bb076e386a716c1c9054e1f4426e93ab1c5a4ece9d98f8c9c5b1f4439d93571c5a360454253b38e763fac74186e711da2d6c3f3830b01454eae39d8feb1c2a12e4717806f0fd624d496692a4a73f194438d81c702f94d8662d8d3ca6872f541be8bd8a04334f45de4e2d869a4ca26e2c2e106f1072670781c9113e166c2d08e15097238bc03787b50f9a1f943f59013254a20e441d92cd1b8a1b4c9e74dc5a6c2312c9ae839917de2bc459a8b71186a2f6c61e8c1118024cb4716834127b921f69cf8aac83930a9c24c87a127ca21f429a8e150b964ad41c887cd06624d8420b90211b8a21ec23981c9038e4eac9dd4dc5a6c24fac89f808b069e03449be8399024a087416f87e70e4a37148d5d32d1895408629a84171c2a4ad41988391054e408443d8473075e46aa810c5351c2a4ad42e5913f2042143431e864527661f9c450934307320ebc09880d115094ece15993b2a04341443f4828b14ca4dda43ed3e5204224d42838e2f0f9a139c9f0887d0fc24fd49b093f30ba14fd60f691caa7e703e4079841700e24cbc04553e1a04224d427385070f9a38bc9f293eb1ab61744369936101f203cc9f052bf87ee0f3a6e2cc4b17de30d45ed875d1b8a2dca810d021107a4afc41d919f80322a12810c4e509ba139c9f2902109624e1c2e893db0a1a4fbc9f886f5124a472c131919ea7e317e405f902aa7df1d0c96687e6a04312e4717806d00de193432987e50fd240840638743058617e404a832d26a61bd29f6c743056e)) (q (ReplayFast.packedGroup 6 0x3e24a0987bb0d56195c24c935707320ebc625903d980230445f78bdb1726161c2db842d2456286a7c4d01311a53d4637386ab0cae0ae464c8c4b189222c44718aad1ec24e32774c4a71ce10ad61ab82b507dd39c615d82a7020250d49f9863f0c760fbc9e982b9256a3852725c6df0dc6006a6d6c6cf0da6006a6bbcbd30cda2f3256bc32d08e50ca68d9925285770aec24584890ed10c5e5e68e4b17090a8619482a1062d29ce5db8229173d294620783e68ed3169c49a8ad707bb4edc00d4389920e39c215dc7691aee04041538dad07123254326864f25ca5084662817907ba0ba415d93ab11f90aee3e4850d020229443a182bb234d29463e4850d011a4e4c3f3876528350e266d687691aee040415394350712105420988d100e223fc45389150a521e3ca084389854e0404a1a8f891b5a0fc43b48d77071212643d08f5103924ecc370942b14a2008c5398a890f8645447748a4f0e4e1fc43ac8a5f13ae139c3e785d11482034c114836a9ea30a9c08094351aee3d448cd878f207a506e39d940aa3370a9c08094350ed235dc2af8f4f0f7250c44524f51854e0404a1a87691aee1d943d68ad7286237326d6c7691aee04041538ae311b236b464a92e5011a023c15c89b51ed64e4a6d6cf89054e040457187691aee0e24a0d93b3285629440118a7315121f0c6d686531ea222841f387df233550761f287ea9b5b293c5178037078219241f48dad0f9e480c6798a40a8373e24153810115c61da46bb941b283a1e3c329940b0e763d467a887eaa83b19241f487b906b2502aa0dc7c30ed13e263e48769a83a35dc08082a7284e50d43b48f89286640f42949435238250ac5424f89854e0404a13943528360a9c0809427286a50b23b4c769054e0404a1394351aee3e22a1acb630c921c327c4cf892867506c7a7c8a10c923d3a7c4d03d0a5240f432493f307de0ae420480708ed30404153876915c70d5c7c447698ed2137427394271aee04041538ae3283614a43248e2f07d20fac2e8835905724fc480a807103e6472a8e0d03d0c921c3456b943107de0ae415f8071034e2a148e0937ea8630d641ec808d247d50bea09942d8c924fcc1f447698f7e1da2a0dc78f15094fce1ac8a84a07b4fcc32947698ed21d94a13941d1aee04041538ad7207a504c324941b0e1b0d5c38651c183ae034281ec6e7285647041ab903ca8571b9c1ac817b00ca4dfa81ed049207a0062a13c1011aee4b9415c8c95054e509c1f3942986ae2a12a13c1011aee101c9725425908e243c478541d82020a9c7f58d7f283a0d5c1608019284705e41f754219aee0404972941f88262362a0ec1010e7635dca0dcd25150950661ab8dcca61b158c2b3879e85771cfc15d92df84da00626bbc10107820e241538499113e228c2cd85a91aee1ee49868e2f0f921f3c5b193b714e601140218a4f006e28bc047808b25be008c520839723a633cc168530d8f8635da7e7d30d175d3e3e7e78bfe9aef16a45428101054e2d8c451864b0e190e2608082a706960e246bb85350b964ad42078f8f12a135de2738d76a82340ac80a4d77854e04041c4859b0ba203e41a584b1081e335c038438982020a9c6bb83891c2935de2738101054e35dc3c78dcb09321e84a0884dd28361f243dc941916c6502c58f8ee9951a2944527802315122a1c54787270fe23ba457354198f1e372c0e49418a767137415393b2a83704041538d770f1e2d8c542541996c6502a15dc2bb0031505e5b1808f2825505636794138fca4edc42b541182020a9c1c4540f8ca24fce1ee87ea87131da41a584b3081e0e226bbc34b0a5238bc207876907130f9c776895105721a8a080c101274e0e246bb891711a10e2608087b907113d267a4812c871304043e48388a033025480c438987124e9c21281010f9e4fcc9a6540b811a023c0458afaa7db0df45f4438982021ee408087c902024e9c21284990f421f3c9f683a525a20e229fcccbd1d92276a1c4cc3917e631346238bb107122f229f6c10127da185484480f30b364e9c1c884b1084a4fe49c09017011a2bea9f6d3a7084a04043e487cf0f724fcc9a693f302024e9c3dc87cf0f9238bc70a842509321e841d293ed25a30e7496893e92409501e80d87e4a7e70ec408053ed98722fcc6268c41188e2f7c39387f120220d049e78ab915894b461ce8bf1187e31145d78bdd27b2095c41392d090cb10cc43253e982862f0c5e08b991766095c41393bd885a4b4675e8c689ddf2e646e98bb29af34edc56b8eee884b04046bc87b9084935e608088ff1af223444698e1519320ba43b28ad8884b0a9c08087a1084a166c9d387c909ce13743e78b1f12160eec1d883a511f223dc1ce86ab0dce1b949688657256a18f49de8c37187e2ebc6098bc717ba4fa45ca53bda77a48169028bb4a7d31c9c11482571f5a3b245b743898fe20e229ded3bd18662eac5e193e784522b729decb2b153e274442893ed002e2d2c5278b0b14814b4647c86e50dce23dc2cd85d125a24f6c9d5c7dd11494b462cd85d101864b441ad4425854e04040e493a7097201b403787c90f9e242c1d888f911ee1094373917f08e60eec0fb53a78f8604029bec45b17f94dde9d38c129f9f31143368c2888b74eac61f432586f20ed407e41c992123f3a080c1c90eca1da408084e708b613743d787c70f7e) (ReplayFast.packedGroup 6 0x3264972542b8a0e14ea91cc3ff24713b2e33887fb118132b62cd861319590ad63d084991d960ad20a4c2df029150a608285faa84f003412884c10f11508625087fb0eb112062a685db09021302a0dc9251c0307d470054158b02181c38c5409924a160430386cd04c63b3c38c50a190624282a00c0f315a5404ea009408882b404c9c684150e6a202c3b9941517de448ca088780a82b08cc11e92a519324ceaa08c41b2813090464c898ca8030ba4405873504723cac28392a4882b404c4058414a027404c62553f78cee19d472045f58b421b3430385f4a0271f1c80950e78caa067c7cb5013a1ce404c5f787bf02864f4e1cc8bc4a1cf1f1c5ed8c3d0f7e310c413901317de31a45568eb9085a439c5d64c538c36314a9e5c72d0f09314e2cd8c52a77f17f427085f6a76736cc7cb53b18b423cca901c59b01f2480a793c5a91e4d3c964f48aad079223941558f24a7570fdc19d83c89ec71cbc7b1538d8ece0ad29bfc3f71c554c469648f50a02710547cb81730302203c40690130fde1e843e38af1166a2dc461e8c43189631245d688270f1e195c7678a9b1dca30ac55086bd193a40a48a0478fa5921e3c3ed850f07da446ca14478f8f1e194c45185a707da0b045425279a5ca194445187db07d93d261cb83a31e91470620382e307cd404e40184149ea30d449884dcba56a356a690d37f1929346e372927890f70f842848654882b040480987350ee6372c68d887b2382348464c898d082a01c4283878f282d348639a82e922e23d444c6487b8e6a1f0443d8d209a37346c468511b86b2446a6e5cdcb04823262809c1010f7e1cd49c69012a383169c9595013a0262b3c8e093a7a50a07649c7538d8e6a0d5c5b182c124da141c28687e7046e01c442b8173250a1c32809d0130b4e5022809d2b320262a128e0cacf2826143c32486470c7a141c38691c1285d404e1ac817b235e325432a9171250a141c28680712026005a959c50f092e1f942b29412a4db2d8c160821b0a1a1f9c1898856a4a737944725203a56a1752900c4c5092d46be0bd8c951a220fa432a92b51d9e06ac29586a8a3373b3c8abc71f09d61c721eecabb07ba090a809c1d5202540f62d385a90115404e0d480d09f130d449014f0b907a455a767c681276134fe286883b0fc92b5e21e8ad6995b19fc2e6463b9a224ad2190c95b138e0c8225cc06f235d122e95988a50ee6169c11c8a8487bb0ba41f542a78e6e1ce40214101856a1ee415a83dd054e3e3408042bb8b4e006c0bc865482030ad415d84b90d121eec3da868309160404243868f0b4e0f742448655233a007c0be8d3f0cae12649ab93bf075e312c8d5903c89170aec25c8689193214d4245920089730ad415d8657091612e40808c590f6a209462487bb20224d5c1cc8c4b188630d43f88bdb17de2a6c216939c89730aec153863b256a32b424486451a22228425c4cad8c760ad415d92b50e7623ca31dc48b057614d492944b9857218ea245c7af056b122c15a82bb0a6a12e47858c991d9e31f41708cac9d9f122c15a8e2f057614d425c85a707ba3c2c32a868f003e3b3c809817d0126504c24582b51c5e0aec29a84b91e1632647678c7d05c23e22809c48b056a38bc15d85351e16466c64c4ed7987a2eb461a8ed717893c2e24582b5057614d425c85a7003e139c2728e2f07ba456432a8685202649b40be81c71e15404e15d853509160ad425c85a707ba45643428e2f0caa007c27384e51d9e49b40be8093038e1c848099412a4db0aec29a848b056a494e25c85a707ba45643428071240338bc8cdcecf11e50ad615a84a9274d0ad63e1919b08c6466c3b2848b07ba0aec29a82a709ba139425493cb056a1aa40b981ab21720fa447e88a324d90ad6900868500e223cc32282b51a220d64929519b8f860f7415d8535054e466c0388173035642e41f488a306ae0d6432a850f0a1a0afc929c08b2371466e3df876505760a9c2548f50a2a32e7c12b8bcc8917494c1ee848b054e22a447c448b87ba0aec9c6868b0b364544080801f0912122c32a817d0126504a8a8c2bb22a24e3415392b523360ae463e515185764e348a84a5192a20d2c16f8a50a71b1f24929c2bb0a6a0a9c2538101256a494c450874327aa3442929d2b50572469e47986450849099613293f6a3371a2495a8f5111421d0c688817b2815454695a82a70eca12bc0808f5191e60ae4322850d056a3444a1883ea9ce3011c02185fa889f4b2415c8ae3048e113a31dd2b50fd6191415a93f31a21113e19892c905dd0f7673882bb0c7a14d47a883dd0dc21b7c22787c30f723b3ca09444f87ba1b8436682bb0c7e18ec15385c5256a129c0808d11056a0d64a084425a5920faa1eed1510dce1b9415d863d0a6a10942278ecf07ba12e2227c44f1ce110968a882bb256a1b9c37282a70c7e18f48cd84252802006a8cdcd11114223ca8a8cf511ce20aec29a9151234e40648cd8ecf0f724f228cdd1a705764ad4253919aa36722a4239519b857618fc153919aa34f454415d863d0722122c9db8daca2a33d4473882bb0c7a1d943d69151280d466e08082b51a220d6480a51519ce21eb43b28f51057618f4a0a4f518f9239c2774c30f06161e7a738ce710916008415d863d0a6a126462c8c7d159e4edc4128dad1c96006c3738ee91ea24a9403582e10d52))) (q (q (ReplayFast.packedGroup 6 0x4b24a204ed784463c02765c78f289119c633887fb1535394692582ff11c921fe2df85b701c6394243ec2b9223608bc54248758b3617323c7c7fd07f23ea20dfc7cd037d19064608d3d1fe5173e010874126010bbe2c2864e845f08bc15b82ee8ae71d042878af68833141c5b14417951a19b454343d386b246bc9388016879b227c32088f2837f06fc40283d317de312420a81bf10ea220443f87ef175a30d461e8b7115e221643d088091fa6201c0c083cd083230ac3c0841703ba15cc9c18c008ae722c439392510cda51649438a99154632146918a4d142e1c0c6e3857288332fbc5d68c3d03e6105c5e283f7243d105e5f78419073211cc5ed842710fa2dca1e6c18117de2eb435583cd270651443c043cd8d562fbc624872716e22cd457887a11802105c61591ab0d6e1aec35e9459250e168486183cc882f1aaca1d43d3837e21fc42c88091fa6201c1e992b50f1d0f4e20a8c3d186a2eb462483d3030222c43f7872716e22cd457887a11802105c61592510cda51649438a9f15322a8c6428eb51a46293450b943f1b8e41ca227c1b50e05105e767878e87a705cc0c087ef0e4e2dc459a8af10f421aac6e58c0107a630ac35d86bd24a251649438a9f190a3ad4a1f8c5c87a705cc767919b034649e20dfce0f189222c420a8101175a30d420b8bc5045206fc2cd844f07a62fbc3c083f70676184c33f93910b9e2ab406989d106d50f4e20a8417175a30d45e281bf089e514c2d68c491162040461e872716e22bc43d09455259230ac1e98aad155629646ac8ed71b3e3f2c7e6805d13fe128c23d899b066e0ce4a20843b17b5113ea2981010d5651443c091ab17de46e4964934515c64fca0dfc417178a31244588415020230d461e8727175a2dc459a8af110b21e84600844f1d9630ac3c0866d28b24a1c5f792c127423d846ec8eb5287e39ac9f98c110b0e3a6c4b685e3194229b447381bf1e614fce2d09201150a4f562d0817b06b246bc6b383ef0dc60afc00b50498e860d5c82453a19162292454f8aad1f96371c471805d190a20cc50c907398ba15cc56187029d97105c20a8c3d089e30045e28c49116230d43938bad0f423b2c608858727222ab452c8d9f284241ca9c8c8e7272208245f75073978a30d461e872716e22cd45788aad15562964536899b1ab23b5c19f923920e54e462c094312592238c4738825084e4d4ca1d943528820cb46d693f29d9724942c086cd0c0e50248dc8721107a07b49c7444f82021aac227878123562fbc2d0920123724d144788a851cd72d8c5718507259123c61ac91ae889f1aac5e28c4911622eb42c09431124a50eca1b8825107620f4227938f17de07b41fb820922ae195c9d0444fa68a113a20bcc49116210540808c35187a1c9c5d68b71166a2bc442c87a111e2314c6568b9318564e445f793d5082e3044a2d8aad15562ac452c8eb51ab229346cf943f203a4cbc765805d190a2864735532f906212fc3c24e6b98ba15cc7354417a8a6105c2cd8601240225742e992b501e60cc49978a84a7ab32b42cd86ab2356180490085d301e64e9e80b8e70a723514c1a5840f28864d14286883b289e4e42478cc49082a040461a8c3d0e4e2eb43d08c0111e24e9c5f793d5284d516e5b98eaca84f1c9c4588859284e20c46e38aad1d6a516aa13cc2b250e1c9ca2c866d16e22bc4a2e8aab15623564526901d00ba2864a13545d8e4e30aca2c866d11622dc459a8af111c6239c4199449153e2a8c52c8a4d1429516e6e98eaca84f30ac2b986fea7ab30f420a8c35175a3124600872711e230ac9438101274e2fbc3d0945916e22cd457886ab23561adc35d86bd0b424f541e6806d0a0e19548ce93bea7ab10b4756c39917b50f364588727079a20cc756943e879b31744af8a0507994a1e6cf87fd250d0f364dd8c85030240741fd86a9153e2a643278eb513ca0554a1382af07994e9e1a58405274e4b04a218c6b07ce141c9ea8179057e1d0469f801aa58330ac6008c4911622dc45788859084e4d14473850d10763a6c5b193910fd2304425c92c11acd4e9e35591ab0b4248048dc9345288631ac28393d4a68b10f421f938ea37320ec2bb84c91fd123c62c091b9124a2fbc9a286d30d9e4e3c41e88f0a68b1604a1887a1287620941cc8bdb268a374a8dcc5812862103ca2191b90da61b3c9c793a7057e1d0c3a0911b15094f565b193d4a8b31feca10928798b649428dcc40f28860d2ca2c8c95245a4a1c542850d0e860b0478583ed02f246e2a2ccecf057231f488d83ed150a19145b15457a56a4b9a997c2b7265d48063a0850f24011e3e0b9878ea7074ad42cd920301f24e0a1e9c8e311ce20942139453259251041e9844f15c622841ac895d25ce1f942879014a8ab04046565453900e141c2be84b10d0e14ea1e9d2c9256a513c227833107a5513e95a82b9289e1fa2a28c67f124a4792790c0171e4115062a08784a89f19141f64a158e021bfc561895b142a15cc250851f0eb14c86a2092dd2641513679588d8a8971dfc2f15449a03a430aa23ca150ae5511641e832d087a49942395443881e0d2ca20c3e907ce05cca195431900e0404a184b018e822c02a1fc2551066492aa1ec5250eb150ee2c08925286e50e64048262a86f01c40f9919aa8670ae40385431900e141c340853aa85f00fc01e8788a85b) (ReplayFast.packedGroup 6 0x2f6c1a0909a9fcb1124225938e88f73c445f787d1017a11ec327815528622f6c1a08fe522770eb45e2509b8cda489a7f2cc351e22310c62487f117de22d405e9449263d11ee7888bef0fa21e8432b93a5075a312461a8c3d1e22310c45a87f10cae230454f84990e4e02f45e2833b08f632b460089cb1fca426a4e5d13b182111ee6248c35187a3c4462188b50fe2195c4608a9f14b236145e2822304560cec54c89e51542327439387d104fa2cd457880bd0f4230ac179899b08f651c465b919d213630449a085931262003c4e589ff063e128c2b78872a8e32cd457887430e8223f454284270156479c49889bd2385208641082370ee551be1208772a8db024c00f850902fa1952a35c12522ed51a65e68bb318be2e02507c905141d50f6290943ca8cf2efc3938bc0a8cb2444701546392224762967cf970faa1a1496754618e6a1dcc53282410fd6141ca1b44e1909e1434a1a8ecf09c1517e3fb8c769fdb213c7f652cf82da19427a4c72d0949189e31392ce88b31cd422c945f1146169c2d483a309ae022c313805109de45842c1880d0a621dcc1068f48a8bf1cd4452931d28bb48b425c90e6a8b71cd42d09201277e22948bb81cf024a010c32a82110faa1dcaa2ac2df18f9513e0a98bb8a1cf143c91690e70b9d512621388fc9fd31684a2484c922ea3fa29f0d3ef27c20232a24c0bd0b42426aa1dc68b256a3e5c89782df0fcd426e7c0909b277d50d62868af6a863111c47e542b8c022c7a8cec50d162d07c6327871b233a07c448c50e9802e00648748a4ea2af4cfc8ab8bd8996f141c65b533d8892112c872509b8892426c8bb44e18aea024c2b4933d1cea13840cc871a9fcb16842648fe4a7572fc46018c1317ba161c1a08998a6f722d49bd53a980da14e473a53919806304c6988bc6908f211c22488faa70f115404588f18b5223c269fc7351a7d0c5e5fe9151062d4d1e5a583f7253d479e45a93aa903b326440e91e6915b22b454f53458a1a4e42901c44b0892346c9c74f11817a243c9018f11199202f448792e7908e23da93cc34124cb0fdc54e5203817a112c224938f121e346a8abc3411425433e00c801b149d18ee31f863aa1371b840ea93bea08f07cc38f4d5d88a641240464d5ba70e34862cd864f268e17523b4c7410a1e1da2580c06b2405299e22094429193232446188b51fe5280637088f48df7112c37388fa89d7169c58044e988aa4c8c00d80171519105608e8042814f03d405342f3991e3274415924b05e621aa1e6ca79227906fe415885d208e317205ec05f189502a606d8aa880c34f6c569405f882a30d461e81bf1886209c393943b17264ea45e28b71166a2bc48ab87a1289230ac03087ef18de204c0c0868f00be02f460083cd17de22e4054932d1822434447185930b222ab45578a59193a33648638a668153166c413860112ba17442748e1b015235746ad43cd8b361a3c97381731a42499432983570a1e280205ec1810fde209c3938b71166a02f45f788b9079a162c2c684df14aa348c47186ab245a161427544df8e4e137a275cb71166a2bc435586bb0d7a1934327850d02da05c49c78a8505e207e463043cd867622e486890a9133229ec50d88690df6317a05ec0e103021fbc3938b71166a2bc4314817324f23d443558bdb079a30442c38c7f1d0202f451443cd8b42359c3299345213501868ab810100c2166c3448ad319be4d2c28393da80c3512461e81bf1886209c39393a9178a455c600806119be2fbc1e6945489bf33645548758879b01848ab8cdf079a01b49a543cd8b4204048ab94311a6a141ca15865309be13aca1a4061a8762e4ca248c01020230f40df8c43104e1c9c9d48bc522ae10543e8868d19321a3c86783cd1a6a0cbc0818bef045e515419d88b90cae2dc459a87a10b424804a278a8517b602ac6348aad1556274488680611c0a2aa2867d43b172651246008101187a06fc62188270e4e4ea45e29157082a1f4432b868d19321a3c0818d35065e0f341178bef219e2f6ca279455a65a3044a28c58721a1513e2d09201289e2a12867c33b01c231a45568f6113a2433aa27c5a106aa049c9df863f01a151268919156a56719ac2df487da2c2160c2ad87e482cf0c2c109827a817b128419c87270b0e434452b8cd904562aa449c8111017a262c4b681671bb206ec55688e8879b102c64c832f079a21f43a092b2a1a322e485490d0a87710540df83b70fa150d68ce85f8a86323648ab542782f6023a854c8b9215102a63d080a8a813186c2e640a9955a2abc52c8eb5193a02a2053c59b014d4fce07a9088815321a42b587a10e4e209c15a80a89ef71c9c4138cd914aa295c66e8a7b0f0a3dec43453a9837e10541d687d0a743160c2774d2186b205ec88d83e9061a0ae421f92b51a414e4657b9456a3db3a045ef436386c61d7251ec37d185119ee02e8a3d0cf5455e0df841526bd17d630385a122ae1c6426f85f523da193a7c1cf8327514e0e340857b0e314c065ff837d1805039e607837d182502ce05980e6a423186c90852c1900e10620dfc1bf189549c61ab83eca4cb05cc329855f24c944e60ec9138a4cb4d141f4521f861a0fa28dcc32d107a499273ac64d1cea1942387c70f03ea4b3a8d7c58717992ace00d8ab2a3373f4c41e9050a21b295c4e7910d142541ce1a8843b1f9b)) (q (ReplayFast.packedGroup 6 0x13947c7937d264a19b46bb87f1177a49e45d244e5a40a0e7466d8b2b153e274475c84e51ff2414c12b8b9916fa0fdc71c4fe997f62edc5ff8b23173d33366668c97992e3c7a51ecc2d184a309c51e8c2e9e3f0ec41dc934c9ceb31045748c0d266a161c84d85e30936422a732cc4d18264cdca284cdb873a2f0c5c893e307ee038472a4cada6022fea64bc0d912420ec41dc83a5077622a464b8c2d184a2f9c6178bbd174a2f4c9578b0b085a486a64bcd4b192e32b43368cda81fb03040cd80fc9c1729943f54d5b8a7214c44474cdb873a325c3c09349176a4dc46968b82995b313460993d9073a2bd459c8b75186e31345ee93370e4e4d748844c978f022f8263ccc0317c230147158bcc8d0724543419154839b1a0c4688e650d06382c69a8cc70a66073473a48a98f022faa0a5cdef0b6d03660a5929101b117d62138c8c81b3052c3e180d91fd230fc5f58c791876052c3e784e598622f045918ba881b3052c3e180d883630e745da93e9179103660a580d90bea335478f81b1029603647f48c790f9e13949a645f5829603647f48c790f9e13949a6915718f23fa40a587cf01b213949a6916b18f23fa40a587cf01b213949a6861911521fc46569205116a4f341ce872702961e8448583bb11f223d421385f5104a195c64b83f7153a231c5cd8b7d153e3ae46464c97873a2e645d98eef192e336a656c14b18f23fa406c87cf09ca380c9a648a98e4e166c3d08bed181e2eac5e182290676242c70183bb11f22f645c8842727f1139633f8cad09ca3ff469b81c71ab517d69ac8d5a81b3052c2fa80d90b4222a20d8c90b219103667f492270bea31e40a59157029645ac0a587cf240a0e743d081b10fe24c7448588f911ea109c41287f10e4e1f3c3d088b5279a161c9df8ac513362664509861f270600b44f48a9f14aa298ca1b8d85285e0b1477783f71b163a944638b45173619dc06c815d15514f365dc8ba124f22f3a9dfc5871426298c3c3909b255d4c765f08bb7173e49e45e641b18e4e2fb445a80a50361489e2fa8e03029517d60a587cf0be944469df8e428beb4c742fa4f6597e22bd459c8b75188a30dc6018baf189a304c7e793a506761c9c2c3935d215222744cc8a631556275c52a943f265e44447b290c31c8223ac364895a8beb3fa463c814b0f42489c9a689230bea4f345f88c3718062ebc6268c1317ba2f1c9d287270b0e095c8548a6324954f367219143277f4b4461c8bb116462f228a1d143188d4eee1be8143177d4c760a587cf26394e96622882718994e8604993e4a7234e445ca53418a72208a98ed22726394c7e3f89278a63b31e47f4865725a22f249688c4d17e630e49f38bb0a44f0e940a54f7b986e31347e78f7aa447090489746f18e721bc28cec047011e4e82454c60d277e17cc45490c89edf3dbc4604e439c862fca8abc90b11f223d4427933c83632eac5ec9157036145ae48588f911ea1124225884f219f005c867513b830201c2701c90b1c053fa61d8814a9c874fb45f64c798f92052a497c99f1339189e106804489c32a7c7d4448b803e04aa23dd3df17c111664278fe4846f0b94174847281b30d043938587132222745628c8f0942127c3c2878713e612fc12e8cc101b231720fcc59b0d12390a0a5c1f9017a118c0fc8735271a3c4462180bd0f4231240a588a30b4e166c2d085a918022a1423d8bad046e20944278851271e518c61584590cda189c13c848b04721f5c10d4237817a23d423388fc829b3ad43c5414b83f24e3405e814b245a31b4327864d0a0e0534428938f02ee05b411b414d817a052c32685070c9e31b491681f90e6a46747cb816d1b2e4e3a0a5cc4903f21cd49c68bef1e2202f43d086570296213c428938f08f613840a68911259e51843b98bc5043a2b720a6cbef1892213c428938f175a053460088250cae1cd46218c2b28ba4eec313cc1117de22d461e8b71166a2bc45e293c506762a7c5508f611d6a272c64e8e7b194239b4866872d2052411463c44e190a2213c9c6945a829b195c95a912f043a090456e8bc4829707e439a938d1e2202f465b943b08f624bc2708d97271e112c37d891122ea1aa4a2e81a5033e135c0ed8627029605342774d97889223f2270c50d09c24f32497c0bd11ea24447f4447b8f8e07e21cdc44b11f908de5428071046e44ba0fcc47b187a30d43938f110fa22fbc62180bd109e21449c78a0f189207e445a87f10b361684a318c01182230ac84d834106762f6c1cd8bc483f302f423d884f10a24e3c22581af104a30f461a87271e221f445f78c4316e22bc43d08c49116a1fc4497922d0c9e19340bb816d039e141c3ea8a85277e488c03881f918222f6c1978341045e0fc44618a9f15423ad4913899a925f30d47888c4917de11ec05e884f10a24e3c41287d10cae44ec3d08f1118861fc445a88c1154232744358c3d153e29646c282cf10d23ad475c8f61017a112c0d7872716e22cd4578833b04464c7449793bf023e365c615810502522e4c600856d17b645ac9468384a63b1fc44608a9f1d6a2a8461e872716e22bc4608920b244f0bcc3c285931e61365e05e87a11b2e50aa911d31d244502a607180a888f702f4507847aa33b4fac9f0938e88f730f461a87271e222fbc62180bd189222d43f8847b0b36168447a88fd1802304448884471856) (ReplayFast.packedGroup 6 0x32649a5470798562cd45788c490cda0fdc397872d0e4e22442c388c5153e2a8c7b08a4d15ce34fc650892b132627e4383851b09492d1e0938c01168e2fba6dec57d1b7934fe071866f0b712d1e6158c110b0e30f45b88af112da312470e8a55143647f442c8d3f14c6489c2318c51186a3b8c5a35227989646ac88ac82721a13b8e83887f5190a445407185b89a7f42a469f4b478b0e2cd45b88a2915562d1c67c8ee318b91fd63fa822b19b13b8e85f882b18961e1c771825d17b547f66158c110b0e25b46248e0f188545a62c49168a1431e94850519d9e8e46728f4c8dd26b5424645b9090954f0ce455351bd8dc64dba467c8cf1f3d20563df88149b5316248de436f867e0dba500c84914021cec7418da911ea1bac8f451eb9092242447a86d10e761b6c47b81d923d302243cf80a3061a1fb4942852d12c10b4e3d282d2a0d341a48f55169805247a271bcd7522d1357e45b8e368a3b357c28e5141a23a4502792c8b91e4947ee45193c2a33b22d48fe43d382f60f4a7afc03f1ebd3d668328f58919322f44644ddb80824672104c8dd04111c4e25f8dda8e1f1c4c38742f38f460bca190c09f06412bee00d8afa919f233c97651b9874a47ea08cc35d023109663978258a1d3006c87447158e2a46e290dc6d3259d481e39a943aa4031e94a1f4a5180de29428f8c1d926cd46f645992e8a337008495350df8cb249227ebc6e11fad28ce19d8a3286df16341b74e1f9c3e437a7c1c8a31f0545ae30b93f2a2cf01ac8cd4d5d90a235728abc5a72401455619d92be9b1722d46c550fd8b3e481a734c73f1cd1434e2cc927e996b1ccc65a50378e8640da423c90f108d208639c882090eb1a2443a4977923a25da7bac8dd26b93d7624491bc9caf0bb48f84e1d8676266445c8d3f941e312a5a3caab14521ae47e0913d1896044c7718bda92db0cec33688b521663bfa383c58718be1bfc38386b903c9096641582590f0d23b64148c5c8723200c69f438f8e6a202c809876e86b72ef45bf8bb3021e25b2177d33f181e2e4499890d283e323b45eb4127a5220e4417785a1168e182470e82ef07222d1c30485a10bee07c41c78127054e22920f8c2ef0b422d1c30485f70722036492f8735114a03241ad82110ee21dbc26c880f1d9e07c25a3c2ef0b4203641d283b10772395c4548f5d115e17dc2f98921020a12ec9349143276a1e044138bcb173a095c3d38b469ebb18341774e5781b2242c6a54e1d9f063732177c3b105dd377e2c98e56999b3d1c33686b71abe40741e645538976154a432c66d1a4e35645098e6d21fa1cb439780d712550bbe1d282ee8dfb4df45c7867b92863bfa177c3910c520e7417786f907761bf45f88af516ea300c6098bc717ba2e540879157189a4f648f78aa713b60fcc1fa8d271a624fec290867a8dfb0eec1ce8e1d10ca30345fa8be3181e2f3c5dc8b8707ee03841b389cd1a4631c466681c90772109c37e48659c3a0eec7ae90111ffa161c6ef8ad116a22fac5f98bb517da2f2c5c18827021e0ee45ce87a704ae490c4ed89df13c23ae46938d59191e267c5568d3119ce48e47ba8e8111ca19d44324ddf9bbe0ee40d84ddf81b20eec7fe839d1bbe0ee49f44ddf87ee1cd41dd89231bbe2e5c24c80e10eda44047cb865703e6187c38e4ffda0222ff46028bb7179a2ffc23d8b85104e323475d88e49ebb0eec491839d0392518c47a84270892213c93a8019002e4d1c00d8a5323a62a9c5464e1d81b231e61dd8735100634fc3b6861f0b0236841dc92f885df0bbc8ab83b9269d0bbe1c880d91eba3874808873505de2f845f38be318f22fca177cf5d1c3a0bbc6069377181e2f3c5dc8c15104e4dfa177c3911eba387439a901101b20bbc5fe8c2718f23102177c3911eba387439a901101b218a48aa82ef0b0e31e45708b6117a630a45de8e03904e10b44728aab13ce356455683f71c5619dc33a8e0298f3161c33686b72462501463d42efa02218a456a8b5517f22edc5e68bff08f60fdc6f5882718f22ab455586570ce635644f38d3d21fa2d9c4c289b902aa0bbc7fe51558f0230bc6028bc90cda3bfc54f8f611a620ef45cb508ba116301270ec39d121623e447a844908960eec4278e1c9ebb0e741c880d91eba44461ce873510061dbc10e83bb07721e045c18be11fe64d246968bb4a1db138c447508b97f22edc5e6847b170a37ac75d8c8c9bbf30145e48bdf1bbe2e5a7b2c9db19193d7649088f9108e346c22583bb1c3b4d1c00d927525f6006400b8a53082e004c5464e0399ce34f4720898513723ff2666d113182913969db8e0a88cb08748b3439181b213946ab8391187e13948ab8c4d26ba248c61b872717e23d7462287a3074a0ec41dc93ab178e3d945d789cd21d90e4627280d91aae333427280d908ca30c45f48c33072230e41d883b9277511962728ccd01b211945f583911c85119623284e5199a380a6efc34107ee377a701c0d9072231041d283b107724b42232c3a50e4e22d42728ccd01b20ec41dc839d0722380c0d8889d2222275c5858baa8723248c30f83bb077201440e48e1d28c611248c7846509e615d400d83909ffb3ae41a08b6713360f240dc8b5704ba49aa701d33f06fa2ae266dc4bb0ad613b2666c4e5192f247c7ae44e5992e455c64b890b11f2109c7018ccd07620ee41dd92051fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33247f292e6a0133124615924718853e46487920311f139964059013071e4e343b948018e6a200233dc15d076219ea666cbdf17622e5c7928257021e402233dcccd2522225c3928891024e2ed45dc8bb7177a519c33d8bc70cda1f0c9188707179245cc63d4ccd824e1aac6668bfd181a2fac5e08587252230fc45a8e6518820e7c5f58bd7216e4ff2666c3b119993d06271876c9c073d842dc4ccd824e1aac5da8bb9177a19ec5e18e03179222e441388e3155a2aac5588d59149a4a446ec8f61176e2f1c666866d24c1380e09387078dca1b9c4859275203e2d2a33dcfff0dca1b9c68c8b4a88b70d044978e8082bb18a40ae8153180230445788b71187a2fbc2c3845b0da61b3c368938f1896017c45c867b0e4e30d44bb8c490dfa310c7018aa702851bf6492832d100620f4443467b8da2312c02f8c11187a1b4462586d30d9e4e3c2c386ab0cf64454621467b865a19ea22dc15317de30f46088c0102ba1bf43928727186a116c80c87071016383c567941327924cea22dcc351856161c5f78af10d560d742318c490cda4f147a0845b153d2ba6428890f065a200c7c846fd82a630ac5f78c011822161c61e8ae90dfa383c9138c428dfb1bf46154ae9941e30442c386fd92da31220a9c15d0d56054c36886fd112222645748be317d62fcc3938be9124631e45f6882711c62ab475c861f074a350c1dd8bcb173a4c645c14ae98da21b3c574910f18812ba6574910f9246187c7fe8e599a86050a574c7271246443c61c46fd82ba054c36886cf0d561bf45749291187d2ba65fe8c0d0b0e3ff45f583f7188222e419d8999153242a45558b6915d22cb461d8d3d21a2456c91c8ce711ce149441690c28dfb05740a986d10d9e1aac37e8bf325223dd49a48ffd17da209c47183a5155a39644cd46fda5220cec0ae81530da21b3c36986ab06ba1bf48888c13189a161c45c8a1315563ff49d288eb074a4f62888c35d0da61b3c36886fd1ffa0eec1dc88b507ee0cec1ae8143157235a49dc4ffd87761f247f6c61f0b020ee4028920c8dfb29746018bf50dfa0e941dd8ffc98f31ef463c46fd865a1f2433dc83d1ee5054e0ae8153252219ec6068bfd17d60d7461f8e6511520ef437e467b91322244355835d0e4e19ec9489111162a2f8c5688be117ce2fcc5f48ff32106238c4138fed17d9444633d835d1fff0ee43c04fed874a1ef48884edb9d3e323233dc6e50dce242c8fe91ed2522242c8b287271d0a005c00d801921ca105c527867b2296294a22dcf611bb23d7c2f1415382ba1aac0a98b2d184e2ff45748c0d17d6161c19d8e65188222e4854899b133a291c5558a9f1a6634fc948845b20d230fa732c6e50dce0dc44858e8482a70574355835d02a63ffc7328be3182a303c45c882711c62aac6ac944f2522304a732c6ab249239941dd8b8325223fcc76d4e65a4923ffc0a986ab2522161c7328fed185244546174e65a74a3992924cfff02a60d749d183bd25220d7460193a307523ff27ffc90b0dce1b947ff91ed9d0a4a7a7ffc6e50dce47b41dd8ffea3fb3a1497d4fff8dce1b94948833b23fa304c9bb8b8707ee3ffa8fec90b23fa439499e901ea3fb161c19d83f7116a22744eb8fed1c722e2a8f6c90b22cb3a1452e41539c1e1aac0a98be317c23fcc76d915d87762e0a76dccb31c030e945e5415387760d7470786ab1c023b6c1d28152a11734c45cb4153a11630546098bcf02a644266f18b72a117422c5c58c2d17a60fdc1c6508b86763fb457a8b75167231349ec8bdd117244227f6c58712d93c968f68b969db72fd484583a90f01380635586e50dce346497d8a5314ba38041d291d29c030e341fb8e0f21c934662248d1894bb005c00d8a5c9a33241c9734b47871a34646594a5d80322a324e2c7c90c4a3452166c5330b0507362c884bd14b9057609380d9187a2d1c0ae81cd18862fbc3148727186a25dc624872511223044600858716e22bc41668c4b1c0627145ed4aa787422f6a4e2c35d07424d5a166cc4317de2444a328bdb059a07d48ae89110d0a3b3c7cb8fed1fca08dc3b742cd87ee0cec6088c010b0e2dc45788b9301c238e433d810f071a2a9c4e686750cee2b1c2148dd50ff245920e6c7250e4e30d48fe8c4b10062fbc4bb8c4907ee0cec0e689d11e4a10b41048bdb04030e845d641cd8e4a1c9c61a91fd1896200c4928bef12ee31241fb833b182230040e682011c022e4a0e6ca1b1ec2279454f81cc82bb2d1c093815d186a25dc093815d186a2d1c5f7833b182230042c38c3d189222d41fb8999113a266c54c89cd138a1cd41668c4b11861fbc0e642cd8e6a2fbc19d8587116a266454c83f712222fbc45a88c30fde3fb47f288f8840303846b68edb06d507365568bef07ee22d419d8b3516e22bc41ae862911864f1491c8d171e4a19d4861919108620b5c1668987040105765a3812717de057448e81cc82bb1d1419d8c111802161c61e8b3516e22bc462488b507ee266444e89911426295454c8f57138a323c514924918864d7c62887f128421fd446394650cee2f6c64284df19f24a34088838b04ba362c0ae8c5ca49330046088587133227344928e011c722e4a3bcc8730ef221ba8fec803121a20e470ec58111092d1e0938c0117de30f460880d906ba2d1c3928727186a1c1c231880b213e1e043b684b3047a) (q (ReplayFast.packedGroup 6 0x1dfc1dc93988eff19b42c388b10efe2f046188c3b17ae0ce43f8874d24a228a45238aab153e3d8473a477f916219b49a1877f18662f0c5b68b3115da3a6c50a8c7a8eff1adc458866d104e0df463d8ae516522efc19c908289d30a5433d8a3d00be0f0461f8bc7186e2bd4626933716ea0e94432912908070ce42c38e811452273c201429587620a5220bc50d26d2194a14ace0d00be0a5442c8921082e0e2622084e91a320e2468d88f9216e0eec355864321ca2acc529866d1965105e14a805f12420e943de8e0d0e6a0e44887880309323c2c3b783b915760eec40b84a92592446c5408a87082e29743bf8a8c950f2acc3bf8a86882f161c39a88030ede2aec3f38825043a105c3368ae71436348c63d8bc9172e2be619c8d2c95034394544877f887e39aa20bc5870e6a200c3b78f0b07222f745ef8d7723a622c435b9231087e05e463d8cf907ba209490442959c1a017c1d282951216110403290b7159623e45a58f6d14ba439400d91d3002e1aac20b90ae852b0e94706829517fa2b545aa8fa517f22edc5ff8c03173e30145e69151104e1e9c458833918f6404c556843508663ae475a9243219a341c3c542959c1a0e9414a8bc118822f5c9be933519660eec5c7429580be106496487350e8a0a548058d7928822b8c451833706b21dfc5e48c2f15f22cf4540866d08ea143c79f87ef1f2e426c46081730e5e2a7c55186551ec229343558ae719421bfc28d909c8eff017c20c92c91af251041ac88a315c60a5439a877f18522a1c413850f1e7e1fbc7cb81730ca6195432b86ab1dc935e61dc900b052a161c02f83a5084e10fc21e8d79179230bc57c8b3d16f2311c5ef8bb1246e19b419c82570a7a0e0c78989db153e349c50988c12472339c650872d0e5e517a6bcc05f087a10fc213900b0b0e0e943bf91e9177a2b845928b6117a62acc55683390a7a3c4a20cc4191af1404e75e91e88eff402c14a873500be47b4213877f1cd6404c386477f8e6a0a5480591ed084e0ee402f8d792592510419b83590efe1fbc79f91fd011e023455d923e8eff1adc336909b249a1dfc77251fd8e6a2b628f6c66d0b0e47a43e19230a02705cc7cb48e98e6a0b04119841911d249b26bcc735101a141c6bc93692825402e14a858700be0e9439a8895156e22c45ef83b91762095c80588a306ae0d64540850f1e7e3e5c0b986550d560eec666500b8e6a402c1608419259251041f681731f2e4e5a20cc80d0831402e45883a517be225439a8e0d252635e49649441084e0e0c4ed8d2715ce12643e190f091d33e5c9649280852b161c70683a5189a4cdc9d28bdd052a238c5568dd91d0244a214ace0d185a017c1d28bdd274a311459c8b75266e313457a8bc70e6a0a545d788e911460d5c1ac8a890a1e3cfc7cb81730ca6195c65983bd17293cfe287940712790a56448858704ae1e9c80587871e7e043c0898a6314d229ac64784bf1a4e29344a28aaf1a7e472490b895b052a0c7472048e99c1a4cdc626805f0f8a404c7cb880d081205cca2083ed084e0b043ed88e92526194c55686571ec20ef49c850138e6a1dbc119823d252635e49648071288247fc0b9843f21ca1434567865480673d844cd85b7068a0d0c0194ef7981a095c60791e9104e1e9c5568eb91d6a3bdc1c14dd786961d0c1609013261220ec00c817907da4b04207411b8b0e375a075c0eb02360342809c83d057e4c227b6c06500324c8c809467b8cf62ff2665c8232682332a40bc8171ed9463639a834b04724b126bcc735101a141c9db94131af24f24280865502f6505a8bdc77302021dba8b9c0651596404c97d51658c8a0faa7c4c33d2139190e043801b22ee474c7c48642a22334c46b681092221456e25e93ca852b2524720804b044a0a5288ac33917bd4446335909ca21f1ef4400438997860e244838d1b169642de373845511f113a61c489071a3613a48c68a5ca127078c3804ee394ae349c771501f807e00ec01e8f3ca033399403290e51abb115480940659aba0d640bd8064a02705e438680910dce4e1c804c50f0575357642882bf1aba1d047fec50f0fd939963728acb0a1a213c669936926d6195425c934107c61fa2274c45309d1364e25c9340903b244c40e8d9299f3239c4718427104a412250acdab0d6e161c38987270672025c4cd89990ef610cc5248a55142931e63a0917a95d3039c6054865a6862f7233dccad180906c649181270da219ec63c861f1a860e940d8467b824e1b445e48bc10d9e2efc7fe8bc306fa4a445e34463916a22e4626405f82ba19ec6008c11187a2fbc5e28c2b0b0e118c625805f235622e443287250e4e30d47328c490cda37d49188a292896238a432c67b08c6312c5f7815d178a46ac6088c010b0e3ab437dc8b90682424a231c67b02ba2f146088ead17de40242318c3d19f21bec6218899189230046158b3516e22bc41d68bad10ca2ba26fac66d1a4e35646fa8ae690cb095c45a8587021e21944ed838695d30ebc5c9445991f2116447a46fb921e20e41c886fb15d24e3a67ccead180230ac5f7900908c6312433688b50b0e30f459a8b7115e20d045098999029628a45238a63153212647c88c4321363d1c80e87ef0fee1cd43b68c85075a1e845d68cf9037e374a804cead187a283c1a08c350e4e300462488b520123e464878f911a36) (ReplayFast.packedGroup 6 0x3262667c29501ce10fc64c87b901cd33162d385a90089326627d8089199e1e6250ac70707a520762d48d24852b0a5440e88f101ce1ecc39d8a1510821e5c2688cc4942b039c3d98a1506ae20dc3874a15903a039c3d98a14808b0114023879c942b23c45678c97106e3f4c0518b1b02e64d9469c429581ce33844788dc9142a3264706829498cb13446324e0d9096412486584d11635326650a80e719c2326467087ad192e20347cb8fcd02e642e445187db0ca933861dc88ce942b039c6e48ce11429372639d80e6942b372468d8c9501ce2b3c59585a701ce4d940238b1b272628526e4cc9501ce48b4972840715c601140238b1b011a4e4c3ce4d1b922e3eca14acfeb052a364a670cc95109648b4662d049011d32666c987b9192f23c45678d7f003600640238a14965741244268018942b4c545bb4943898e466a387c79904da084ca1192b68d7f1afc14ac68d258e32643478c6f05720a5235fc6bf11464c844088507281e236235fc8a5285a331440988d889f71e7486287968833212c13f4127898e12a427540e781ce054c3688f6b024d06c6037868125c9054e07381530d9a049c0958a1482a7039c20c8153076206c220cc0e708320eec3e48fed0d9e458c64b44198762039c4918ff10c3e0e9427d843f087a106457d86cf0aea4e1220cc43d087e109c491861f1a86383420c86cf24ae36b491b8019002e3c841b890e523a60ce401182571162358220cc419231d14de5958b9489f7039c491861f1a86233c6e48d1b1caa1b3c57d82bf1cca1fbc6bb86ab1cde1e841d28ae5150e19ec1e083bb00a2250c32b85371142228c1ab940b0a1e194c3f683db061246cc0ee84fb09761c3c24c933927322cac57485871cee35b227dca8715ca1afc9cc8b2b15d2043c07085870bda13ec71946bf987e30dc99c8baf1f9e1c9c2da8ce08a6f3f3463c857b0a6e1afa732cd771cd631f4a054e5581ce39bc3d0861f074a248c6a188cf1b922a1c1e088f127064b247e68ae3281648b449e83bb0cae1fbc4a1c67b00a239549cc8ae91656250c54d4e55987e311499c84991ef537268b180e69af31c1c88d8357011935de1ac8dc89ac3209c1eb4d1b8da62b3a68cc8b111ce341e6f18fa8999b1cd415c8f970fd532268d78bce990f22c49294ae995d230325b4c3391c712cae5c78b9106fa2e3220cc4190e6a1a147678f97057245c48d34b1f9d9e4b92576c77105d61db2572cbdf10ca2f5a567c8a902f223c4386808a915302440499008825724547f840e781ce168409586e1024e183458f85f70992432447f88a900ca45da566c44111f122a60498d5c829b2cac9f1412b81ce04ac09386df0d564a447308f1f0c1a0eec3e183a507620ee48a188a9276a1e0402888271eea07a45ce8bcb0a3a2ab412b87a709760532543cbc117922f1c9338bbe950301b4035882294bb0c4c3f648e995ca2ca45b28c868257039c9488a1511d21b8c30683a50b4214bc1dd812a942b18342d085f30bee1324262852f0b4239c405f93d5087a0f4a474c6e30dbe4f5421e8016919f245c4678fb28eff12a48784707a43e0fb2153c5f70be6047426282a71d5e40aa095d02b02563582297c3571fa9147627a84f30a5e160a274c6df0dc600648de435b85d2092218bc60d1a850a568b288f281cf017c14a80e70882190c8b940e7852a039c1d88bb881cf0a546048c1501ce383c60988b110b2303418b8c0b0e4e2fd458e83a5179e0ce41dc8ba104521e949438257221a26c45318aab051e492c9008fc310620c82073c295062e302c60a8c0d2522039a18bc3b1052a38345fa937700be0d6c18b43d79d7a23921c8ce5511890e266f78c5e86b71ef439a839110060ee4785876f25f62aec40b843f02f2109218bcc151c1a304c45883a508322f3c1ad8fcd062e109c77b8ba086b71cd460a8c0d181e209c451835706b22a3c2878f3f0fde3e5c772817307ad0c5e20c8735181230544588fcd11d2109c21f843d23d24bec555850d26d2356492887ef159e4a2214ac3b109d2383c490885900be0e2414a84e91c1e21641d28317165a2da45fe8c27178230c46208c3f26fa2f5c2c388b106721d344ed8a471556126c63d8fc31fbd0c5e27483a5052a383c1ad8ad516aa2c647d28bf9176e2fec6018b9f180a2f3439387a511621adc19c83bb062e276c4ef8eb914ae323c5568eb11b3e374c7e190a086b713a41d282951c1e216402f858706b62ef46448b25184a30bc6168bd30e4e0ce450989991362276c5318a5507722e9495782290f4a48046cf828f07064cbc21a832086b7161c27483a5052a383c02f83c10e0e19b41dc877f06b61adc5e48bb117be08a419c911686b719b439383b90b0e21641dd835b142a22c452e8339196626644cd8b41160a286c54c851c94bb161c45887130e4e19b45a68b11159a451c8dc8b9b1d36038450d8a211a4e3d843d28dab023633744cc8cbf1ad6291c7589459230612f419f82d286b72d245868bc917660d6c5148dd91a4e356428e4a15a22a33323bfc66d177e2f5461c86b71966454a383cbc7186e2bd499b83bb0e0d13a61d884e88e0f2dd45ee84031729190e220890b1f660ee446744e9852a017c94884e91216110447c8e6500ca406485b86ab0e0e2acc52e86430cda32cc1dd8a5289d30a549488a3d0cf613a402f83c1074a))) (q (q (ReplayFast.packedGroup 6 0x37447b78f7105e62744702851b19053abe6288c35189230f49e2872711590e6e06682a11b2e34842cd8d9d07364e3a705ceb92485348606682a10c7e365c3448b2799f63712533c2a10c7e365c3b386890d0e166c30d85d3164e36742c18d21226e299a6cec0930a1a478a690c0d90b0605449064b2799f63db46ae8fd494cf03642cd861b0ba613b427b80ed028e37242fb84d68c7f0a842cd922d0c9a141c31f940114ce4eb4690417d812201940be463f85423aba159c4d709d90a867f68b270c7a0a8495a868b0e6a481c7cb912f10a2382a150cb271b3a03343728b270d0e160c95a86e1199221441598b030e76124478f83a1204e18fc2768449054118fe428863f0e862c0a6cec6870b36186c2e980ed1ef6214458187431b392c9e7f686e10b362c9c7f8921116022b4c9ed850722c23dd40389223019a0eb478f4265811a0acc3a1834d04c9402e036806b162e208c28793fe9fe303347f88cc8a0131f1c96c4ff190a23fb42cd8ad327b6143c06980cd25961b9c37290090e6a2294061808d27de1fbc7f850099fda2b4c06980cd2596310c5e28bef186a31243f88a32964f1cec4248e551fda2c9a7f8cbc517de28cc6244b2790921cec2cd85cd15a632949ed80c30a1e023410a8b269fdb03347f5c06519912bb63d7873315d93abe2cd94091d5d3f7e11c91f69fab006c6ed4f7b8dce1b946b780191bb53c2e0f08f3a9c4b3c2c7124f75891a408a290c5210a361bfa79fc4c7092d3c7e3e8805109e13c2e39e873f011923ee224885111f53bde3f8937a9b8b35749c74b2ba27e166c04a850d1656023c3f4828b01e629946e24eeba45a1934327850702da3f4c9f54ed188963e0275ec73515d933ee427850d19a633ea757c59b212939f63448813283d365e4288d96839b1cb40e64e778ad639f273ac90f11f107e648281f88ecf21247c6873b256a50d473a80a38896028a080c767020139d6224928a9207240c0fc4e6b921e4752732d02117cd395637286e70145319639e8c65003538ce13488ee9c4f09a41c042df8696254420682df07d9369e1a993289b43368428e4d9d8b3617342e98687160603b43a08dda88af115c47e4d6f8dca1b9c00d4d659e62043c6ce8c63248533ee2cd8cfa99fb29646c24cfb8dca213c28693450caa1d04a134c918f5237425b7c735251d2a3e407876e948303b42e9470f953e35646ec8b6f208518fe2cd863f1606171c450874101a202320e4ced110e903364858e27019a47540e485098036005c04380190e1d07263728da6819b242c28480cd1c4e242c742801681f71f0c67d40cd819a4b6c713890b16261cd43a1874119223a145448a4f011e03ec47b8441147218641d88d431e422c8c93a40fb8e821d0c04781c90fa603ea0e4c67f0c2a1b448c781c881f7011c02092db0b36186428e8101077603ea066c90b1c4e033474280190a131b946b740cd8b362294713890b0a12033474280170dca3592284ce270b362904372808f0a123dac8f14a418b36229496d8e2712160e945898e8500360dc48728a8f07722902547d1d30776294c00d91bb151e043c19b8257070e276c52b8cfd0f86433c87483b11d4a2d2a07dc3b101f5389e48586e723b1383642691e09b93169c28791e2999721343f64b2b8caa19340cf946c8613039c08183090dce11547c6481d92161104741430981ce1ee4184470f808e2d6a184c10306121b94073870f103a019400b470f8e7e0d5c00c932310aa1c3a40ec10306121b9407380650036011639d80448613040c0738ccb1b92207459580e70f5a1cec1848dc901ce040c6658e0d1092028a706c10301ce214c9b4808f18ca393c8ac4dc981ce040c66585a902f64f02665c453251520766658019103a039a665c10301ce1cec0228ccb19324a2c00d4ccb90a613443cb4309820604ae8f580e68207039c39d812b01ce040c3d9830902f20764665870d1989332e095830901ce040c3d983b903b205e40488f43106e1c3485345ef9c4e0062081c12b061205e40ec870d207a039c3dc812b061207640bc870d0dc61b4c07381031b9a0d640939014820704ac18486e303b205e438680e719c231ac0eb86ab0bde022c1ac80d113de3f3468880d3034e0fc42838ccb020624d43f283bd0cae38542988825255212ec6e48d25180a046c60a4dc99806046c6094d2591623bac47145ef8a1e04ac18480e703b224d40bc8091098e1e7424b853525924c441dc9218861304ac07385ef0b4e16a42d08309202a207437a4b2b903a00622f7c0e702560c243dc8acf09f61bd426985ef27ad0c2607387b90d9e326427d8b2b0d9e0c22567c5630ace1e5a187c7b919310c26184884d057e1fb46bb850f008d0c263698dad002e0112183c309060e1e6214ac30b061e1e62095c0e70e76039c14a8acf0255333e5df8c0b17aa32345c64c97982a2f245ef8c8d172d2c7e602908b18292b3e40e850d109650d49b48ecf0c9904ae14a80e7025621ee48f87b31c6906c615c88090fcd04ae07387b901ce0a5409581b11b9221ea478c4d90e3521ee5678b2a8363039c3dc82950256039c66281b1163e21ec64c88f1192e0114407850f0036213458b487b81ce33144548d2501150a56073873b199e039c14a881d8a1a212c6694295852a333c9b4881d114a21ec0474ccf81ce1cec6674dc9887e) (ReplayFast.packedGroup 6 0xa7e61580891802283c624866d05422fbc45a80a3024a01949c7829f07322f141fb833b065215cc5c9429f824a4e3c5ed85e51f22115c25d8c2b011230045078c490cda0a845f788b501463b44412829e8bcb0a845f78341024a4e3c61580891802283c624866d116a028c2d0806506521cd45c984c5209a17165e283f70ae703841c8429f988630f461a8c51053d115e05180651f1a13547f243d3893216fa194c5a1064f047c7a640a381120a8402f88490e76028c28694350fda2d3c265879e81470a84032808900be1cec09280a2861f3d1c9fb919c83f30d044f9915b1bbe07e4495825d085204441c540a39f1a212405142f1842609ca149c25705250a86092806501120a846e2884f0a1a334c9b4936b0caa12e40b9817b00e20c9c54242a185e24e3c4548455061e0a82193c741196d0bc642782f111e90c3e0bc870d0d7e022c3ef8d7685e31434669936926d650b446582b90fd10ade0b283ce856720fc7a9417d897e05f2150c45511f9099613588ee847700fc01d8adb163907e64ad892b022245e20bec6b5129d05de6218137a0022eb2092c0651b2d036635c9130815b214422b406581121b9437380651ade021c00b8019008e02b45ad80e6815b3324032c0650112039c0569220819700ec50e40ad8112039c39d86e70dca0c3a032c0650dc2022402f8089141e1124370885100ca0bc43558e6b0e762cd45b88c2b182230046218c490cda03641bd82711f7212ec0658a9f15463d846ec8a4d1cda049437f8701015a06cc09b856d1439032e9e283490196329206cc06517de22d40448c010cda1b846088587166a0bc43558bdb01b228a4523913d1d021bfc38081130ada3c1c758818b1c0503660328bef17b60d0437088b501123004608858710a21b9c3728d590e9a4f1406c8c34829f202c84f81010ee504962c385e481b31ccc65a87af04da13ec9b284c7209903363dd8e268113022441c80cd01b2049434592b51fa6243c0a7412582ee049406680891072166c6368eeb271d05de092884701110496066808901b20494664414f8662221a092c089121e514c41c859b065a1124092888d0d16068456984e30ba104967e98071064e221a075c14f08e503663da8f10811302243688d370c260364060908881b302243688d3721fe240c2cd867f18da48b406c80cd233e0224368867f0c2634dc0e389110e390366048885102fa02343a1900a8113166c11d84b509620994150808903f20d3c07992cb0c7e036415982b70652024c0bb864f01d603442e281251b420eb40284329802e3fd44278b2b25690ade1508d9685670adc41141f98476099415081f9094e0f4c066859b275a4e3a0fcc4a7096207e41e984b50b3602440328851011a4fbc1a6882305da0bac19483790b96193a150c265047612c42cd86e10dca1b9c150834f01e6005c4288399056643f481380d10c9205c40389051056f0bb41758ed885674ad431e82b720a10a860668cc90476129c132859b1c5909962b980cd0476126425a82b301120994150863f80ca299a044c59b0ece3e3439d884918da4d640444573856607e2044c089193213743cf42b38dca0994373801700ca08ec25a8499019a4b2c15086e50dce005c428859b0e76329458180c30ba2136c273879684cb099415983d38b3633ec6ce42b3819a08ec25a8265056612641e985731aba0a866218c3518921fc41504573819a08ec13284a7150a365c00c43d384ca07e2159c4a70b361d9c7c6873b109231b49ac8c9909ba2dda132c0cd0476126425a84a704ca4b2c7f586e70dca3324428808d27de1fbc150cc43178a2fbc61a8c49187a4d844ec42658dce1b9439d884916ee395458d84dd1c4908ee066859b054218fc95a86870d121d9c1598c530476007c1a780f30ba6180413280d91d7a0adc1d683d3109e2caa1e9c58309ae3c7a15bce57256109962cd806519f60f4a11dc2b30542166c11d860122ae4e9a11dc2b318a60a8431f87670d121a1c95a8657019a166c3ee80d91b3a3af42c18265271e15cc412823b18a212ec6218bef186a312461e88b5053f1fc439388ad118108ee75e84eb09e23c7c045823b0e860d3415b829f043515ce95a868b0ae6022c26b8743069a08d415b84ed1926391a132c0911b92135c1328f1e8fbb1a240668065164d0e6e77d8db085670a8431f8d970ece1a2495a859b0736299c06c8ebd056649fc300946b0bed0ace150863f0ece0e6c00f859b14821a246cb8a6701b20acc3ee8d208567166c2e38e1b0caa14348b082b28fbb0334150863f0ece166c1cd8a410d12365c53380ab0cae20944278eaf002e06bc0bb86550fba09345788b71178a312461e8c1117264f145ed84bd097e2a7c0878c631c15348606682a10c7e1d9c628859b073629043448d9714ce02ac345865728620e7469081af15e22dc46218c2b178a2fbc61a8c49187a30445c993c517b622d41fb87270fe22a7c5508a9913320bcc75c8dd918ea16441118d649a43299c00e80cd0b3604c48fd80d102aa23f42138c43178a2fbc61a8ef71891299e67d8d5d002d290630d8a4087370a8431f8767256a348406c8ebd0c7e1a1c2cd82a114ce34846ce8583019a1d9c34492b5058a195c628839b104a3abc25d8f1f04fa2bc45b88c43178a2fbc61a8c49187a2e4c9e288b507ee1c9c3f88a9f1542)) (q (ReplayFast.packedGroup 6 0xec46aa87a11696006400b801b02a6008c5278ad31e420e9411491d30776095c52986f51b0a314a022c041006e2acc49188af191a4bec91b8041006e2acc4918019002e006c0a980230762449c5a583b9074a0eec79091d314a6043c022404795e61b0486d40458f42006c00c80171d661f0c1b88a4f04ae2bfc9254041806e187c5594037806e010428483708083323497d803700c6282435686f902a6006400d8017008e0104022851d0c4a18645298a8d0cb20ec45a58cb3074a2a2a022cc8d25f600dc0318a090d5a163c37c863f0036006400b87c3149e1c9c0228625114e294c5668a39074a22ec22d91d2808b006c00c80170f86293c39387a1008a00dc03186f902a6021c54488ff014a428c5898e14814b011c0208ddb09de20446f040878036006400b8a4f1412008c0238041166622cc8748f6f1efa3742022c037191a1be431f80a4806f006400b801b02a6008c91b804506e2209c64686f90c7e48dc00b80190036054c022808706e24bec35b8023008e010401b88e30f421e8c556851d219e29647b08dd90c4a332415a8a531d02474a022c7b9008900de64692fb246e1adc37c863f0eee021c4718aad14b20ad475a8036856b323497d81530032006c00b80470082225c2c3858f151a28d430c851d0f86293c57d82b510e9021e00d8019002e22c445b88b9151228d451c80e70b361a2473e92e4806f323497d915b0d6e006400b801b145e27d48bb808711c61c4c5568aab1ec237642f380370f0e3304545839f169642a45098a39066e10ec1cb4cc9873e2d2c37c81530032006c00b804700821f0c1d5851d14a6186454680e71c0e282201bc6f9191a4bec0a980190036005c023804113ea00dc393872f219e1f0c28e86250c32294c5468e8122222a2c1cf8b4a991b18346464cb79ec2381a646c01b002e006481585a114123324546804722ee17ec64686d7156619642c2890b07760ec41d288af14a62d2c1dc91d3067234b479082290f86433a646c01b002e006481585a11412011c8bb85fb0d5616146648a8d02a6008c91b86f3224e248c1dd83b114a62d2c1dc80e1116e050c4718a39155a3d843b185b91512195c7d9415382a6398497d415382a60ec45a5806314120e948e980190036005c0238041196e4b6c1dd8ab3151a294c32c86ad1965054e1dc938b02a648dc4cf81031412006400d8017151a0e948e98047008232dc1dd8ab30de6294c32c803125f6183473849e19d3e490a4cfc6190ddd054e1d291d306720d7491b80190036005c51c842d02a633241dd92fb14a6323408789db13c2273c4cf8af3146a383c872934706ce034c55c93c68e631ef46c741538032006c00b8a39008e48d400c801b002e2a341d291d3246e10b4790833906ba24841b8815304ae28241c1858913b642a43928727219e1ef440188af0ede1cc425c4cc98c06332265bc61f196d33262cc902a996f1f246e04c6d8af6401a631c58109dd314e8918a8896ef174c29a8e52966f181c26685fa965730143368c4c8be317c40eb84fa964f22dc8b488e296371664652482386920d34714931710451c2e399870b21952c0e02884f695d30b1c8b7811f26092b6e29a83792736172c3504ad3924629be30f8d428da3018c5e88c1d10722afa072cb5d00c62de2058cd591a4e22cc2c4879b118216dc16c81910a46390449c805d12e627fc53780b101ca0d843688a128163002c0588d048a9322cc00580af1b520a142a484fe95971adc3568bdf00c62f42270cc7509c12ae630a9088950b0fc46924a67802a2e3252ecc4d0d623082520d0411899287618486e4941f2ab475c91ee920730242c38bf891df33dc4a748ad9572018c2f2c8ad0bca2fd2456c5e51eed0c1e1838e12908f0a6462693a511c520fe4588a9b118a14640c392bc9047075c2f947ff91a623544098e9c8fe71fcc92247dd91aa204c747476784521ea43f88c748deb0ce452a8a5f18e225144eb9243052204e41b446ef92423632373c65f21251b967d88c21185a196460146e191a623442098e8e8da31c443ff46bf97e62f8c5e58be7176a3f845c146b9969e297235ac1d70c7d1a5e26384a909e1192645088a3092d18fe37780630de918f629c86a0817b018c05e45e58b12161c6034297852e1e722e7cae91829171630a8d548b671ccc3d7876c8ae7156c2b38720897343b43b644598b12308a22bc91511a6234434b8f2a86532aa42dd4215842a228c4508ecd0f3221343ea8935003100562c78014864b2fbc5198bc4847f018c3f6821705164a6c04a8091207d06d639a8f970ee6090411c92a50a5601c20d9d4550b9d051e0a385fa8257092c1c04089836a06cc1c240638112018c095823f00c61b4422c42a190122cdc443429f84821dba11fc91100c507563d8823e82531fdc67240658e664132031c08900c601947b480e6824b3fa45f040a3a7360c92031c12500ca022405185a1185630041508bef141e312445a866d06524e3c14f80631fae3ce4094811f0a1e2a145ed8b930682075437885c483ab028c2d080650112283c09282a106524e3c14f806303aa3e0441c9175188604a47c68c3d17de2f6c1a0811f18563004624866d116a30d48ac8f1f18a21c9c3f883ad1ba2482c5e285b307ee0e42194c5a10112024c565884f0a1a359c6368d9d02e212e435493a92539) (ReplayFast.packedGroup 6 0x3c7e19d899c9e33331c10c4d659aca2fda788cba30b122e7a785c657214511ee23d8c0492271f244894efb94520052489c805122504ae114808681a303440454123897604aa021c1230085116622c8c049c17382c5c7428985123062489c91311a2234c69a89131ab711a46ad42e385c62342154c90b0551205e3df88169c4f14e472b8e26836b18840fa91ca829f202c39a8941029e06d277bc25707ad35ce3808f0b0dfd18f6028851c88af235431e88d2841f245422b8d7305da083a775cbb920d61adc0318bc89d8b043c78c8e8085d33bac17449d59d6e374a28ec9d50a3a17cc2fd80932559366630687c31d8a13343a4855b0a390196269806489c747e431944ad895a01c225cc8d121ba234a14bc7bd0e6644b42d98d9909c6136c25c88850f3a0a5c172862704852b6e39c8242936f16947a148a7869a1b761a7808a836b2b6c46c4011914e202c4db8cff002206ac0da40ef81de022a36dc6db0db93bce2d594189ddf159c31f4ad98b4a3ca2398c7350e610ba639a880b19fe23440d5807105d22b62775c81111a235e6663853506e11b7636e8040842f35e4383821706b30d640454ed98c2a33aa768c61916dd1e4e7ae85610fcd189e010801d0c4e1e4c3b74ebd907620f40204eb389ca1dca655ccab17913abe2d28e96960f2c1c46045418f4620a42a088689d1f1c9c39582609cfb24b424e8c848397200c40287ef107a20ec41b8041088a072c73e8bc717ba30fc61b84271d0e2ebc1dc8c489d0f0ce47528e87197539f61d88c4899530d2c1f641cb907220dc401883d1076010422288250fde109c0e58c3918822f7c3938e7d17e60d0474783ad17621e946544e8f97e62f7c6208c39084e2f2493c8bb1077240449ce8d3c9cfb20f441d8d20839720dc4028fd310061f5441e883b0082117422281cb1cf939c634f81ac839720943f78427087e072c1ce8e8f1ce21fbc7578d3d177d3abe3f78eaf0772500a757c8250fde3acc3d28eae9d671fbc69e8b989d5f1c9c75792651ddd3abe5318a6b139e3d5c65d8ff89d1f2fa45e58bb517de0ee41dd91f3173a2e0c3d28ea504ae1bd20e5c8b1104a1fbc21381cb24a535361a08ef320a5072e0e581d903a2195c0d693511a9a03e43724e7d904a109c21f8e711cfa0ec461e4e7d97d61fbc9204e719532348c7fb4e6b913e397e3f385610fd539564258fee9527227c2d185a10a5b1f9c3f6852d0a2116962d285a3011528364518467076211ac1dd8e1b07d10dce44f840f06e61744226c5350ba500962268024840b1c9c24f84a1005a3ad42c488b71b5e209c549899b285e238c1028aab13ee0a1431880b90a8e2832723c827238d32be657903099732ef465c8c089c7b213c0204e2d8d623b92713c3e92382067c0384e258c2a35dc2e891a11c2b03c40454e13a5920fa2705c0e717fa306c01886571a364bc2702c3391d8132569168c950115380e83d913c908f211c61f4de9a45e4a0a69cc5a71a71378616092709bb719745838f929b932f4c5b98be69b8b24948234dc18e5a43ea224c44b089201026d0c59f0b3a022c44f8d9d896a40226cbc4c7094e13b26c7c73d09a636362f986d50be317e42f885f29aef4a8497b48238e663a5c6c088229ae73a3c4db4d6f808209cc9864d138e661ebc5adcacf09f5208e4118d1294731cec4248a3916b5341639d852d12c234126b3c6b1221135963588bf89abb30e461286b118310a9659f88c2852f0a9414b4d55887e0f9a69bc84b109a010214ec797053a1e7a186d29b061a348621f80409a27228c1a69372811f16a42d3808a811b2f4432c8bd28117022c047808d008134163ea8796998b24946624cf782da194a662c33319893326403857f110933163db8837110e3ebc44685791a0a010467b8cc904ce202441b873b0fda33145304cf78f6e20dc4468579110e3f4c682804110123ebc39d879903d6099c67b4d058e76366a67bc09119f60b0a662c73b12c2331467b4cfba59210fc2394cf782b22582672c26b19931edc5a54cab915a305458f8cab1e49330642188410081328e3608c20991b1cec420890f1e1a24fc2af930d25c23342629c4cb205d2d2e39d8d12966731246928c4a95ff30643d48ba295f730dc3d48bae95671ba437584cd019a010216ec2dd06692a3630991a89517328c8f74a898b12482a529caef19ee2bca527c2230012447c1b28191215928e65a787ec946b018c51a87e70fca4a6c0378960946b018c406880f12c24a6c3f64a2f8dd61ba40204061a56a0182504c03b007a490c588430391c60c0c47349098f8e36fa34cd18b12123a146b9804088231cd440588d10eda0b8e29a8de8841f235434c8fc68147245c051410385723a72051c41111aa083c05180630d12040a107c41111aa229c1a5801d1f8e01ac0d491888147104446988d50a72229c1a591a505c63a7403880a30352083c8c449f58c0613343dc8c7313ab412c28e49599a4627b44f848a7882233fa43ac90b1d0a43e48ed80168fbb1fc47c946e18a4216da284cdc7106215343c544c391320cf419f89312076257c419878686e3202c39a84c2856b349c72f8a12806f00dc3704153893602967838700810f19642c48d2c808b0ccc3e68f728083005c9c7403799361f72011c95913a9006e71e878a802f00dc5598041008a14246aa87c306e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1841a480191d3216a42d3808b047209bc10d87d7196900667cb81270032029c39a80612762017a030c0610b42029c39a8f270de2022c254915681e32cac617406180c2029c00c81271f2e017e0ac805e80c33f5403180a70032049c7cb880f101a1fbc0788c4b17de30ac5ed932d16e62aac6ac92511802018458080f90ed648920acc4b5160103c62d0873501e2143c87384d31c963ba466540f18e6a3d1437886dc814f029c0ac859b101e4ad453a40a780c6049c4019357101e056495a859b014e203440591cf01e2085474b40f1901e049c0ac8061256a166c7cb808b01e24662100c24d20b6022a0acc0631016049c23187ef02b208046248bef178a30045c983f706760384563420180c6202c401812707724de439a87ef1006202c03181270032056405387ad04020ee40f5846308ca3fcc5f08bb5170623040708a9f1ec2317c2df858504d9119603180191ffd09b66d390f284cb19b462f41eba6f207ac1328781179507ae5f98c05172e07ac5e442658f024e8c1368ff3176a49440708a9f1ec227442df84651c0908065f38bbd185a2e2c5fc81eb81c228ca0acc803024e05641dd806326ad0566053880b02b207ac1de8c4883d7018c0f583bd189507ae3f7880b024e018c23180190c822a64691880d101e473c39a83bd17de07ac5b98aa683d7018c35591ab0b420c9c0aece0d083105661de8bc4814f018c4018019024e029c6238c4317da2f0c02cc3b900b1029e0318803024e203c7cb8159014e039c13240a7a56a029a0acc1591016049c3f780e7180231245e28b9301c20c920acc0631016200c093880f0fde4ad47458c4918962fbc61e9357178a209c69e8a991a4631a45534019a1fe0062080d0bf06363e5200cc10102b2300460887ef1006202c7cb818100c6049c0ac8019020207ac01e8c430df2118c2c38c4918962bc45b88bef187a05744138bc5040213ac4718aab155e356464e81291e8e32144e48a170a121c4c2b8450990d221bc3d3831e89d72dc4578806318961b24363895b061e2a646918c691d59080612e8eac83d7056440181eb188504064078ecf1f2e16849e786cd0202193c287817182e2022a0f5c01902b230f40ac8c0102b2049c5f7806302b2312c3f7880b00c6049c2318159189207ac413820111ca2aac6ac8d3d27a508060ac806300321fbc4058629024e118c37c8c49104e3e5c0f58735086210bc59a8b7109d62a7c54c8eb51a46238c10089650bb205749e942019016018c0ac812708c614243d3820089d72dc45788b35030204a47a38d3d21862f149d88c110b0e1c4a0f5c46317de312c5ed8341085a07aa231c46320222fc20f5cd61189504060ac880f1d9e049c40181010b421b3432780630de207ac48c8265876e4d5a0f5c6070bed040639a83531e89006608080190a1a1f540f58264857b16843668c6684db3da45bf41eb80321f54080880f1d9e3e5c39a81eb0da632d410687af1c221e5c26c84db0e350066080880f024e1cd413680190fda2d3c65a40198202212c90d801884db0af4665426584da0062080d0ff020101862cd850f095e0182080c80300c605644078ecf024e1cd4323808b0b4e48b42878dad0d561b3435c884d0202194474c826526ad040627581010701194609380630976312c5f78c0118222f6c4778b728c8f203c76785a927023e5c0b881590ca61f5440181270e6a05c476785a90c9e1b4c02080630b522294719940c82b3203c7678159003a16a4712821781ce05b64918dfc82b3203c767873502b2022c2d3922d0a1e36b471280e70f5a0a54665415982da0ec40ac416d901e3b3c0938f97101a1cd4351816d1572039c3d68215114a192c10b884b25c63b320acc80f1d9e3e5c39a81590b36039c3d686470ca214343ea8f05219609b430f820d003238440f588f08c8f1b4c3678647042f005c9668cca82b3203c7678f970ca64e040ac87d5008209b4073916b042e2ae2136c26d1969085e4078ecf14ea03fa093c1271f5e0c22093ca15024e1b4c3678f9702e6203c76780411f9a143c40692c9042d3f367eb93650ca5049e4018063142a1aac40687ef1faa3ebc6218c2b1896300492888b11532348c0318c4b11ce238c21388271f9a30f409383589faf1c349858cd29f5f3e5c0b9880f1f5d3f564058c489f5f166c95a86530a1e34e61ac8dcc942b3e5c0b9880d142a4b246f04a159f2e05cc69c8359101e202c64a8faf0116395c0d485a914293ebe64a93690a1a19540cf817b00e21404045435986ae0d6220cc41900813e4644b8893118216bc3ac4a398e762bdc51c4f81820a490a7a5cf4b155938b632e8e2c9efb0ce439387a522050c863d282571362276c5318aab051e07049008509064131de3198631030a11e463b48d19556239a3ffc7ff0826326c74e88d0814b1adc50d8d271ec2348c6be8a471d623aac18180a49ef70ce41149078823b047497a4dc39b860d9264cc1d919312b2e5e98acb179d3dde5c18bb51fe64d241c4434f91420d341a74f7589a6400a188c31104f13dc66178c0518462e5c79c8bde9edb0cc417091388a6f14dc5cb4f6982862e0a7a9cb9518be300a549c5a5259a2a4a7a6c84f10a2010279cc339010d37be70385891bdd3cae5c78c1b184e43645e04cf584ce33d2790cbe517c22e0c7038bb4869f0d241a79317144d) (ReplayFast.packedGroup 6 0x2f840f483b1176a317c7b08a9f1242244c5808bf1052e1fbc320451b8c2a1a4a09cd2d50772267c0f481390f5a17141dd83b100a21eb430c84b509e613dc2658582827304e44cf8bec84e3092c5a5413987722fa41d88b9d26e20e945e5839d0f520eec5c183b1176a2fc43f88b01040207a45688b51162a23046e18a9f07fa0ffc52c89d10ec21d6c1b4872501aa04e4388824b1c82146c7b7882524a90806100892304e1135e80b808a84e307a46fe820189ae2f845f38b7b17da244c1d88bf10cba2f9403182010d7e180c13846bf96f62fb4274c1e90f66353a138c1e90f66187453086bf169508065f38b7b17da244c5f8865d17ca07a41d887b309ae2f8432b82010c060eac4ca84e904e22d2a100c1e916f62fb426b8be118ca195c5f3891317e219741008be498cb1cec0f442018b361ecc1004beb8c3a1c225bdcb7b17e2245c7854b7b87722f9c26b8be10cba2f942cd8b9d10b2135c5f086570c3229d42e885cd074a0ec45f491ad01a612645da839d26e21ea4885905e84030804916850f159e24d431f46bf8976092c35f462b841a090a26bc5ad09ae1be432c862b1fe52a4e45388a489af2f9c0b681e888731b1c6bd436f9a62327c72341e983d2458c1dd8b83152621640f487c309ae039c5f58b51162a2f9c1d283b107722f2c1ce8f21173a014450d87a704ae3374638838706de32ec085860d0a3a10e425d878a95272fb41dd83a51cc22f2c26b8be11706039c5f2891317e2198c5498be319660ec45da4b2b843a1cc256dc7bd19d5160e25a82cd0b0636fc3ba806f15b5135e1dc84d703d125e639b808a86df095c9ca838683d30dbc0f4861916564b2c5f8436f86de267c0f4462ba5222f921b7cbeb1c862fc496a81e886531ac432c85890f46391c5568f61040a16da0f4ce0101ce2f944bc8bf320ae0eec5f48be117060ec41bd8beb0b121c9c5a88b15176a0e745bd80e11336266444e86630cca2ab450d89cd17e23814489832903d2041c315836e98ab4dc47024b7b976a0e741c4497997d62fa4393897917e22cac312860d16f6187c5f34b7b96022f8437c83a507620e747bb4b3f8d5a198c5bd87dc9657242c1d883a51a861bbc902497987622ed443a847b17c61aac8ae8be111fe2d1c700478391321e0c1c34965844625944bc4b0197e2118c0318b3e958f229c1bc45498b1222cc31986310a92058c03f84fe95271f245498be72556187c5f18d150d822fca549c6b10d5a2fcc7398be28b87170c11c80fe94771b6408f8b3694730ac44b541e595860792519c6bd245102c669380b10ec5285619f80db06d125964498897113644324b1d14d0eb61d641118e7c927b06f40e1937491e34a842e648ef9a7a28ec8f348c98c024a3a30bc6170ba2485407648698622329c13c484791fe23da3fac0ff11491dfe45890688de300a463b46eb8f463b8a36ec37d1d351ae644c8f628a831c9c2a0439586f60e52351c849147119461a08f548c8f1e8c3fa45a98b4a4fc22d3c5a31b1d167e2d38c648a1324f41ac402586a200921aac8491d510d4e62a80f281ff16741aa40f386a603fa045c0f3011505be0b7808a82d305a4045417582ea022a074c0e9011503b6076808a82f705ec04540c38186022a064c0c901150d562cf808a8183030404540ff86aa022a055c0ab0115007e00f80fe82ff007c0bf412f803e04ba00ec01d02fd04b600e812c89e33e5c73544658bf617e437586e9152502b604a80910c7e02b2136c0f50d2a37b2030cbb9180e30540308b86847f308461686ad182507ae52e884683470ee402f41999776050c5f24127834606646f0406181c237a202fc3a51016006411f82990762200c3f7806103d6135c23287ef100600641d8880b047e0a6403081eb22c61f0c39a805f0f0218341dd88af08ce049c2358ae30b4a09b2232cc411792308c5d88bdf180a198c19c88c112c632ea0f5cc4d178e30fc5ee8baf274a1192067cf2b17f901861dd83b1084e1f0c06781eb09ae08fc00c880b10061fbc39a84f10c3e183403041eb901a1cd496481ea89e3033c26b8427047e0ec413644eb8cc600c2030c061276909b63e1880b10061fbc39a88af08d6248c3c0812703d72b8c1368dcc819f1f0c26b8427047e0ec400c8f97101a202c40187ef0e6a0eec0678d570c1a16943c088af08d62b8c093c1eb17cd033e1dd80c511461f0c2d590f10952022c06784710c3e1b9482a8cab1c26018614c8061024d11c63e188af08e211ac4918e7089af1f0c30c84b51da20eec2cc8051091d119619c8ef6847f1f0c11f82a5921622ba136c77f06b108fe1d282a50d3223741d88019101e203440588030fde1cd43e186250c1a0144456890b1d0a0cd4232847b0d5608fc1f8845d11ee213c166826d093243c4278802109ad09b637284eb18062ff45e68bf5170a454413644eb8b6e28947b089d7153e23245e38bdd16d22e5223dc90b1d0a23d447c884f0896005a11fce85227201047778dff0abe16ac11f88a488cb242c7b582a9259244e477742a5921603ea136c70f0549093630c85d2842b3604807808a82b3095c09cceb913660a4409c8386824f31345f88c3f175e4f645ee8341274a3bda053cc4d17e22f746098ec51729018637290550bca0a6402f81e9246211ea02fd1e90dca379200cc0190762029a00cc0a70e6a)) (q (ReplayFast.packedGroup 6 0x390e2c489cf07ee0d741dc8a7313c538d639d8ac696572cac6714e2596e2273c7128ce3043a0ee45a282290e622d92712cb6d16e2273c6ac83f7078234f43f787f116ca1cd4671821d0ede45ec3e28b5d028634745bc869916c11b6e74286da9c271edc9044e018e6a45ea0c9c74f032537fe0318b20923b24745894ded894e1c242e94de59c9a490a6f1c0631b4d375e2668a269b8f018c6d6cc4b1b4f0ee40784d999afe01026c7c35907d936062b686af0dfd35ee45192330b4935861fa8f009abb16948b64d5796c6090a689c0ff0c0226244ae85d31b6601440458071098a344a6a7cd271ab248e44498d3e817b1ebc05e4cf78e6a00648bd454d8982151c2a68630868f1cac1a3899899b724e44a9898b126211e47534a41853229044628c4c993f023c0d581a719ee143c0684c9581da174a119c0210e8615820b8c233047a01c40b88dca99230a245c68bd51106302a5f2c7fb17ca5082623c37d0fe24bc454d4c4195362c1c54c89ed0c661fc454d8a991a462a7c7b088e311ce0c0c41681bb18ba282c6208517093e13fa620cc910b7a02bc8a64a0d947a357450686b114ba0df460d446385320c242314a0d983a1ac4614470b94862ffc60e8bd909d6303a238c3b108e2039c1848c41027111c61d88c39074a0eec39a838f0f8613a462081390d063bcc7cb90f10e1612a426d8d3902de22bc506847098831e0463b8dfc98731f0c60ac05f0d052f866f192828d071cd43414bc98af612cc27b479394ca02547ae46838f261dba1c7c7c3071e1a0c39a909f10161e4e55d876d0f261faa5dace7b09321bfc66d894e97632ac45268aad1bb23d8473d8d75239211dc6508f8921052e5e65c8bf88d070e3c3418be0871f1f0c051838f014618f63e184598e6a427c40584e50eda3d7425984a9012a29942b040f18c7a1f0c0788917082103c631e87c3172e1cd422c876f043a1db425484b3192a160c62680f107622f2455d8add02720c242b04459992a18f45cb8583185e1fbc02f880b00320eec6268459053201448528d99153e305482a8dd9074a3c925cbcc9f1226313464a86ef074a0eec730861917be2e5c60a8c0501e20ce40708cb3220241541fb8bb48c7b353c31e92d5189918f61d88bc91a9e18643778c470c7a31045d88c390452325461787f11b0a33f465f8c23154234f409c80252665353e5d88c9518720ec45e4863d01ce08a41dd8d4e99fb33f43ee494386b2229231ec7b9192a250c83184cd0c1a24841dd83a50c79250e1dd8c15176230e41d88bc9045232546178b971286244c4cf8c4d180a22b477a8339074a2f7a4a1cbb107622f245cb8c39045232544a192d52522353e1d28f709287311c5d883b1179230e464a8c2f189a2c8c09c89431a2b41b4233846b15c603fc39d87b9074a289c59fc8a5098e0d624a1cc0506122cfc61143498692250c4534d138a6213ba67eccfd153d33ae7be8a62995703b42e84ca783da33ea64ac923192a327e1d88bc883a3074400e437386961d0c1b9808b06f108561a582150582324c6f04c959c6a1f2489183a517be311c8b18c3902da31045d88c4d263e32522e5c3510b953256626835d22c64e6263bc9230f0115863f387eb0ac214420e4c1c901cd319630f8ada8b070eec1d883b900a2160a086c10d02123182365c6cb1969316e7278c99108d1b2e30c86cb096a03fc1068e1098af158c7274c55913e16943cb879909aa4b7a5f6ca1b1baa2bca42ec6b722fa1c0442e90ef153e49425f4c4bb1f6d2f0e5218c1d1852303c5e18bd91db600525f3c58f067248725f2cc5b15350096012868720e500961a88c790049168e9d28c3e804b166c7a1905b192a05ec0128653201a01048f88f4e891718242d1925f0bf21b642454be38f5a4182563c8370fcd03be07780d08ed3391c75b8dae8b0712d43e1861909ee13cc2ab85828b973bf418445c38b36510c6eb8507100e1a1c329876902f5108e1ac8e9686ef0ddc210ce9d0842172a1bbc5c306ee207c07c84230baa1dac2578ac686ef2f945f189790ee60ddc46c49798e7225e25f2c5c30baa2f8e25b944c8b971a7474e881f0482172c1bc88a1114e12bc3b945cb9d3a090434e881f0b961dcc4108978858f0b1c307811f1a2617ca5f0c781176b0c2409c4037922a00da5cec73b27ad287e0d383ea91db20ac47642e984ae287c6e9401180220ba25c1c6ab08f52dee46e87808163198c0584b158db242ea180c78906021e12580c9250666160493b4ad18cd23f2247ac26325411b6e36d88f4932b198c08d48f98ca21d8675d8dea823b1d442fc85f3023e04745ad4751913e315c2d244458d9248f2221c443088a01020e7c751039e00723a8c0c7039e05fa35fc5ff09aa17ca14bce410fe608ac3b040699b8e20c4034428184461d72105cb4b05422d3a100c2b1041507ee2248a2f11f107a63a89120827f24546fe41399c0207a43dc83b102722f841dd8b83052e2f8c9ca837b269208040f4877716a22c545da839d01c234c450d8a2518e237544c189d72486217c8bc8141027e38140fd895f0502019a14bc3bb06f60a5c0f484e98c1a418c266892309d21472349c7ef1c5919066cc84e98772014214bc4e9052e04e43069349040218945c18be107622ed462f8a2513ae0e941dc8c5517950a5e09c860d269208043128b830c3e) (ReplayFast.packedGroup 6 0x149439d809f01421fc43d48b710f323b34412884d10da005c53d80f11aaa2d42316c8031c6916c613e8abb169214942d8862d10022db2316cb4904fa2aec2d8812b16ea149439d809f01422dc48788be3226608443f787991d9a2094424884d1b4e005c4378a7b1ab203c47d48b5107e235522d8c76b1c6a2dc439d827d0c5a018c6d68c7d0b62166c23845b1928616c2316c73b0fce1fac4258f5c8b63050c5a8412b8a4a04ac5b28411122e2dc222cd09f28221162095cb7125aa448c94883a507620eec5aa8b6116ba2d345a48b41067204aa293c73b106e20143f288850a4e153e69a8d1e8a4b1ee45b8447d894e174a217cb21238e2c7217ac2f5063d0f2e6108fb718250a7e39a829e86d743341288db10a9e130217cc73b22310ade4708700851307b438b8ebd26a5082e15c83ec817b1cd400c80bd1b7d07f64d48e8e82cb03c417c807d189502ee30991ca80fb082c4f1802b1c4a279c6ac88b507ee34f446282d70a4a02ec0b291e703fa3c6c6ac8d3d116a0fdc462852513c60b5c0158e2512a603c459a833b079e0a2403e8a1282cb278c0158d591a7a22d41fb88c50a4a0b5c71282b7017624e44b980f1026a273c19d8209079e0d9c50985b1016502ee4e78e7e80fb278c6ac8d3d05ae22d41fb88c50a4a38940158957138224e44c589e706763c0405d816500fa06ec52042b7841603c46218d5901e20adc69e88b507ee231429289e300560be4712833b209e30ac3148fcb06d62eb41e78a13154e278c0158d591a7a22d41fb88c50a4a0b5c7128939131603c44f3835d07822d9c05d8165037224f4156436b86ba09f43c042b793c6082c0788e25116a0fdc19d82b706d62e4c6ac821d045230d44e78e3908fa3ef41e58f99118e199c60f88031c010f2e1148c35044a2cd437c802b043a356401a83cb0cf23c3c46343cb9b8244ac61e436b81e22eb41d080f11726273c1fb833b06ce038423e8fbd166a1be44f1802b1c4a279c6ac88b517b62d9c21691e703fa0b241b588c70796254c33c89a3126218b4116872914250f2e6ac83f7116a0cec07889cf17260d9c0708c0106d6231c32b80d30cce307c2cd92a286d72eb417dc7ef16010ade07882b70f9a2eb215bc0f113c608a43df8c34842f031c2fe420b87820d746ac80f105f2216469e87ef0fe2085c61a820b26ad085e6ac8e2501e22bc417c885918020c3c4dc8985116a48e46258a0f07ee231469e89e7139e0cec08c82fb06d616c406d821714260adc1e542fb8056356469e87f1116a0fdc462852519ce38944f3833b1272255c1e7898b134a2704509822d05f602ec0fe8ffa842f356445a923907ee231469e89e7067616c406d8a1302ca06ec10b42b7885e10c45ab82b6842f479c6c5821716ad283e6ac88b507ee03c470488c48513356445a83f7118a19a469e85251c4a279c19d8289141d29068e191e685f722d41fb833b0796455417d91c2941f0f3c509491192223a1452146d78dae244447d8a408db7244442486da85f30be45078a4392221b6c8c58e3c9483244487c918b0081283e17c89111d0924363938c0a90d32cd45788c608fc30be43b2c90d10721b6a311c7351fcd18263e092088a37157c7ae877285f3018c6ac88b507ee2314078904e851318b483381fd22a9082e39a890881e30a240788d591a7a0be434c805925b6082c3f88c251d4630621e7c2d72606064a02cc2f900b235641fb83cf18461e6c60243cf85f2356445e86991c8503c607882f980c60a2602c8da6843f3a0c23d821b959e3262078c3f700b203c410d8699117a449430c86e48437356469388bd1846290430a86090c4630143318b1e841730a47518c1c81e30e944e783f7067601641dc80f106ce034c671821d1a16242c4578d010d32018c71289e71ab222d445e83c11a7a231416b86570a4a1b9473f89571272175c2e889a513161d942c288a301fe284c434819304360aac1e483cf037602bc0b28d1d164a1f84613405980b2248c105821f0c2a396210fc0590416146c30a8e2513ce273c45a83f706760d741d283b90776338c1b3821d01a642245078b0b05f230641448b291ff22d9c216821f23cd0be630a8ada851337043988c30843f273c1b380af030a087c069821d1a16356401a89310cce26f446387ef23860be417e83831d722ab4475862f14261c948608615211239841444a0f939e0fdc19d836719c6342c71289e71ab222d45cd8b7d16122ea45d18b67085a03546e091e7059207f40ad892b0cce268446387fb0459278e4e78ce2855b283c5b9421780fa0592105c9cf1ab20fdc19d835d1656039c10b89e304160ab461287331a7a1fbc8bd821d06d60eec658420b842e35649ee8a431242356410b93dd14862cac073873b0415290e45e8f8f1dfd082e19d83f7139e2cac07389e31ab24f7452183c11a7a1fbc41b820a93c72cac0738d59078234f43f789e327ba2ffc39d883712421ecc105c20b0fcd278e6ac83f71a7a1fbc07389cf17f61eb4399876f043a278a521c7b31c72290a10bc21716573564725816d139e0fdc19d8b2b17ee0eec71c8b889c9722f4721c6e51dfd2cae72189cf06ba0f047258bfb165623741dc93a29c9735641fb879a9c8735641fb8e4317fa1e6c60d4e43916a0fdc19d87271426390c5fb8e4b07723c42725c9cf14ae08a43d2902506d5))) (q (q (ReplayFast.packedGroup 6 0x2ce203dc90b167900164908b3080070724590858f007600fc59a85290bda28c47ab8a291a4e000c59e8699164a14640028b090f4e2cc44e292db160a2c64703800787622c32002c3a9076628245864003966a00fc0e48b210b1e00ec36085ed145a323c6ec8aad145227dc6ac88b700f6001c0028003156a083c59285271662244c59c865d0c6218cc2178f93118a1ff43fd818715f910be0e48b210b1e00ec01f86c10bda37645568a2d191e083c59285271662244c59c8a2913ee356455a82d8841f00fc0e48b210b1e00ec36085ed1bb22ab42ec842f039214641078777104a209c598891f0a4a2ca43d28a6f1611149648f87350346443c44285791eba1f9228cc1c91642163c1078777007a00ec55a803f166a149459c85290bda28a45168d5913ee323c6d887890f162ca43928825034616c459e882716620b64592891f1c390b6602988b30cba3e4c46286310c660b6428c81871e1d16c64598699164a1f9432e930e8a531b043568da70d322c92292cb350a4a244c59881c91642163c2ec803b007e245447f8b3d20aa3d2c723452583922c842c7820f007a00ec01f841116521c9c79e41c9966a018c59e820f0eee039c2cd85250c2a19fc2948b3103922ce41be85b08393039c30a8915039116c68d48b288a533b6407345258eee039c0318b3d164a1adc2928a2d146237646478f57155a149c598891316720eec4588b051b56109c8da8063167a00f401d803f1f5a49ac58685c30271149e01e803f104e3b743c6452580c62cf459286b7007600fc2f5420f966a083c3e48b30841f149c5948525161a2cd42948b250d322cf41be820f167114a601f803d0f42149c5948db1191e2abc393901f1126163c59080631dce2cf2293c7c31669149659a87a1007a00fc5948db114d625143e787a1226a2c22276c89f0e721cdc64a44b98f5e1ccc2668da50f3a13b4708820d0ab616942f844ad80a6178c08d8a290cc2295c69389cf1c6d121e5fa865918110d6e7758bbc85d71e843b68c5085c30b0415c817502d6141403842c7900a244c48d8ce9178a234c69a891b100a244c2be82e1186a0b1c5d687cd23a10b8639a8814858f244c69a857d05c20b1c62542e1883a34d4205891b100a20e4a128f18858f08a4163891312362c4c60088591c1e09242c4840b17de0cec1f888b9133227341b242c79236244c3938c3d0f6a149a138cca102222fb2124cc1d1226307a078c7dd192103966518c128143284427f409f8f2e315c62d409d8cea41ba013c053004e41fc026405396e2014c1dc8b448137169403bc4cd058d01d66d091a880e705bc0384057851211ca02ac7c11b75014e5b8809b16ea09c45bc88ff00c603941248b6100e601d402a807700a6015c078903312262db43d3809f013a02841708825108e393c35582eb16aa196453f87ef11a612e40378cc70fd20f5494e42eb81362dd413892cb16f10b8604d8b7504e22de447f80e504922d84039807500aa01dc029805701e240cc4898b6d0f4e447453e8a831d6a293417088e90e4e374c8db42e1814203ec8718b5521be2d62138c24901362dd4489827d11ba09c45b282938b0611c2138c07300ea015403b805300ae03c4819809b16ea244c5b688270f4e447453e8eb514b209f43938dd3169a0e7c5a481431d4a2d443f78f9e8493026c8918b748137026c1d88b48813709245b6827116ca1f0c039807500aa01dc029805701e240cc3d38293043a0b8453e89b3013646da170cb6d013e02847cc8872852709245b6827116ca1f0c1ae807300ea015403b805300ae03c481987a704fa027c0508863136629f443988710fde209c5bc80630d0509c6039807500aa01dc029805701e240cc3d3809f014208a43f88d8519de21ca124c3b104922d2204dc07300ea015403b805300ae03c4819809f01360a4a124c07300ea015403b805300ae03c4819809b013a0eec73083a516822d645a6810f04ae3792123c4a70b9908de11b824282571ebc83686cb10ee41da078cb71076204ac5ba809f00ee01d4039805700a6028402a824716da03c447487f10f5221cc5a4824716da015402b807300ea01dc02980f111d21ea453e89b3152d03c607885250e7609245b882eb0ede09c41708f970f3210245a7424984922dc4175c24716da03c40958b750a4a1cec04f80a105d61dbc41288490fde00645bc8b5d10de29ec6ac92831f262d542e28b6085d703c4292873b0ede006468287ec8493149439d827104921e62138c0f10a4a1cec7f142498e76149414a80f104fa084c139824905723d44138884b0fae43143ba817502d612b2138c73b0f2e09c47cb816f02d6134402042718eea1f94243852902f62582124c213151e0b0a123c2470a4a1cec13e8b4b052a084c13983a516e1091e41b8b4902562dd4292873b00ee01d4039805700a6015431688e905d6091c1ad827104910d6e4d88e2516a2102464942eb80aa015c039807500ee014c292862d11d204ac5ba8a6116963344246824b06b209245a881651361091e02a805700e601d403b80530a4a18b44748837169204ac5ba873b048e092c12489b11c4a2d441f68cd10fce3f4c0b98d04849308a404f809b0519091e2928b4a81e32d2439d827d00ee01d4039805700a6015455d85b111d2091c124835b0422083417580f1158e2db2078c12b16ea) (ReplayFast.packedGroup 6 0x43ac32447c58772216407d84708c9303ec8a590e317ee1b945c48c0720aa32ca26fcc1f1a363e7c670843d087e010421d8bd1084e1fbc0518bbb08161f147e38c190772067c5d18de11d0e09cc60d873b10964952223c64906b10cd61a59180812b0254048863e844f241446a865711a61fbc5898cff1f8e204c61a8181034a089c5e28a0118a20cd422090b90fae23da19acc3d0e4e018c60f8c010b122fbc45d8335088e2b3c26f43358676018c60f88bb0b1211cc562910507420cd2562cc3d0e4e2f6c7bd8389175a0edc5c944df94aa286c65084de94032414118cf0d1d0611047f2855f0ac61a8a113c063183e24145898c010b1223547e3819f030233fc61a865711a61fbc62182310732351c7428227187a1cec1d6884914023c349758d6f0b56405a113c41518021c9c3d18acf158a295450d849f094233641d783ad17262eb42dc80d7044d097e42389ab04bd155e4fb8a2889e734d4995449180ba27fa247c4b509e613dc2ab8491091e4a3a53acda116dd282e50584fe82a312d453a87c3091e175c6d081508de740c437946e98dd2434a045c08b0ba12c8639d8b1f90961fb2099c8cb026631ba58ec73b1e85299e60c8a6717a9278608789e100292a4e07f8a9291f718fc47d80409043175c2e98e9d104203fa58cc73d1e7d282e505886282a305440284b118b8a160a4bcc0f912f251bc0384b0d913e4b4c07f4b098e6a3aca582c7bf2361075e0eb8e2895d7186c2eb49359b424662454c40f0e0d18ee31d859b1152143c3a08935256a0ae447982ed206118ee0bc863b06b2372c21f8d108c770d642cd81d903ae18ec49a817907d23444283870d193e01c2574c08f02f6194a56dc5c311cd2b3e20a8998958f30ac60891ab0d5a018c60f465f8c7218d44a9865f0d052ad65268bb482a7163c8488a13133610d45148a47155600540a940a193ee356437288c1118a18cc31887f90fee061c23f854700ba0282554cbb90b1e2eea54ac913117a30ec3938a948f8b387c3e28010954f3e9c5fe490d921a303241fca37153e2ab4319863116e620fa54bc86d0cc12a566198913186d21a640a8660895b2ea41be8ba68007000c256405380a621a21e7c053079d2a3e0298f0e9507000c0298cda94ff000c5d840b18006014c058410d8006014c086429780a60a5a017c00300a600ba476c00300a623b24b1c0530006258a190c003064110de0018053086d1bc600180530de1029600180a48fe7014c3f94a4f80a6293a537c0031ae500d602980030069290e0018053164d130e029800309852906001805320f920fe029883e8dd7014c37541f98006014c0fc430f80a60c3a201c0530805032e02980ca941f000c6ef4a09800642724f1c053190500ce0018032938b014c0018eca8153014c00180a8837f000c02981be89bf014c00184de8803014c200487f80a6000c43f49a380a6000c946415b8006014c0ad471180061c424bac00300a625d24bdc00300a63c4a36ec0530db90b46029800305a1257e02992bc92b7014c95d49578006014c6af49558006014c82c49538006419a113c00300a6089a4a2c00300a62aa2169c05300060b4a35cc0030d7124f60298f309277000c0298cf29273000c85a493780064532499c003228124c60298003212d24b60018053232124ae0298003218519e602986789253000c0298ddc922b000c78348e980063cea3bfc0030efd23860018936801f000c00748db800624ca45ac003125921de001805311b521be001893090db000c49548638006014c62e48478006014c4af481580a6000c4ad476b8006014c49d47378006014c4aa40838006014c041471780a624e2365c05312ad0176029805c8d07014c4a9467580a63212330c0531c81170e00190828b63014c81d4529800624a2293c3b10f0114962028d548a332d8c295823288fb4a84640442f8b1e1b047624415a73e2fba1e4cc4b17de30f461a8bdb0e4e1bea18bc7ed0abe14b2182cc51188630f461a8bad18962f6c4138257085a4a620aec7bb0e7605720e7c1cf0bf10b763078ae9099a2a542fc873f082908ee18282dc82a7000c1818eb102a506e61e483d1030e06e208ec0530006198c2c488b10fe2310201fc8a71146186c07b847c807b1b5436c80408007000c59a403ba2721c8201cc6270f39001e26687bb0ea2319a002c7bb099a183c08e400380062c940038dd5000a0c5c58e400380062cb43dc85c5000a001c6ea823b1631001e0018b2d0f7200e401d897b000e0ec42e283bb161a146458c40079436000c5968b25000e018c1d8890b16422c348368b191c0e453c5824007800e001458e8b25167a1adc01e803f07760e945828fad16210c5e01d803f0bd62bac35b8dff167900160018b2d20c6001442c8003165a01ee3dc83bb074a13a2001cb3500f6000c58e842f0a4a2ca43d28317161114960018b1d166a01ec871442f80062c7459a807b085e1c9c8718b28885f50bc59a8007085e29aa28cc18f160910be7ab8b35074a28221cdc83921f2112447b420f8b021efc6fd41c98c02477a03dcb35000a083c59e807b16520df40e4420f80f62ca401e803f00c623fc34c890716422ce45928b310f460e6c3ee407b80f60ee45848777007a00fc48b8b39116224844918b31164a209c3d3878b191e2abc47186b11642160c07341c9922e)) (q (ReplayFast.packedGroup 6 0x3134072800309761ee47c58c13004a08fc626819908c6011c087908c88a32ab43e28ab0869b05d41f442e9955627dc5568f610cca16e40c2863284a720bc12983d6804b267c01242bd8a8a2054a234251987e168c39382e8804b0ee41288025077601440b689f484a300940b6825107722eba128c27d047e4cdc6168c13004a0eec5ca8c4d04a2209439d82bd0b360d345ee810f073e2fc431d89430a1e2cbc3f682bf0b3d0e7e3b091ee869b172c1cf887c857b009411f8c4d18264cdc1288c45105a20bc412908d182608fc0cc858f05321cec13e83bb172a30b499b8c4d010a30dc57a837b021e00540538a531452109c21a89cf2092218c07f87f51e520cdc5e38fcf14260da406a893684a30eec5ca823f189a0e945ee810f04a2066414c804684a30eec5ca83a517ba043c6228085186e1ea413e8c2d0b5a2bd41288aad155e296475c8dd9193a17ac2f390c70bbe225c2c98591049e21b41d889f91f9e128c3ae42518b360e945ee8c45010a30dc3d4827d07762e54616823f189a00946f588e317e22244449873b0c763a041d8894314523f3c52b875d0eb612643f78d7f0b3d009662283bb172a021461b823f189a2bd461f85a30e4e1e8c012819905320ee45d7834d1826391c3b48aad04aa094475a82bc869b08fc042861907722ebc61b8c45187e1e8c2d18599074a0ec45ee82a5178d0af6997915b021a011a15dc57100ba2862012c3b9047e021430c859b186e311461f87a30b462ebc1d88bc726f20a940128bdc854b1c9c6758dd282a32454382412b857a039a042c23f010a18341494085810a31941d88bc702564ebc60183a517ba304c11f933707762e540538a1d1965021611f812b08c60e945ee8c130f86313423883bd172a043c7378c2d010a28a46ec8d27155a36ac9ec83ad06121b949c8412b82a21f0c0958b1082a30e941dd8bdd18261f0c11f8b951cde4cdc149861901ce300c0a882ba85271f0c73786ef07720a4a0a8c6570dca18640a8423f874a1a640318bdd0a122e54152860d0c3208fc2288c12854b0d341524509869a139631282a488a31b9415d8c028617018c39d88490f321e5c26584c70a5a0bc618582f0869b1f3c5d787b9187e0e945ee82570d3230b4031823310ea304c1d883bb178e27845ca42bb996609d61d88bc6841b083413a41b388a241220b8c34d24650066355847b20aa369c44f859b0576006467b87350a1206cc27288a50272141c45381710f01227e355847b20aa0c24447c81302710aee99382bb10b521f65bd813890b704e446e881387623ffa15dc8dd20aa1aac18494570b360ae415d933506fa267c99842bb8e76250c2878b1f19960aea3f0c0db01c62a5a3d9cba517421adc3568da700c608ca284c3090b3614246e6427f8f7209fa182c30517dd051e589834b028e337c74e84cf88ce4b720a3cb13101631bc07c83ad08ce216c0a48f8682672c4c2cc860502664b2c48e87b319be102c74e869b0d120ae40a3835908ce0f9a0a3c6050b32129c2628741099e01e443e86f3028e13ba3d9c7b325aa2fba267c4cf1ef11ece1db92cb123a1e02368cc73099a1b8c5ad457f896a13b4791427b913e17420b3c27b02ce20f43f3428f899615dc27a4249801e27fa119c1990466308447f83b117764b2c851887508f62fdc32b8c070d560e9446a8bd0846706641198c1d07722e8c1248c1907622eec59181390552212460d83a512762f42119c3b11776244c6108199120e21641dd8b890466301c368893f107204e447b87e1084e3d92119c87503330ec40cc4101905e04020ccc199182e248c5dd823321d63072119c2330272369c1dc8859028508ce11983f107722e8c1248c1907622eec11488131842369c1478c1d15fe1fc4270428f84664b240cc8c1708d20a3a26fc22906720d9454e89cf0ffa0c82147c8070afe248c3e4888e84670ec45dd8199182e0ee45d1824918322c941d28bd104661fbc14784271d0e2b12147c3a5164a066460b891f04663f4c0f98ad710120ee490c8473063222041478b4b183508ce1d88b250772092411987b309be10f415f89b48f67066460b8b25123e3af441b843f03da306c2398319051d137e12483b907622c941198199182e247c5938319051e306c3d98e1c851f0ec45dd83b917460e945e883390332305c5928acf0492306411484df0e4e095c14789b114ae443450991dd17ee161424c861511e12c9e9a985790afe329c020423380de0cc415c823326d92c960cc8c17102630841248c19183a248c6d3837d1bfa306a567c3b91746092460c87a5158b21ec60d4813833200dc60b44df9b4e0a6401b90568333066460e84df133e2fda0cccda7077221641d881991b4e092460c881318420df460d83b909be34545fb4ab58e762b8c51380ff167d280641688629027137c96a8bf689bf0ec46d388130772244c37c8199122e137a409c813180e1be482a85ad0dca0e945e883b11776235665991069027369c61082491832398460e837d00f6306a3e2cf611bb22ad2324d29511c909261dc82488b07349c523885c882310cc6b1424984921044490890b08e1104612489231242160a10dcf0d04363a0a124c24901f6452c87187c31712301c1d883a517762f44208833917ee1a6461086e5002632cc1fb86ab159a04e2124c7c5183a09241d890751776) (ReplayFast.packedGroup 6 0x339c1e64059874a066400c803300c608cc459858900b219b4102811b17662f045648bb91106043c5148a311a4e27dc7ab85b90b6e18c406b84790a2e037c3a283b91732095c5048343070d037e01980630466016433688b30032162410283a502362ecc5dc8883145227dc3188d270b6e145c2dc80df01ae295c56481991782519c5df8a1308b60d0c54183b91b3e2e6208dc205074a066400c803300c608cc459858900b219b40708e071436289466e8dd513da260c4eb81f10c66242c1dc896f232e04e41548acd104a3bbc0d782751106046c0be91a3173612f42d8823f17aa1e949254275979e2da41f89139206220e411d420587722dfc5608b8703322e3c1d28b81003200cc03182331166162402c866d0409084e03182330b122e045c78ac116fe08165be8097047e2e3204bc339039a1c9c04b82291426264444e8999029612fc4d88a2914c632fc4eb8a1b0942036450a8d3f05a5066601987b9040904be25d92a881e3484c2db40c9929e35d47af90de814f348c4f688e7014e238a057c6b11a4627b447383031cb618cc0dd8436814f0c0c31886330376152c21b408782aa3d42019c3a500650186057818502c500ce07885ad00c2039c05386ed00b20ee404387c910b2369c11986b1117a118c33683b112420eec3c081390332238c4738825084e493c198832d00661e6c1f8846f019100ce35883030b5a162454f8aa31ec2376452680cf28d233b4648849b0e4e3f0c019884681932a6c3f78ae3110a15f42bb8071008205ac0ed83e9025e03220ccc6b10b1219b45568aab05d23d846ec8d5919da16e46488a9b0f3619c40cc40f1814e01641dc8061010e1f2442c8da70b5a039c11986b10b1222f434f84630cda0a4c1d889211ffe03c45568aab05d23d846ac90ab19da16e454d879b0a4606664af80e1016103c635885890cda238c412924f066211bc2348735102e01c407887ef1f2637a454c80d313da39e40d640f19e822212072c22915f1029e02c83b900c23984043cda70b5a039c11988bd08c611c41d88a87077622f457283390d621624336853701c2317c1c484fd010e37a41c88a1b1a4e1d3c16b83ff1a46291c0538c3280c303c43dc83b900b2369c45e85ad08c619b400c83b10e7621f418481eb0996131c03088e319f220943cc852d057e09ca030c5ad00b2369c0cc83b900c20ec443e830904660eec07241eb8e76289c3cb879d06ae084c412884b218a2a146aa40618f720ee402c8da70b5a0ec41dd878102720c2453084bb0996131c03087ef1afe2d2c41b82730e76084c2964061a49a01820ccc7b9077201646d388bd0b5a118c33684710e660a4c1d88e6100323ffc09c83090bca48c447188250f2e1e6426d913281e30be403d40e58b5a2ab45558dd91ab203c417740a7860629ba02cc5ad00b230a40cc87c307622ef40f58471077a2e2c658827517a60ce414980e50c82385c00c8903014e37544414275833201642d681eb074211c20f5c3b9076206640f5823f80c630e20f5c1990f8608120ccc3b10b5a06643dc80e7046616246128c270e4e01643e78ba50f4230a43f88ab7177a0e947bd8bd2833301646148c250fe22adc2d688bd0332039c6138a3d04663ec439387a30b120e945e983b112162ef47bd81eb174a0ef46a18b8b1a62385a0f5c7270fe2286c5108f61133232fc54f8d8506be231a0ccc199046616242d68fb100b230a46128ae103d600641028da7023a2e941d983a917a60eec65c4205874a0ee418541eb80b201ea0ccc05900f601640318da70b5a0c246148c250fe2302400c83a51b922f4c5568aab1bb235644418e65076a2e2a02cce610b5a01641198903003230241dd83b119621d8c50d8dd5033101662d689030032302418483b102722ef402c8a2903330eec5c58e81211d03962d680e70466198c2c480e5185e242c87183a5076200645cb8bd281cb2e2c61385ad01ce08cc331885911ba11c41498e1706de0eb45de40a7943627348704085a246009611f80a7004a03941d88bc71806021461b8c4d15ea0eec4908b9520c6304c9d7887b185a4cdc846812b9d8a100a072c0a709260ee45d78275004a039c11f86e5180606642c48085186e30fc393846301ca0e2489440e5810a30dc13a8229187e1e9401280e7047e30b452e86e5180606642c48463189a2bd40728a1b1442348c66e89ed197e396c473863323ba06ec24f84c281cb00947a9833907562f72053c0251806021461b823f189a311405380e5185a01ec61f80e703d6283409587a303321b945568baf07623f3c52c820523b904ae1d98bc707522f7419c823f01ca30b401284631806021461b8c3f01ce07ac3938199155a16244cd40e595a60094601823f014e04ac0cc8589188a118c0428c37175e0ec457d8bc7074a2f7419c80e5187e168c128c7271a8903964919062814f029c01280e5061208fc56983b126f1029e01280e5061208fc9d79337074a0eec05340e5847e31346098025275e31142318c03010a30dc0cc80e504a21f3c5698c2d0dca0ca461f83a917ba14241e5888309762e547c5862508a2238a284ca291bb2349c5568e7b0b72127c5214251847e304c6228085186e2ebc1d88afb178e0eec5ca8509211a043c19c82508a13009411f83b1178e300c1dd8b9501c22ebc0428c370332304c9d78c4515f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d458443d5920a202c67f8d35198e12cc58443cb920a34321dec2ff086d06fe41481be876b15bc24a4245880a0d2c1228378842f1d0c3a087e30abe157410b8ca88737243c1cd43ab838e11ca1d4cae30e1a074c0ce801c871f29948964357a54204be07f8247025d022e07f824701150b863b58a7683b30c540ec856700810156199805480e70afc15c82e10082140c285807286a710f469043438fee21a2185c7fb0ce90c0685f8815061d0ba6088893c80cf019c42342cd9f3a0d0c1c142a39f3a098214ecd570ee506460c88400853721ac82289e285171f1c53a425f8f6a1604492888484671cbc437421b8466307a102c357258904b667a8d5c817b1ebc3998dbf096a1fbc708812d1192420494786190c36086c78e8205101602f47cb829b04be385449a828b084e0a8c4248423146a0a72151c29905d10a2e12f87af0e6636fc10d8f97059a200c40584b5025a4a3c30c90811c220a2c49382a284bf1ebc3998dbf100604b425a8f3f0faa097a151c2051c2a24d40d282a285171ebc3998dbf100604b49478619017a086c1028ca510923414719825f1a720a2a14dc21b025a1ccc1a988a484bf086c3d784b51c22131c12f829b07010a8e151847285d3195c34590551892230454f8a991d72348c4738c96859b069c72b893484371ebc399812d04360d24452425f825a420425a87af0e6636fc34b8f3f0aaa0b3210dc7af0e6612d470890f104221ccc452812d896a2bb43d78e110e6636fc6d0821b0b3618ac55d8cb5104a097c09688210bae4a8429c86a510920ba2096c12d1b4212d457687af1c22086c3158cb50e661e746df880b0c32184c41284bb061616642cd858505321f2c62588e3155a37642f18c1085d3228c3f786572542395c0cf87cb0f020fb45f98ee517e104b66d084b515da1ebc708821b0c5632d441b88a304be1ebc3998da1096a2bb4708821b0c563c5c55d85990b3603fc10e8dbf0746014417486190c26110c1cb812d25fa202c624904f178a2b745f742e9896a2bb43d787330bae4a846c1425f8f5e1ccc6df82e911461ebc3998dbf1b4212d45768e11043618ac65a85c10602097c55d80ff1c7e386c0d383ed10920e949ab4301896a364443c80f51605097e2e08da10f5e12d43998dbf0602097c6c143018b820c0434c8292860336843d7821b0e6636fc7cb80f5077d097e1748050843712d407f82391c21081639c8d9c825f03fc2e685d109623854038408b81fe022a046c7271b620c0412f40118e76086a001c20517ba02340978bdf0d322f4c0318bd100062f5c5ea801107722e6c1d88bb3045233f496d8bd8825f04bc5ee8205a5aa0042097c08d0022000c5eb88bd133e2192046c011011a1864149408d8022000c1dd83b900a21a643e18619096a4b6c2479145149614c48fa4011811a0ee45e6803317ba245c008408d80062f5c5ea8bcd00662f744898bd9010a2f4c1dd80e717a204bc5e7832917be1c9c04685890762190c5d99469179634cc45d8f1e825f2f34019800301ce02140468bd317a216245eb83b907760ec443a946917be286c45b8781015d000e00180a787761ee473084e8800705b4053800308964882053c12f17ba08145658bcd19124a445e8808d07622f7c45b83b907761e040539468840b0eac097cbdf077200cc5e687b920da0ec42358467156a21f2001c205179a00cc5ee891720c6000c1d88bb280072f3c1028bcd0066021456583bb17022f4c5ee9291011a2f4448b83a917b20ee45cd8d31144228946938cbf13ae291c86f856b0f72000c5ea8733071e23ec429809e800703842c487a90452483c0018499025d08161d483b90f7241b41d8846b08ce242c5d98ab504090ece19f810901aa40d21d5d2d517b90ea64898bdd0066267c5e6436f9162292454f8aad1d621bfc46088c50efe147c4af43458c3615fa189c45508a6010442288051986157c3f483d511a50c4625488a6861b214451742ef8672217a11ec7bf096a184c2c0807509ee08f402842e981ea3e5a03ac7bf096a184c2c092a100ea2c0a13cc6c1023907c65f08aee814f029c50d403380661a6430f82930066124c45e80330d320ec40f8892315a609e4102c1390286369a0f8c0330b5a22f41e08309040a124c1d8892315a60eec13c83a503e109e634c8dfd150d07c601986990466198c45e85ad08c6369c38581f1153e2a6c3f88c0b17aa00c45c641f18cc616247b089d11bb207c464882790d822e1c5d08bcf05a708a470242798cc61fc454d8a990b1204740538ba100622df2102c033255600cc569820484ef37841f483ed05720c3213ac27704f20c441899048840b00cc0b683a5117a16b401983b10d322a1c18482330b12118c6d38ae5040a12b413a8c31188e08a454f83bb13a2381429b427580661a646d38339117a16b418482330cc61624231837d104e1e9c12b83d7084e454c1dd80e107220fc457185a51a8a1c944a184c50915081619c8c3b07762e446198bab04521c9c6b48e0483ff1cd456c82c1231a1f9c189827883e300b401485bc833303f46f0417d8e4e05f202cc53f0a963dba019c3b100b221d4019417d9166162433687dd0fe21e8c67e8a9f1542482c6e881ff1d6a32741798345093e128400788b50a82284443186b309fe376a08dc94f19423be406440598776016206fca9f1d62) (ReplayFast.packedGroup 6 0x5a0a9cc6f0772030464d80d106b2233c1ef83530a161fb2097c2f10f2a0faa076c8a31ccd03464508502818f17cc2fe86111c5103067cf8c9b18de37840cf8d1a817f4b5407680bf018e03fc386859b15c605541f883a90436161406080d1004a22cc00c847b1b4e054c0978b6282a71fbc6838cf8825f369c00c88b3104a13e40cd863881db02fc06380ff0e1a166c571819d003a071c0ec83a90c2a248c38e40c78182034441280bf0a5e03b40978359128605bc0bd81750fbe3d341f380c702a6101c95041538cae0fc46d3905502a61a6c692802482a74b1c35240c78a5e03b409780c7128504be07680bf201e1d041f2817f0fd6122409790b91a0504be076900f07ca1d040bf87eb0912141427c852f025e0d2c0aa815309ee086c06080d1104a195c352853f1b4e415445b8635033747e4471415381da403c1f2874102fe1fac244834b0c2a054c2e9417f81da403c1ed83e50182034441280bf0fde066c85c853918de01c417381a1034a2ae449183ab02fd068605f80ed201e0f940cd90b903410696012865700321a947728de28337403c1a580ed094e17542e6819b17d503b606880bf039e403c1a580ed0fae0fac72b81a5095610920d2c5d50b9a069c5f540ed817e03440e7900f01da069412684ab035601c20d2c0bf01a2073c076900f03430d2c0a9c3bb0e1104be0e58c7c81db186405f80d1025e073a060c0d1017e166429780c101da05bc0e740ed8b32180c09740c18342166429780d1017e069403880ed0182054c0e7c3591daa250a0a9c1a500e2403c255850502a50306060900f0e821414a0e41ab91420d6424488f2834b02fc2cc86030342101c0d1c2b907ce0fac450835911e631f424681ce8343166429780d10fa61f543fa8943094e054e2628446825f129c6d940d1834603441ec83590696228405f904903960ae407f812f0c324b540d084ab165e31640a98071124217440d288af110246ca0d0c5cd1c3214e42344153a5aa12ac5978c5900e224840d08881115d04be96a86152542171449183bb0b9a17443848b2f18b222040d040d1817e41240d182b901a2186409740d1817e07441f483f120921fd439d872501fe373480781a303960ae432b81ab1d3a4a84038827b0532034407681050d6a23f46d3802500320e9410d88b3017e000c635815310b20ee418b8ac917722aa4515883e862f22cc19c8317181a302c26f8ba0862f163c49785e682a722cc51e85cf150e0ce40a94299834602fc82481cb04360ae474e8025116607441f4865707e21fd439d80ff1b9a403c1d28299000509ee05f90490346072c10d82b91d3a009445981d107d206ac038865707e21fd439d80ff1b9a403c1d28003012609ec14cc0d309ae0aa44cf8a8706720e4213dc0ff089a03420e8c1a3017e412407f900f057205bc060807103a214d412641d1817e41243fa900f018f030406341cb857e0ae431d9457256a01042af900d15d20f9463c41a3817e41240d181cb11423ff41ac41cba01e05ec1f741a3817e41240d181cb201e03041f741cb8396068c05f904901fe22841a583590fda12242e6861d0e12386c50f41cb834602fc85c81d100e2072c17683e707d60d2c1dd8e1a83974b244da41a38346072c0e8c5390a561fa20e5c0bf034642e482480ff25aa4b2435283e7136a18541ac8fd3165e174a0d1c0bf209203fc5af40c78c3209ea05fc0bf07c2068c3fa873b0e4a403c0bd821b01fe37340b780c70182109c1d2800325aa0d4c22083b103a2267c6d38a870396173a0e8c6031ca603b46fc86a483970ce484841a3817e0f8480783e30a5e1d0c2cd81d100da158496a83530532072c42581a315010a6629785990882166c96a82991b4e02fc0e883e106a6067c093821b0b0a1d0c80783e302aa334c18b84f90aaa152c82a863913ee2aac67c40bf817e14bc16084171cd60d4a20bc417017e37840ec82c10e8614bc10d87ef193600941a9844108121184964845f09e2369c6498fd30a662094985884b0e3e38b451e41d98582395c28c401788aa114c00b40bf83b2117405f41d98882369c96a802506a6105c10d900f0e82142c1ef87ed0fd62c7c41281d91076156c3f781a31c5a28f430a8923270902fe1d280030882369c20b92d5053210fc1a980ff0762109c1ac8d3912860fb4392873b05721f643f180bf01a204141dd813108fa267c5438a0d06723c0a226c0ff01da04c430e844d0a2903b63018b76817f0a6410d84271c2a02fc07680710ae215642b1857d2542171c2d486ec8afb14ec2e485a90dda248c9b1457199aa267c543853717ce173a2a5c6150e35105e2cd852f0b360d4c20b850d0d0e4ad432a92c9057207641f688a1286914fe47f87fe8a2b03fc30e8caa83071ac42c788b7238e2ac44e186310c662934556897f008e465c38086ff030642c428a89850cc108163a182048a63166458e409f8e76212404f44579fb2115a296cfd100e1140e3a087d902de0fb227bc5cd17d61752274c13917dd136e74e812e8987431c33044c18cea3a2204cc7430131040e3ff88cb020512b646c8103820626d2189c83912020c4c47b44a1867e21ba24ac8250e91122e57189b6837346140dc446f920a3c32234c52b0fc9118e205890508822b3447b8caf1ddd11463c3878b0e5a1302211c90503f743e474281fa8807)) (q (ReplayFast.packedGroup 6 0x20e455f890f006224fc20a8095133a098c4e180a309f215dc8b38d3b0fd23db402040e589f226744e18630812b000c04f80cf186a031c61e872700c6086c1cd8c110b1e20e455f890f00621d9420a899d1386028c27c8d3b012a0862067c839062624044028dcf1cc6107469a88f70a564a72063c39b121e1d9441c82b3191a4bac31f40c18f9a013c310920c814f000c5ed8c1117de116c5c9409f814e027c41c880301321cd43f2807300c6110448786091a8e39d41ee851a814f1cd441c88030fca018c04f87bf10061cd43b787931001028e0018063043630442c78ac7006231248278630813f200c311407b8f760a5201bc359069900c60018031043622cc62440338fce01cc3f2403180c600944588dac804b000c6244019916e18e200bc61b091d000e00b83a50005005e1d880370062237401988ad00f600643e487b90f9e1a640608017027200941dd809f1706028c5dc8b7f28ce116a051c69911ba22b45c180fb1216018c10d80a317162e1c32c80a681472d1c605848701c9027e01b801702722e945d087b316fa2e640638b9e806721d40184025802e00cc012401992160eec6a58018806700cc092401997061a6446e88ad0762006401283b90146242c04f90a301f6195c65c80a718162e1c0728ba0814f0dec48580c1168e084a051c8dd115a0ec448586990182005c09c8bb906b613945bf845b0e4a087ca33407b8062242c34c806311ba00dc1dd90e3074a0ec445680030032028c0124019802e04e4019801917ea2e145db80cf1d0100c600b813900621f0c737881280630e9401b80a7002e000c018807b004a00cc0738ad310f60ec49d140e7806e00cc5fa8da7002e04e45fc8deb155605941d88bb680f7005c09c813f102500c600180a71b4e039c10d85e501da01ec48b83bb2246415407d810b121a2a541d890a328ce195c65c8031171a0ca45c7410b81ce41542f28da7002e04e437d800281f7039c2f280c1002e04e45fa8b85154e116a076c0a701ce17946d380170272244c249802520aa00cc55386fa814f005c09c80a707720ec42498780814f0e940538017027201ec1dc83b122461e0203dc025006619ea01bc03701da03ec1d883b9133e01ec30c92d505262a1c6d3810b002e31dc09c410b802e396409c40fb81da369c00b80fb02da216a07dc0ed0c32267c96a82930b9d03b630c899f002e04e448583b11a8603ec43a8bb9181e2e846058b2301d900de0858017006e05b4836890b111d00de30c899f0bb20e941dc83b10776000c0288037029a22bc3d081530d3230a46138ba5184a4abc5de8b8b04521bd496a8d850049054e4cf83a5002e0ec41ce83b902724fa46d3414d802e04e4491890b0f01042e1d283bb07724b544cf80510006005c09c83410df217640608025021600dc0a9806304360ec42c7865d029a2a7c6ec899b002a299c3938b8e82a7005c09c8da711f214da085c017027241b4485852681db4b5401240cf82ca28a2063c10f071a32cc070866b07e60fd40138e028183005c09c88bb1172371c10d40bf80c6086a051c0170c7902864538f83098a075c4df40918cbe196c31a40858be6075c2fc405f86820784085842b02be0e1c75c81c4806f18643e1848e802f017c05f8017006e1a6449190eb08e1017e00b8085006602fc7d24037802e248c05f8017010a00cc01b8dfd17f900de00b8085006600dc34c8da7017e124c6564017817e0c2410d83a500060f0400b8025006622cc56a8bf91f4a2e7c048805f17f60ec45db8a73067224ec5ff893f1b4e137c1ff83fd0642295c6ac8dc123ba19c402e8d5280bf02443bb8017004a00cc05f8fa50e6a017c0518da70142209441387e701322ffc15c83b104861cc2051c0910eee005c0128033017e3e941d8823e8143005c0128033017e3e941d2809122a2000c5cf8ad50612086c4598d6511c62ab45558eb51ab227dc05180c10f421ef43c58dd317fe225c05040c1802e009401980bf1f4a02443bb805f074a07fc1848c14814700cc6b288dd0e8a2fe456a821b0bca0b6442c84708123005c0128033017e3e9418486e5074a2ff440e8da71aca02443d681eb014620dc23840a38f5a1cec7828fdb05e225843f64091817e0c2400b802500662ff440e8da71aca2fe410d88b317f60304048809919f21fbc9798aaa812302fc00b802500662ff440e80bf002e00940198bfd17f60e947d280a3012209cc0638bf50612000c1d88bb7067229cc39d8bf9043622cc37283c11b4e370c1fe87b907761e644128182818f1cec05f8017004a00cc5fc8309043621d42d28da712864c4c060c825106e38b43f88bfe81471cec05f83090f72106439d82bf1afe341466540179f3e02fc48980a3122e3ecc32b80c1193631bc0688017114a1694405819f0612115c383858507da1f5c3ed82a906120e941a9821b1b4e22dc82a86ed084e2f0c001809307762e5c4738aad15623d8475c8a4d199e1bfc13f856b019e1d1c2b4401798de245c7d9819f1936244c1d288a302a61f5c1f58315002e05d407680930ace159406340ed8fae02fc18488570de603b20bac0bf02a631bc48b8fb3033e326c3eb83eb002e0c542138337101605d4425835282eb0c2482a85e50436369c45b88250146244c1d2800310ae0eec29e925b11d62434a338aad09fa25ec7054017909e) (ReplayFast.packedGroup 6 0x1ac460444b181ee12c208bc599022d0de680784d706f112c62588aea8387070c91d45c98d66218a2e3cc730f222154559428b8c020a2a1e3c89b078e18ca2afc4a71631049e202834b06f20eb40a48ca8804315e40108359206e334c16081270812157c6a0871e80db008481b8cd300da10622e2c7330f5e375a2e0c0fb02a63ce408545bd874a1faa2d8c663151116ae0198c6a8b5310142818d7f06a601040bc8eec8b4705cc2cf903702f51686412814d104e14cc076459f87521d043f2459d886620cc12e86488b37096c4b5457f8e7e3cd22bec16524dd037e50d8d271ec2375452380de8aef0e94a0945719ec2266c7a485bc8ad7162420f45698aca397c1f7456591421d040bd83ec8ac30e7428243ef857223cc1a983ef0849156e1d883528ab30afc42887e68aab009408584e907ee02fc68e86db02fd120e4a9848310dd152e21688ee8a9300240b1453f865e101c7dd4537a76e2d8c020808f07b2087a23ec3b108b62d8c23e45339afe1cec04c87e507620ea41d28353008214be96480368a4f20bc500452588223f0c50088e2868714943818da3148e2914417882d1ab2348c6738a9b1f860d0a292c38d0ce6421228dc4111f86238c41689148a071cec42585028a331f940d883a500e106f60de8863005e05843178937133514564718e770dfd135621984351251025604a813884cf1b5426a827f0be6099c2d2451182260444029450f8d82163c0128031029a2304772920b064a2a64412882f105a1ca427c8d23162e3aac2898a0a8a1b04e405182130236426a20fc727104e43520f7c1ef07e603a2141ca05050617b2074c1731bc206b404780e90752086a0a8c81f083e082206cc13901b20542285c7331bed14260388173082d11f61df808f06e503d66bb80f508f9141e20384091aed14161d2821e8a070ec43f244fd82e6086a27bc7a70305013e1dc839b1519005e3e380bd009e005a279c17b082d13c6037806b0899125e010873d09a6169424b420d841a1dca1dfc3bb077e01c202ac92500a913962bc83cf0e3d138e0bc83d907d2228c20b442b8b023c52171c7c1124a0ccc0f68dbb19f5090e3188e490e0108463b7876d15760b8c29a88cd085601ac0cf824304220fb226fc17f02ea04e41098ada86571ec4399884304d20cac1c0888909b21db2244c3f3091110860bd821a8137166430084b512ba3f7c6d984211a2601bc22940398e661ebc04d8749099a00e2255c39d1d2d124e358836e891f0e6c70d85d5095e05ec39c8f42891b226c44a86b109c6238a244c3df00e104863da8120890f0f6c1d58040868b0bc413987e70fda0084408855f083109663d78733099a3a34757423d9406281c45a82590ed501d603a826d1b220d1203ac23d00ea2064582447b8b4a110457144718c260a2a234c6630b123522230c76d0ee61f1c55d4327864e3d3222fc58921661e6a22ec86b0a3e21c21b9c3cf06b70ec410f40c98d5a0322191c6c106b504ae2c3812a85eb0bd4191434d8f4a0d32000c33d0001027e44d809e85bb1d041b941e9913207a201fc601007d048609082dc8067026401942958daa0a5222dc06b1999115e31486f688a718a4352444d8c521a9a215c6290d410076314801c883b18a42d544198c52144210dc6530435105e327821a82f705ec10d44158d0e086a1fac68b04350fce347821a87df191410d417382e6086a0bcc17904350f96325821a87c31a2410d43df8d1a086a1edc6e304350f66369821a879f1b3c10d43c98d9a086a1dfc68504350eee340821a877319fc10d43b18a1a086a1d5c6df04350ea6287821a874b141c10d408f811e086a1cec5a104350e6e2cd821a871b22f40188fca86ff22f401888c481931964064402980522a0a1b5c6630a910d6e2c7850882571adc09542a58f4a0a921a6c00d06d500060008a4e854f183c153409f912a027a129c43304a50cde8328962864b22cc58343179166376a050c671138900fe01f80a085d3044c17443158da243d216ec00505b90c262ce8dec860b166441142eb80de13ca16fc0290fc104361bf810c85b31cec20c40358e7e189a015c02b0069011e45b8046805b00b452042d780de0b7a159c02d14110a3e3da828e85531cf4989429f80560f3a14cc34b0a490a562cc86be84db186c13642939082314a13fc73b1ca909ee3098c6c84c71cec706424d8e76332a0e4c599039101ce1608072847f1a6c143419385ae064a118c80f053d089e39f8cf483ab1ccc0ea421f8c9a086a10cc655043505de45c88e680fb2dcc03e8aaa8007000c0bb421380062b1a104c003044d07fe001823083d7000c18241d980061052029c00300a5075e00183c883a3000c17541cf80062cca0e5c003064904de0018136838f000c4e541c580064d7a0d5c00326e9069600193c48343000c9ab419d800608220cdc0032001060e0018bac82ff000c615417580062bc20b6c003077d054e0018bda829b000c621413f8006249a09cc003182104960018c008217000c5e240fb80062e4a076c0031879039e0018c34819f000c3e840c78006314204fc6310c6e06f493140958b1e482a031c003013e033c01887651072018c10d8c49186a2afc1cd80c7182230f42c78727012a1fbc4558003209e105490540958006027c0678c35018e30f4393806304360e6c608858f0eca))) (q (q (ReplayFast.packedGroup 6 0x3b439380b50272011c6d680bf2246118c2c7821309d222ec1db80a6808f0044076814d104e03441db804683af163c45b841e808f02d448e821302a604e407d810f008e148415684e881a3237400880ed01ce02d409c814d024a161c891817f04260ca411781d680230e840a99123002236b412583b702fe02d409c80fb021e0344290839f09d1034605a8139008e294c4128427085a0344274424ba24600446d68153016a084c09c812500c30184441846e847b12ec0ba814d116e1964108814b13361bec24c8a37155a13a4223840b13e1084645b8ef9126e18c48fc852480c302d4092821302fe04e40a68a291bb22ab46f584e900c208ba05ac1410169069e19c80e11a4e273c5b48369223e0b543aa8939256619820a0c3330f9a246c6de854e8267038419c899d113a0e24699898113ae19ac33785bb1c0a08ac4a28027020e050208fc35308e502d61d69123084601260d380490e6a02d41e981a0816b012439a880b034e060c2ec8dad02fe042c0a6817502a60ce408f812503420cbc66f88b70d62162432c82110f421064076882704ae238c6a283d7155a2aac39684351d723ad44fb92430f160a142a68547016a08f208fc1a703420124099880b0816337c74e869d0572104c0e44049834e05fc024811f024a36b408581a108160d441d185050bbe03ec50d8e06823f01240d3813302de0682024c10b034e060c0738229000636b40bf814d02ea22f40a981a10f020ce41528125009203b412b872705a236bc5318a6914d6295c4e7910d149a3d5c32382d306d232ec92180e30b6a237c53c40499b5a069c0d082a5024a102c085818301ce08a40bf83f3116e1ac42c486590b82183c2668049109634dc1a9811f15c616942fc4049899a1cec00185f104960bc43f684f922c238bc31884ef146e01244d98290854b054c0738183021605342cc81330c0212b407688270549069e1d081a7024a36b40bf810b029a054c16280ed104e0bac244832f09d2444c5568f6113a20edc092831101f5122645b86b111c62ab47b08e0708df0edc07d42eb829a36b40768827067205fc0ba80e7018e1c9c175822f09d222e4216911307ae2ab4557825b14b227444cd8c9d0c8e313c49c84c285d722dc358856a858b069c11fc10b000a04946d6817f01f604b445b86b11c0e286c7698de6834f36b40bf810b029a05d458986030b3204cc07383a102a60ce408180ed018e209c3938601034e0f844658e9d116e1ac416288e3083e2ab45558aaf0b2a3ad44f38ec9193a27cc10e90c705d6178c15c84e8834f08fc69a860101ce16640a6895d0ba2236424c81a70fde27642748a551a46444a1edc9370cea03541158368868b11bc8eb8905017e212439d92eb068a4c340204011920a1eec008412d8e7604b43dd84cd07b62d6a1efc49b0dfe1c0415e805b12290cbe405832f09120f7c314437187c2180c4c68d35096e0e941b844198e6a202c3d790990b66427c42584b309522aec20c87ea87a7102c21d848a862303845b48e0507e20f4a120c48924460904188814e8c531cd41f783b108b50f4e4c6821d0cae0f4c4a043f3865e0fcc26946038e6a202c4844567883603e41f092c28a0b102c21d8a9106a22b8c96e9187057e01cc0bc817302f6023c0208c6f00e21d043f285670a0905be5488e1b06a22a4421d840b15c64b7407f8e9d25861754253816e89a731bc39d8cdf0a060f7c1f7807083df102c0f74497873a121c1ad4085873a1cec45288a7069e0ea4269849709ce0212030c8b70cb23f0c292898700c1177e2c4865912b115a62058ae30ad1133e1a59297065e0fcc1ef84cf00e115a61a58c6b25ba03f4122452187c20cba1a0c22920be14847ac41b99172444c75f91ef068210b40dc412d873a089c39d812d02ba246493983a904310d6e1ad841702f201022afc919043108be117832f8816157c9618603011d08be20583f307be31bc03882b9065e08bc2b4455f8816236496184fd07520ec43ed835906a6461a256c73b173a22942698084862b0e6c2ef41038f760c52068c40b095a412408192c301a203fc313918707d201cc2af816e8c4f0d642638e44852f0a5c2dd42078232081c75f4297852e036c3884143916e0dec360844515de0c0c21b83a1028518960888af28bf71acc044870088cb092c7c0430d88ca0c342fd462384b628e2119cdc10466284a2e4c6af0b91075639a884903aa1f9c1788cb48c3f13e4761432b8c5a0cac532461d8cd61b82030c5891a4e27dc2dc8061050914161ef85048c33146c380461582f20f6420b46118af612cc3084547916e1b0c2a386308be7285449b445d873a0f242f9426784ce1174426803c8be313347df445d84ce4c1c59b42678e7613347348fb90b4a00f463342618c0e1e840638003099a1cec13387510be1081e10382608577117415d4611874a14ea066c39d18cd001e26680cd007a001a306c17300e118261ec804085770aec438460382e637822f6c2c1006d13ce04784f2872f0d4497e839689430cf425045e589763ed22f1c33b12a6056c4de8d610d0515762ae84188bbf0ea42af447f91ce238c213882509590c5639d83148017002c23f89548b9f0e9410d85a38b4605e475e44139c361c246c741a79c36173c0d384131c7e136a2e7d2c31bc201ac26d45cb88321fb226bd1c711c6) (ReplayFast.packedGroup 6 0x3ca02dc01b067a226c02d92390cee038c065811e81e70ce40308152811b36b4076810b01ce02340798122824f163449c802d0cc216fc697942082470044085802502460044012810b024e04d600d83ff0cee038c1c841278022006c49286070bb21604393802502ea049c2c4858d0b160f24a0a941b0e42195c07d81dd17ca038433a86831296280c437896512fa298c0a2834d0099049e008801b0e4e00940ba8a13133225f44ed8a63155629544e68069022e508433a894b10c62b0c0e08153074603ec0708ec1028a08a402640cb80360ffc33b80cb0b7103ce0088dad0216039c01280f302471ff4090c3fd04561382079c0e701da1c9c079810a823f36d443f40f38022006c19c8153067e0cf444d8025074603ec07080f3005a48e433b8e3a81e703cc2dd40cb944a3d844eb8a9f06da1d5c463408d8022006c09c85871b5a03b4393802502ea1c4c0728a2914c62aac2228117102a02340e38999153e295451f923928421982046c5870e4e05d419c833d067e24f402985e9011a127c0658229128e35b208bc01b10663942079cc7f14421fbc65f8b010eba08a40c140e58036295c6938d5912ca284c51f9239067e00b41b185ba810b05cc7e985a28063181c2c094150e461c5401e400f80c600c40428011027236b4092810b01ce009401880e5198a060c0088153027236b4092802502ea004411483390b0218843da8837026a24940da941b00863dcc66486570d5609c418c844d030203cc39587290e22003c46d89491422262c0258117136228a414681231f6d045e2c38d2713ee059404e836b1cd903ce00d858725de154c0a540e5812e03343318322819b20dc39d809717d240ba04bc8370e761ed48178b4b098e09bc079808f1949021651d87b50242330462a40618742060a018c2f90061011e1e480cc806300c4073810b024a03ec09c8153106e011c02281828093102408f404780220ce401282291d26198c021c925106e1cec3da85811ee63324150832d00e20efc0f98dc509ca1822018c011124a0094085812501f604e4070873b106e0a4c81787b50b02110c25d84c716964974442826f05b23f4c021816903da076c355899507b1006e0188011a246006c024804702fe36b41d780fb0022084c358856707c2045a008c01b0092011c40d8dad028e13a4030815316e62ab475c8377002207ac21681d9197a47bc33e8138808f206c02340498036106c024898d0482006c02480851b5a05fc008818300c2054c358809703b2116427487af085a2dcc0768aad016b3ae465d4097824a01840a9817f003601240428dad058e1ac42c4841b131a195c39a880b069625640a78a1b148a26bc10e8011030616dc2dc8701093216cc0e880ed075e095c07d813b0521021620d8f09008d0126092817f0022060c030815302ea006c20d80e7058e053400182091b5a01240ec84e91172025c072812701da02d41098084824f209c128408580c2006c09282c70836082402484e902ea054c008818302fe039c0a680031b5a025c07281eb075e054c07d80851d8a04e2072c41b058e08246d68011000605340c18153112e161c09c80b501da209c4ea9112816b00441d78084812f22e432c85890d621bec5b98aab155e27dc64e83930c6605840af89370e22149c3f9886b063a24ca024c01b099e006c1a582c7083608246d6812502fe19642c485df1436322c20d82c7041236b435888b7024a19640938155075e0a142b489f7084e234200dc01b2596006c0bf80111b5a025c163880b0e6a0dc402486b10272163c07281a0812f36b400d85ad021601840a983390022060c07382c7029a000c02481a10272084c29081d70b1e03b439d809701ca1fbc109813902fe05d405a40e58a4222dc20588d908fe195c74e8aab0c3e23ca05ac7290e5622dc05a852513f624dc3128a291bb2295c5248340816b2ab45588a591bb2293431282490681025e29088b708160ce47bd899b0fde2ab423f401b8036025c1ea840b0626082204bc01b0e8a0494085806102a60ce40bf8175002236b41638049029a04e410980b50cb222dc2e18e47083203b200dc125021605fc008818300c2054c0ba80e7003602fc48286590b120d140fd846301da04e410984e91176025a00dc0e7024a042c0bf8011030601840a981751b5a0b1c024814d000604e410981a10b0e04ac07d80e503de31bc26985a101da095c79b8daf003610cc21a8a63097e1bac43140e58b0e0ce432c88b7064609c47da823d042203920a1c72b0eb501861638060828332dc51b40d18272163c0bf90d7024901861cc80610022034448283cb041235e469a40d1821601840088049016a06846d688b7042604e4030873510161d140bf8175081610ec548835125ba236401981550cae3a74412848d024a170c26b40b580220cbc0d040618022060c0738061008e042c1148905017e23740bf92cb03f60e8c456812508c603ec32c84e9067634b2030c39900c2012409c406181ce00440d085050b1e36b445b8a9102aa0d44205810b02fe053403081250cb2177c1918d89148a27dc6c080a79556050a030c40b08762b8c1a892dd02de186c26d4011828200440308dad079605441048d35081614ac2014061814e049400880b5027225dc10983a100c2054a053c60300230e84008404788360822008c0e70022)) (q (ReplayFast.packedGroup 6 0x13a419d816507ee298c5558069022e3f04423808310c625c44e0824b04a2230c0e584e1153e2a648e1899b13ca45540c280b284a3006c1fb833b0ffa09041c6867315320e446e189e5030a3b5a125c0110036009408584e907ee05d411e82411186072c2708a9f01aa08ac52c833684831ff4185423d80360fdc19d867301ba0e42119ca0508a108be1cd808503f6156c10d4227877224941e491e483f707ec04292c9084a0fa415c835900e20ea41fa821a842307ec042931084130ce439386830d96254c4e082230c45032e2e685d30cae034c06542018036165432e84ff0c6907ee20a88070b9d07be00d865d015d07ae355821883d302141f4870706a6121c0eec3b10431076e243821883af249401892d716010746309804527ea3af2016c9251d7a221444385790059016e492805a836f24941cd83b90c2a479405d83cf0e2a01020d3c5ff0b322c5475e816f924a05ba0c7c01b0b1e16442c983b9116a47944968d5080b700c4950869110120cc402d828919f63af20b7c03125ae016e2c088f5006100ee30987b50b02016c06692a105da0b9c4468cc103da00ea0b4c2291eb1054668484650be1053e2d3826306b200f402085f724e60b0497e414b98e2348c2168a8b02ed051e2818d9880cf006c2168ebf1b0e0b3403341458bfe1edc2d3883714c2098c2bf92ff007a49cc2fb414380363754691858f0d82471c6be844506060b8209dc7b70fde20dc93d40a9806e0102003c7b70c2616046cb82270152001a099c925288a00f2066c9250f6a016c2c091bf254102a66849273198102762bc804983e6012202dc7b50c2606d49fa805119820a3c7b9802d865a0102007c011001e039c01681c5018e0534008801b004a049405f866301da1c9c3f8810b1ba2230454f8a591ec236140548011004a02fc3b18124805b004400d80cd02fe04940738025001e05343f8866d11822a7c7b0810b00b602fc70380fb1546293454c89ed1bb205d404e8153067200b400180050a1900b600d8011004a054c19c813501f61fc40bf866d11822a8c5268a9f1bb205d4095802d0306001410983cd0271027600d8011019a05fc09280e7004a003c0a687f10cda230454f810b013a0e840c18003025600b202dc011003636b40738025001e05343f880cd024a05fc33688c11546293454c8d23153e27447b0810b02ea016c00183a102a60ce47e18411026a049c00280fb01c2381424d822b1261049e008801b004a04940bf866d0426029430c402d93a2296411481430059033636d800f00b636b4092810b0036039c0a68003019a2aac0938a9f13a2276c0ba8133008e04e42c384390742054c19c81c10822266c431874b0be504ce00d80110006039c012814d0fe2198c1d08153067216c439282610a1e04e2093c011003600943f8817524724a0c0938047074204e40a98eab0872104443140cd8022006c01287f102ea35644e79239147e04a49418661008e0e8409c81530b0e0ce450987110e96285202dc0e7024a003c0a680cd13b629ec555805a813b0044012810b07fe1d9c030402d8452417c50a802c80b7004400d8dad004a1fc4085817500b6054c19c81c1082204d40728127153e29647b0812b0cea0cdc2c6809c82570ff41158c74824f006c51f81290ce9039600d88630a4e15144f5405b8022009408587f101ca048c54f805b03960384025405b802200941d0805b03060fc43b341238022006c01287f127ba230c27483f100b503962c48663250637a454f8a591ec202742db849f015231d43ad83fd0e560b7a066c01101ce0094007814d024a042c0ba801b1ab204a43f888c12472295c7c889cf1a4e03940f48296812f006c2c4823280b710ec58e8ae3011d012e1d180fa801f003c09280630022025c076802502fe042c073817510b236b4025818300b6054c23780110036009419c81351b5a039c393817f0cda05d40708133072216342c583fd019a069c4ed8a471556388c24d895b070610cc02989311a56447a066c011003600940bf866d06720e441fe83f7026a36b4073872702ea51642ce81270cc2088c88f825b137208044e9405b8216025c008885902ea0094073817f01da36b4030804b80361c9c336928704521e94a2c805b026a443434186751362291c5318aab129a272450b81b7093640e415b886303c2012a02dc89b067a0cfc02d802d13b9025e031810b012e060c1d08153076e03ec17c80a5802200940bf866d042632cc09c40978022006c012817f0cda039c114809702a60ce409a8dc307fa0be4008801b067236b4012817f0cda05d410981390b0e04ac052874d20e2291c55584d511cd025e0088dad004a05fc33680e705f2025c09c83230199047e3f788370a6503ce19c80e38746054a065c01b06ce36e4463408d80c636b2007c0630022006c00780e701da1c9c092810b004a032c04687fd07fa08ac1b289d3139a274465f8999153e1d7c2d788c6811b032c00780e7024a023407687a503061c9c092810b01c603cc2c483c9124a2c04a0a8809077d03ce0088125004a006c4928b010fde16c490583c90cae5052071c0110036009409a8dad01da1c9c0ba8139038e161c3898aad142626644be8a2914c6286c222809d0cea009c43188330606239435582ff28361e3407d85e1031d032e085800f01da039c092808d0f4a) (ReplayFast.packedGroup 6 0x8064e4820110d63e8418f4201905e149c1518435070505e61cd873b08760d447a88ae307ce05e4039817b057e34dc100821e824700940a687f11f260b340ba8671071a19d4223812302a5080602082ad205902de0a68139042636b40bf810b004a13a40d0816500fa28a455581531f8242fc13083e104d6218c42388251f7e092c05b409f810204e41098dad02fe042c0738025001e027c0c2c777030a13a413f81bb90b2080454c8d2303be0cbc21380ff03f619742c781ba84ff1ddc42c80e7004a05d43f7811f0e7620dc32e858f0fca13e40f78a3713ee270c6ec8aab15460c0c130838d048229c42a88834830b36b4085802500fa08f43c0409f821600942d680ed0e4e061404f82698782080454c8d2303be0cbc21380ff03f619742c782eb04230ce4057420195363e4c32b822e813f0f04393802502ea027c54c8d2303be0cbc21380ff012207ec339858f015e0ce4146409f804a1fec3fe83c10e4e05d41c686611372027c0a9833908a60ac41008aad15560a4450782230b3508061cf826f1029027e1c682410ff61ff41e088590b5a040c32e809f06fd040e1cd821081230f0442c832f01fe08040fd4081801e02040e280910206000a048c0e701020714085800f04fe00946d6814d0fe2060c11484e107fe0ff41f8817f012213a409f859902ea09a454f8aa115323ae464e8d230596054c1388933104a0542165c43b06a20e8c7a883e71efe08ec23942698e763e4c134824d857e09341d4894284ff040c0e2426995363e4c32b8496839709a4426843d057e457a048c025029a4f740b28b23153e276c555818314b20e846d6802506fa1fc40a98fc1217e019a040c00f01ce024413f8dad02fe1e940c183b701f61e940c18727021600940ba808108be0f040e58f931c5a4bcc54f883110661df44ed8aab13a20e840a9833903820e1c4238863020e110c4dd822312d20d9416582b088bf1e940c1810b004a13a40f0823d8742054a0f0c16513b615f43be8ebe81031e940c18859004a05d43a9823d09d2072c0408a9f153227446918d290401020635880250cba05d411e87fb0ffa1c9c42c838d0482118c1008aab156229340f080810742054c19c8209052107860ba8859004a130474a407f80fe0784260870284030904358865d0ff61ff41cf8303098208044318a4508bd118e5248aad073e0c0c260886308bf0b64381423d8ff61ff40b2823d155609041cf8fc11256218c419825a8123003c073809104ff0be407641bb93da255c0dd8250825f1cec7a8812f0f3e09fc15492ff06a600da00dc01b1bdd0f7e00d83de856b006c15a40df8036037a22cc01b0ae1114e00d859c8823006c20843c780360f1a227c01b0b61002e00d800a889b006c28d444780361492222c01b0bc506f600d81bc8687006c1a142438036090a221c01b090510e600d851480230044278442580363622211c0110a1d025600d8094883f006c26f441b8022155220cc01b15a1104e00d845e8817006c23444038022114a1f9c0110899028e00880a2857b006c15e405980360162057c01b015d094e00d825287d3006c6a243e1803610e21ebc01115010f5600d883e87a7006c770434780360d1a1e8c01b0a990bd600d82f48053006c01443cf803648721e5c01b14fd00be00d802e80d3006c034439f8036396a1c8c01b08890e2600d8dc283cb006c0f2432180360c821bbc01b0de10dc600d8f7a86db006c6e0436b803635321b1c01b24b5073e00881ce8607006c1814129803604a21b0c01b0721073600d81cc869b00446c9434580360f5a1a0c01126810cde00d8df4865f006c67c432980363dba0e3c01b038d0c6600d909a8627006c91c41c5802207120d5c01b03550c4600d8f008617006c4ba42ff80364962176c01b1d4d0bae00d920a85cf006c6e842e1803648c20e0c01b03810b6600d8ac285ab006c67342d38036345a168c01b14d90b3600d8a3e850b006c14242c780361d32162c01b1b0d0ade00d849a855b004459742a58036170a150c011162d0a5e00d89908527006c4ce42918036266a147c01b11390a3600d89988513006c509428180363ac2138c01b1f8509be00d8eaa84c7006c6d542618036238a12dc01b11c9094600d863283df006c31841df8036239a09fc011027d0096008802483bb0044354419780360f420abc01b1181037600d88c28123006c0088dad0e4e21640bf810b004a16b40c283c103961ac40ab92f31f2638b45238aab153e2a6455288311066239c52c812b0eb61d64111809101ba065a048c011003600947c98a9913da05d428b849d062e02442cb81bb00a5065e008801b004a05d4341867512a6218c7e181ee82af006c008817f1b5a0f043938859004a05d43fd81dd153e2a645518aa51d6a348c5268069022e080406ec0dd0022006c01282bd1d290376008801b004a0ffc32e81df02ae3f0c0cb815301ba012a100c01b0d62348c47389ed0ff61ff432e805d048228444318fc30376080405741dd8036004401287fb0ffa05fc32e83c11b5a21640ba838d118a090404fc01b0e2e262c34186b10e4e027c5238a63155601a408b88e70982113c431409f803627f43938a57013e370450984a30502254a04fc9f7139e295c04f836106be2b7c90741cb8b3207ec0428353075607720c2c01100361c9c085802502ea)))) (q (q (q (ReplayFast.packedGroup 6 0x15e01389250272042c0738025001e03b4393805700d213a40db86c10b1e01ec3338157064a2a7c28b935480f704e4007802701ce042c49280ed00ae01a427481b70b1e0094090872702ea01ec0c182291d4a0dc42708a5507fe348c66e8dd5051a1a0c57782d3022e128421b84bd05fd01ee09c800f004e039c085892501da015c03484e9036e00940908175076e02cc07d8fd3030201ec11e4069804a1c9c0ba833b02ca0fdc69e8a631556138454f932f0446063c148405781ce03b439388590272009c0858025001e1fbc3fe87fb00d21b042c78081015602cc0c1822900ae0a4c14483210712270c0a983f1010e094202bc183045204e42c786c1004a05d419c833d067e054c21d8057013e128434183ff08322a7c54c89d1161e27b41bb8e9080af24949508331080e015a059cb01004d02ae09c858f004a1fec3fe87ef01da1c9c0ba8657117e19a43418b01030608a404f84a11de20a3a04fc4750123249430991e50b0202ec9fa81b5204607cc75e805104f64e22040c58f0d821c9c085802502ea13a4059833b21a219a48488831125501a601280e70ff61ff439380270df2042c00785ad077208bc274833b02ca298c555932f022e02040c182291616067456e89cd02ee01a414685db0f11020617d802680d3009408584e907ee0cec0ba86791cfe06244e689e5051a45540d585910b26080c218805280b3003c01385ff0b3236b408580e7004a05d402c812100d205340e28295008e02041e083530112060c11484e107e22b8c29881530672094c04883ff02ae2a7c5508a9914b2274475c8c9d1a4627b43ad905f06d2070444b80e5130e19d428b82ec81230f0402385ff0b32195c33386690d96198434189c10562024438882470155024619c82290eb60dc452f8953049e259a044c00f052a17fc2cc87bb029d02060a68dad0216009427481a127ba0e8454c814b02a501a602c800f004e042c11380e701221664012817507ee01a427080ed045205140c140698e4e0cec0b283f71a7a298c55584e1153e2a6403481170456088c52c829113ca0204a1e809e80b3003c01385ff0b32042c073802502ea1fbc3f8814d124a089c02c8295028a1cec41b8183011213a46bf806d006606c401e8b27025e4a84236871c811308a40b28add033a26c4555866902ee096c16282410d8a0bdc4314059801e009c01280e70fe2053411387fb0ffa042c076872700b2016c059407b8cc2114c19c8727011208244ed8a6300f502ce085802502ea13a40d2833b15ba2a7c54c82230522279404fc5950889016607380ed004a1fc40a687fb0ffa05d4334824100b2024602d84e881130a3c14b82891eae323c03dcaab1c4601a440a40598e4e05945318aab00d2045c49588630d8a05da01bc65d0a86016418b4027800202fc0bf80e7004a003c013814d0fba2a644f6807b0006066c06385c7014613e439d884915ee00dc3f6407b801e039c0858001004e053404480ed004a1fc40bf80bf0fba2a7c0958a9913da29640ba85ad0e76212404880a309f22bdc3f682a10a2600dc11487671eb20ffc248403783fe212439d81831c8a1eec0ae807b098e15fc22582c308d600da048c0ed10920094073814d017e1f7454f8eb9072a05440a94089804a05fc05f87dd153e29646c282230fe227643938a9913da19740ba85ad011204e4051858f084a2b7c23c829101720922044c0bf004a19743f887dd153e29645508c9d0e4e0bcc6c289d91d4a3ad42a081830932088c0958aa3149a3ae40ba86e9089202441ff835f05360bac41283a10b2e16544a988fd02a6014c34186ab01124522048c599004a18041d081530672032a040c33b05d6254c43b89bd0621009e03180019b5a042c0078081042600040138003012213a41d08153067207141d08153004a039c0a687f10272084c6d6817f0e76072c059839b062a0d6404f8aab1ab2037454d83f10cae0d6c4f7863f1a6e0ec46698420813f0c541ac81df04c20cbc213809e81670094073814d0fe21974211409f904a1cec7b380ff0b420c543ed8e2708410246012807d0479009e00080810272084c6d6817f02160094007818501ce03b404f84e90f4a060c3938139042636b40bf802502ea16b413487fd0ff61d4c0488aad15562ac44e88eb91ab227dc526838d0e2e009c4b980b702a60ce414483690b0a163c05985f503f502de0ba8661130a13a442c8139042605fc01283a7020603ec32e807f0766058c212409183be0cbc21380ff012207ec1c683ff0ce6163c54c82110711027e3d281830272084c6d6817f004a05d419d816503c228a45558153073e077c1818261074e02843bd80fb153e17ac0e689d1021a088c67140018102042c073800f013e071405b8025029a1fc409f8139042636b40bf81750b5a048c54f8aa115322a8c52c89d11d7237640958c9d1a4629340ef830304c20f84213882502d2054c19c844704de000411487670eb60da41ff8897126e23a406a80d880030f841378847135620544e3833906fa1fc417a82a310e60e1c2b788e9021e04443398001126e21bc2c882ea82d31cec0a6802507420d440c18f670ece08ec1f884731ea20e8c7bf4123804a05341be87f102ea16b41668671071a037454d8f930cc219d402e83f10cae269c4ff8123155a2abc52c8eb9193a05e40a9833902d2) (ReplayFast.packedGroup 6 0x3b427b86050b32042c0798007029a05d401281c9096a465406984ed0cae0d841f883ff07fa03ac474823b06520fac3f780330ee60b948bf40679b5a001c0a680ed104e00043a2817f021600940338139042631ec555816509d2031c0928da10e6a24243f78f971c5a10240b983f509fa105c1d887db206218fa063c66d0795019e13e80c7024a0edc07d823d004a042c0bf866d000e038419c836107fa04d46d6814d01da209c000874502ea03643fb81291dca321c54f86bd0d7610cc7b08eb500ce1dac1328ca10a52281c240895b0f19036633a8683019627f45568f6108b216fc2c584a481ab19b441380d50fee15bc19440d5904e198433a8683019627f45568eb508b227cc49c40cd86760fdc1b040cb84e210441cf8862818f0a2c00040c19f26055c3318bf88177218c18d82ba816f101c1f78ae309e502ce16a8129062619d2058c61506e6010204fc39b0772506430b406b80d6203c0d140958d9210c40bb40918e6a1564220847b145e0c9c47e40818e6a10ec1a88f67057201244068415096e0e9493e853a80931834988400780c6001a009c4c51fb9001e6d6809f0102012404a8007004a042c07d8125027213ac0a940078026001c1db8090815f14441418846813f001c0098ce50121019e4e88369021501260338013000e012405782e3012101d610e8388809324943d5850b0e66010427d85ef060e366c26c90f08027004c04a8067000e01240408025024a198c6d681390d82249408587bf013e03ec6988a1b100600b44f68b0103da0a140aa8074813f2494a0d81f5076e02cc0e98075887e1efc401870d046e1dd425984a90a5d01565f082608093004c04a8067000e02e43df89250162015402480510126356c96440498162181c03a87bf0b02249427a8bc909920fcc020832d0091024e492941b03ea2b5c01e40558162181c03a892500aa0ccc02283f303e615cc02440139b5a02dc04a806709d20094085816513b60fdc19d80ed0126001c03a80b9024a04e4331801301f6027c0c190bd01c502e60f689250b021b647ad40b780ce001c059c7bf005902c63038581124a472c38c81f3007a3644196842a815f001c055c7ab0c5a200c37e838e81530ce498c409f8b02030204ec629077d00be0b28aab13b60cec216857d03823f14017409580ce001c043c9250f7e1604401802d085607b41ec8331077e1c7a040c06700ea001a016c8030059019e033800701220204092808702fe36b40858175004a001c03387ab0e660ccc40180aa810f001c0338087012318b455d912a810f20dc4018533065644aa040c067017a001a033c00700ce02743c0810b1b5a04940bf80250cda13a40ba874501022ab45558ab11ec235646a78a4d24a20dfc1f883fd0129020627488030e6a05fc012866d01da1d141cf809102a60ce41388135013e020409c841f010e31ea04fc5890d62098418188250fca13e412181ef02822452040c39d010a020420492c90a320e9441e81da81030e74040809e81230e7c1bd80910b121ac405781df0606291421b82d90e010206040832d090d02760338dad024a042c003809d066605fc012866d02ea1f043a2873510060e840a98339015602a409c8213083e0a941308087884e209404340ab90b202ac5568aab1ec2381c05840ab8d6219b41308439104a102c52340a990061cd41ce809f07e24b241c485cf043a14d43ba409f873a02140408de10756121c0b38353107a3e8a04ec17f004a19b408580070f8213a456e821d1b29025642c8a8f0a3e148c37f85b70d5616142c4808081231cd4401843b010e021441293110e1a09841d2808f03d5021e042870d0fce1f9428c859f057e0ec420480a88103021410c83a907620d6413b4067a1ee001a030c3511579001e031800680b30ce43f893dd02ca152c2be807d085a2a7c4ed8aab05fa20b49bd86510379001e0308dad004e003c04080670742054c02c800702710206492803a80c300940858dad001603b4030815303c213a419c8027001e039c3d281830e4e2c043f78025036e075c0e886570129018600580e701da1e940304073836214b2033c08709d10166012810b02ca276c328846e800f003c003802680af184c2c080bb27ea06d48f281f300a2115c2b18fd3200a0242011c43b14b5002e02c81391b5a009c08580e7004a05d400785ad00ae05340e287f10e76048403380690102060c11484e107fe002c0a983390846199c33a805d00f627fc5568a591eb1002e01280e7029a1fc40408183045213841f883c10e7605d421d83511ea20f9c0aa82b900e60e8c07d800b0a260a84038816b1a6d002e3f884e107fe163c09086750cc21a0c005809d0e22042406a802306d1027646b82968017163c36087f1113212843ad8a5514ae348c6ea89ed14f60f84577830301ca002c17f4081804a039c0a687f102421cec1be817504fa0e840a983390846199c3348675135201ec5568aaf14b23ae464e820080f7471c137852680d31cec1cd83b90c2a0dcc126804080cf0094073810b1b5a016402b814d0fe20df427481a106764f740b28119153e276c5558a59217e08f40e0806680af04e4013800f124a015c03486c100f60204274803b010f20dc49283330f6e384c446809d1fa50206085802507ee01f468c8153033a018203dc7ef02760332034c043004d)) (q (ReplayFast.packedGroup 6 0x102c4ed8aab0382149c041898701662a7c54c829113da0a140f78163090a00244c740238e66009405e87af0c0e13346d28125097236343ce88250cc612cc2d2803525923e6c3f78080803f002c00c80071b5a042c0d084e9004a05944ed87b10e660e840a9857d16d63afa007c00b00320004007806900924b2400f847d028e0d4c04e84e2803f0124964880f1f2e0efc0f98173035a03a400f400f801e04e400c8777000e36b40a6810b004a0684274827d067605944ed8aab012a42fc1f080830e6e26b44c583a102a601f48f782070372177414889e8801f002c00086f9000e36b408580250bb200e40d084e9074200bc0a9400b801e05d40128007029a002c09b80011b5a006408583a102a61be407383b701f6016427483390fe2066c39d80890272108c087858f0cd2199c01191c7155a274475c829105de490c1ed81fc80471b042c7873b06721ddc0ba8025104a20bc41688610c4e008c5568eb91bb20a441688e230e5202ba011c6c10fe2077c03d84270cea3d9c16683fd04560aac16d8aa4801f05d40128007029a002c09b800f000236b400c810b0742054c37c80e7076e03ec02c806909d100660038dad029a042c0ba8025038a03b44138019024a00cc09c8587009a13a40118e470d82198c5558055039e27dc39a87ef0fee1fe41ff81ef00d6198427c81531c62504c19c853d06da13fa024c3bb0e6a20341d2847d0a6d008e0858007029a36b400c81250066013427481390b0e03b441381c500021be40ba802500ce060c27b80610046054c19c825704a604d41f483450e5e10d40248a7d153e2ab481480b307c202ea024ceb91d6a490c174878a80474b2402482b9004501861dd806080cf0edc03383bf00c24b2403881f302e606b400fcde1018a007c0618707016101864068610809b04e40768175004a0cec0b283f71556025485f83e106022a7c4e881c706ce1cb439780db00a500e61e4873500c201bc22d880f07520ec41a980b68067001c0a680ed007213dc0c180330bb2006409281c50e8a00040858607009a025c03b8152812f16246d6882702ea009419c825704a604d41f483450e5a1cbc21a80970d861dac4318a0701b202ca04bc0250cc616246d6882702ea09840e78055155a0ff43fb82df0d0627f422c4077800e071439a843b1e8616948248ae30e1a4e84204801c80d700943318dad04c2073c55583f113ee3d440aa8284809b0184026855b08b501361ce8061080e01aa01cc0330032001c0a680ed038a000408583b7024a03ec03380610b12038413e8dad104e1be40ba80250742054c19c813500721b0c36280770e6e211c4318997129a02cc0f3804d153e2a644bf830b020e04f203bc25d08660d12030c39d07920efc2b08508807300943318589026a36b4413817504c2073c02a8aad15560ff43fb89d105221a0c14f8a15012d00ce6d68007029a03b4413810b004a0684274857d047900666d68007038a000401c8139006601dc0c1801901f600cc0768007038a36b40a6810b009e391c3608aad15563ae46ac80610152054a030c007038a12d430987351b5a053407688270876035432b8a8d0bae03fc70d870c8033001c0a680ed0272027c723858f0d822aac4fb873504da12d47cb84610fd6397c3b984f906a600640aa870d07b900e600381c501da00046d685ff0b3200cc28380a5030603742cc85ff000e0534413810b00c200e40a992a10672031a06ec007029a03b40528183000216640e285ff0066141c6d68827021603cc1d180f502a6031e12b8345084e01aa052c00100ef001c23881c480cf203c29f40398b3217fc64092151c360d646f083ed1c2a0ae46bb4033800e071423881a0800300043a2800702fe36b40a6810b02ea00940338125006604e4109807718f600e40a98339088e04d40598edf024d01de09c8025000e36b40a680c7021500e6012866d000e053408583a301f6160c6984033800e02940d0817f004a019c09280330002042c06e8495007203ec06583f10e92171469b843f15c500e60128dad00ee0e74349803881bb001c05281a100ce049409f817f021600941d180fb01960fc416540cb81c219b41bf8361153e226c7b08264814b05fc0128067024a19b40008745000e36b40a6810b02ea032c09c82130742054c19c80a5083e04d41528433086a11341a183d307fa23a2065c03300ce0e8411f4081884e321a033c033017a0002019c0010e8a05fc0038dad029a042c0ba802501da209c033818309ee06840198139042631ec5568aab155e031c75c8eb51ab2327409290cd22b60e3416a83b5096a19843418a0f09420a4439286b902a6035432b865d0196123c1cd80812036105a06acdad004a073c54d83f10fde118401140cb8cae19741cd91948067001c03381a10f0203b4085803301f6032c09280d506f605b206ac0e102fe0094336814d09ee36b4413813f02a6035416583f106c1035633688991136099450d8d271a463374523839f04b61e1c51983bc819700cc003806703420004030816c8067176400380670342053407684f7030636b441380010e8a04fc0bf810b02ea009407983a302a6095c1298345084e10d40198125026a095c41380cb155a2aac75a8d59219a374c16a81290e5a0b7c06a40cb904e0e7c06588470166281406cca9f1d6a1142019c007029a) (ReplayFast.packedGroup 6 0x26407880b11c4e0efc03d835281ef025c042820b010503d62138262819308844a9828c803b02fc04b873b01f221243fa83d72092032422a801c80db06c403980e1013e3f4a010c02100d90266048808f0582378457183e516420d4a039c1b101d202641a980e1013e01ca075c39b012e024407b80eb029203d2082c24110c5034604880d1087e17b206ac43d057e0352081c6c5086a077a07cc0970e76212404c87f481bf166406f40f7812e0e6c45240f58e861592000c4b1000103ce7ef80008137026c00040f18b520002077c979000103ae1bc800081d316ac00040e595260002071c217000103861228000800f001c1b740df9be6000206ecf2f0001036e00383d481b3488c00040d5866a0002069cd7b0001034614c8000819b0b7400040cb86920002064c2150001031e6a38000818b229c00040c39e52000205dd18d000102de00384008167294400040af92a20002056c989000102a6003895e814f405c00040a59dda000204fc0f9000102766358000812f0d2c0004095881a0002048c4050001022e11c800081030004040808f1e5d020e1df80010696021404080828113000407b839b0c3648442e983f5082a129c0388951046a05ec16b4083811e086c05883a5115102060008085058237843a1840f100e16f203ec001073a10141a581e880f7212c1d88af680f303bc00040779d7a3f4c44540758f7e3e1201fc03f000100ee492803a80cb00041ce83c90956019403a88a70bfa0ea42af407580020e74032860b08b901be0ea800080d700042ff830480cf00043b98b0d24464a841ba85d4806b1fbc01a4061875e000202ec001073a20dc39d805d202e2a4c1548f7507521edc1788cd080bf000405f87af0e6621241188fdb196a1e5c5a784cb098e172a002c0010f5e008c2558005069d017682e800080b3000401f8b1a807700041d6803a809b35c40004049800212d407b861b23be175c07f8b0d1cae05c201ac58901e100ce359805e805f000440187350b3e229c452808f04720452016cdb70001008e1ce8735004500ae3df80b9005900a6000839d00e207741189223082e137427393d0801f001c0074027875a0002011cf330001007e00086130115006e33b83fb06fd0066003879b03221d8a00bc415050d003e32e8492801b0e64000400786ba0002002c0050259000600080070db600040038849004e1ccc05f8025001a04940078a230d56102c51487af0e921e5c2f28138801f000405f800d024a16240038849004e1d14012817f021613a420d816512da2a7c5148a471ec203243a48138801b001c05e80268013101c66b4007800224440048745000202fc003814d021605d4012817f0cba003c09280170782006409c8213001a286c06f89ed1966032c212815307e24c6a006c213027204942c4802502fe19740ba8ae701a234fc650800d25e60c945148a470a2e046c23c8319067a0aca006c7f70ff201744ff84a5001a11dc2ab8028803300042ec8017088202fc00781250b1200940bf865d000e0024076814d021605d439a801b030613dc00c80fb18be286c6938f6119ba291c54f8d811f2602cc3f78a03037e156451788fd1e9a06bc431825508a100660008441017e00940bf865d021603cc1d18275004602fc2c485a50e6a02fc012817f0cba34e46e682a70026006435584f90fde0c9200dc001017e003c0928589004a05fc32e800700121d14076814d021609f41d0815306720edc07d85c10036032c62f872f07fa286c6938529045a31c45238107134217ec6c082ef1029006639a80910ab24b245a191cc802f000405f800f024a1624012817f0cba001c076814d021605d427481a5067605941fb8add019a25b454f8a99026a29ec06580db0e5a1cbc4f280fb088622d44de8017030613dc112802b06220ed40af88ec802f05d4076872f0e5a23844d288b5004a042c0b28a7b02fe001c0a6827d074e064c2948153059e0b243bc91e70ada268a007c009000202fc0bf80ed001e006409c84b50882042c39a80170306007c07d802f02a63cb405680ff03660b045718f4d08120e5c7cb820c805f005474f80a8803f00040bf8019017e009432e8735002e110408583a302a609d419c801f01fe008e571820507e201d200fc61b0e6a12d48ca8db308063e5c037852b0539005e09c80bf004a005c6d0890901f63cb43f7815325e63bea00cc10b000216647968153067202fc012817f0cba34e42578019039218044ae81a9061100662cc8d39095e181403c8db301a63e5c1b083f10121003e0048001017e00940bf865d000e03b40a6810b02ea13a40d2833b02ca2b7454f8a9914f608744f6800f0272084c051858f084a0e4c27c829102be0584392872d0e5e12d422188b516121dc447687ef0f421f1c43583b503060c74341400f804a000405f817f0cba042c27480cd01a60724004400b820a3b1a004c027122200060038dad029a042c0ba802500321ddc00587450e66003c00f83c1000204e4360802f024a00cc0a98339001204d401140339b5a001c012814d0d82163c399810b00d62094416840b1452029a017c00b017a0062011c6630b121ddc02a82610fee1fe45568aab0d961c5c14889f70816262c14281ef1a6e12140d78549131d00066d680010032002c0078023003d002619c81350cc61624416882f104a))) (q (q (ReplayFast.packedGroup 6 0x5d40768dad104e07140bf80070d62197471682610fde1fe43fb8aad15562ac439a8dd91d6a27dc526804d030613dc69290cd002e0494024809b01f604e42c78cf122b6109437381ef23462bf200bc01102ea209c2c48285030e02dc1e1815b078a1cb41b14007804a05d4008817f01da36b4413800d02a6005c092866d003204e41098c7b000e34947728ab11ec237640ca87f9149a220c1e6401980220094007839d02fe005c092866d001a054c0768dad104e071400c8ee5190e1aac213842d09d203dc05740198022003c0e28735073a005c006815301da36b441387ef009a060c12b806100320354243849701ee00a40cf802d0ab6086200cc15309d207649de401780220094007800d02a605fc0768dad104e071402480fb002e04e41098c7b021e2ab475c8dd90bce226c98c80270305005e007839b038a12d400b860103924ecc0774011829a003e006800f0032004405d80aa801f018c0ba8025001e04940bf866d0055007e44c87588033023401280110f6a00bc00f81390d820064492800d02a6003c09286630b1220dc0228f73065a018407d8883085e28a427489f700420944139815525720d4c04e401980c6009400f800f042605fc00681390032054c092802f0cc6162407388591b5a07c419192f3038610cc4418a4715560f7a00cc011106e1fbc12f802502ea00340318dad01ce1fec3fe8153001e049401786630b1200443bb885902fe1ac406d8f6105f204e4011814307822a6400c402f805e010c008402f804a05d4007812502fe19b405f802b801a054c6d6806101f6007c09c8213110637640034023804a161c336815309d207646f582c71555007e17c8010801f004405e8063001e008c0088925003e1cec41b802100d9007e007801100d2008a007c02502ea00340a9817f1b5a018407d801f0272003c012801f0272084c0bf80231b5a00443bb811f0375007e00f8023804600ec0084023804e060c0bf84e91b5a018407d80e7001a054c0ec802b004623e409c402b804a05d421686b116e62ab45558eb91ab20e0c72e86710f1e407412781070cc21a0c4a987110df5008e02e8010803f037c008c0630056007c01180110e6a200c01780311d7a01d40684031924a083a017c02502ea024409286630b12025c1e08dad02fe1ac42ef8a1b1532291430e92510f361c040c680a88057008c00f802b1b5a04e436081250b1213a4006815303b210b4030919301f500ae008802b1b5a0044011801f004a05d40bf81250cc61efc400849900fe3882016d2c9014a05cc07e80b300e1008e01180810021008e0178825005a004439a80231b5a021c0128139024a161c0bf866d18f61efc170402f805e0042016c01110061cd41cd80a701ca12bc1d480d92549008e03e84e9002200b40c18dad01da008c0a981d904ae10b41a28011104a00ba00fd0f7002336b400f80570022009409c86c1024a198c073800d02a6018407d83231105004600f8057009601cc01380910126014430380b90b02024449280d5026600c40208721002213240f980710a6a318a02bc01f009601cc013805b0b02025c4928057201e4a8434a80d1066201da039c0270306007c03981250b1213a407680e70e4e36b40068153085a095c1b5407389d2007c07680e70e4e36b403080fb00e604e42c7800d02a6076421683ce80e7012c27480ed01ce1c9c6d681a702a60764216802703061e9465d89df191e374c412816e809700940ba801f01ce36b4076817f00960f0404b809100e604942ef8a1b1532494433887fd003101ce012817502fe1ac4073872700c2003407d8153004e060c3d28085104a01cc09c800f802a3764007407381061804039408593aa0982041c0250d621fbc7e9880925e6027c555832f01c101ce2cc8027012203540398741019a03440a4804101c61fa203fcf61001d012e2748dad003e05fc0768859004e060c025815303b20372025c1831b5a05fc076804b004a05d407387a509d21ac432e8727010638b41308d250ffa1fec5568aab07f63ad44fb8683240243343c289530a8e01fa041c02509d21ac432e8831106601fc0128175106620c407387a50d6219743938f9325e62a7c54c8aab14b227b47e081df19b20f1c064884680ff00940ba80e70ffa1fec0418aab15623564526901d00fe0412041c02502ea1fec3fe8fc103be0af4050892b1546078c843401f810a020c00f8125010a03b407387271b5a13a4006815303b210b4013818304ae03ac09c858706d503ae07680e70f4a10b43938cbb13be323c6e98825124a16040189439077d007e04283b90736029c00f408582ea00940738dad01da05fc07f80eb024a021436e807d02710216042807d013a03d409c40eb81fe009c075401b804a05d4073801b0f1e198207fc00d03b2054c274817f1b5a03b401380dd030503e603080fa81bb00940ba80e70f4a114c12b842d19760d144ed8eb91062295c6ac8aad1b3e19c480e8fc110d100d6331803502ad023e04780dc812b025c74b80ff011603e440680951f2d030e2d280c282131cd404b809115c61fd205dc0270e6618b43d58803106e0bc440080f10fca0e047ed8c590ab9023e04780bb004e09d207bc735074a20342bb8b63043214040bd40afa592025c05283e702e650ca04ac09f015d020e041809501ed02c639d80d5012e) (ReplayFast.packedGroup 6 0x3a5c58d80d300c20662001c0070002017c6d684e9001a054c2168003000a00240128007024a198c2c480010e761ebc005813905c22bba005c007004a009c00087af01961cec3a48259104a1dbc3f78c868013001c000806101f610bc0358138800b001c001800d02a636b4274800100ca04e40038001017a0494030858701f63b1432886c71d72002a001c00d02a636b4274817f00061ac45b98aad15563d846ac8007004a000439d87af017a00d4092400382fe00340a98dad09d2001c01280010e761ebc05e8005024a04e46f583371555000600380030db6003c0038011004a039c3f88003017e000400e81250cc6055c54c89ed0012001c00080970006009c39d809101aa110451189ef15c635ba004c00702fe02fc1ca8139084a05540634001800e000c36d8003001a008c0088025000e000c07387f1017e05fc0ff8001024a162426686a309f20c5c35584671f1900060128011000e003c00180bf01ce05fc3ee8a9913da212439d800d02a600a409c80a3002e13e407d8355054214e40004003802205d401280070006049400c801b02fe00546d680e7004e060c048800d023a1aac360813918ce2cdc2d28de100c22462001c00f004a00440038dad0032005404b8b1b02721b0400d817f0c26039c3f880270006018400680fb00a2054c004842706a62bbc91584cb0aea2ab452a84ef1d72126400f8cbc80130244309809700122b8c1ab401b802200940ba80151b5a039c01381830fba1ac454c801b023a049200dc025000e36b432e8097163604e42c7809112b1006600c8007001e00440128125002a36b407387f101620354078817f069a19b49288497153e2a64551813904263d846ec8d23149a161c1c8830304c216e415b8701102a21740c5899303c900660038015062a0224003800f07360054013873b00d2024406a80f101a204fc1eb8d37008207dc59d807b076211cc1a087ed07c6086a00ac01102ea009400c81251b5a039c01381830036005413c8138802b003c0088175004a001c6d68019024a039c3f8801b25062a644f68d23153e13a4013800303061764010815303b210b400a8b7318d20404162817f0d5606f44128c671b5217c427c92e28043001c0088175004a049407380270306099c0bf86b10239006e01281750022006409284e91b5a039c01081390b0e00340a981d9085a00ac5568aab1d720a446ac87290e5604a400d886d02220e12015c00f004a05d4008842d004e000c07387f1030604042c3826f07c20c040058a991d720a441a387290a220e12010c011004a001c09280e70fe21cec02384cd02fe494454f8a991d72348c0068df102a500660038011001e00940ba801909d236b407387f1004e000c0c1873b001a054c0ec842d0202008409c86c108462bbc8488d190cd2199c55587290e560fe433089e702b626e41578196804301640034019800e0c54062839b1949005600880251ace1f72005c011004a05d454f8aad04de0c02003c00701da0034013801900162444008802502ea02fc0a9818304ae0084092813909ee05fc109806101f6043c00a870f145a28c46ec879b025235ac7ab82811a1e3b1c05b4021802200940ba81390b1e0084024817f042603ec32e8e81021e28a45188dd90e1e4bcc7ab8a490ff21fdc76386e7016e0dfa005c011003203b401384f703060034003802b00261b5c030800b01f5004e39a809108822b8c061400b804a00440a980bf024a16240bf825709d20764019800b0182113c54f8aa10e5e1cb47b08eb9193a1d8c65d803701ae10a4029400b802205d401280bf0cba1cd412b87ef0ff21fdc016872f0e5a056c00585a51b9a031425480130ee613e410e8da9146e3d840ac8762801702fc2c48735011603cc3b782b509ce13744ed800b061900b6008802502ea1fdc3fc87ef0b1219741f484130522209441583fb146e1f9433a84f90b9207ba015c0190e6a0034014c03f1d41006600780ed001a009c00380e7019e006448880238272039c0a980bf02fe005c07c4019804a00440ba872702a6060c12b84f7017e1b5c0bf865d0fba05f41738a9f024a126475a80ad1b62014425d800f0c02147200bc011004a1f747d58014800f003c0128011001a054c00c800701da36b441381c5004204943318027030613dc01181390d82471c02a80851a4a2aac3fc87f70e5e27dc00b40238022003c01280ed001a054c0e280270306095c27b8019000e008409286631b5a209c2ec8023250601546438a9f0d861b142198eb50466211a011c0250022003c00386070bb203b40e28735004e13dc0c18019004204943318589001a054c6d688270fde1fe43fb802301aa00f4030805100562ab412d8029084e12cc2bd80e9238a13ba015c0110306095c27b8eb91d6a374c3c584bb28521e0a014c01102ea025c413841110ce096c081842710c6002489d86748047004401281750fee1fe40a98257104e13a40ec91131c560fa45568aab07f61cb475a89f70cea1e2c50183d080431cd425a861300ce03647cb92a1013e175a00cc00f002203b40e28007003204e402781251b5a009c0c184f7001a054c12b808f002200940ba8153104e13a40ec9113085a2ab45558eb91bb23ad46ac838b061e044c0fc4019802200340a98dad007213a40ec9113085a009c55680b50305001e0078011004a)) (q (ReplayFast.packedGroup 2 0x2c092866301b6376444180f8801700240068153000a04e4001800100c203ec0878a53084e0422004c007004a00340a980050272000c04880970002026407880b10fde20347cb817f042602bc0b98061084e10fc1a98de101f604c41d88079245613445a98a9924a20492002c0070006024404b80011d5e) (ReplayFast.packedGroup 1 0x38001000a000c04a800d00de3e5c04b8e97017e009c39d80d50026031c511841d02d635ba002cdad02ea00940028139001a054c00486c10b1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2778 u53 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1502 u32 32),(R Z4120 u60 60),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u100 Z2251 100)⟩,⟨⟨(R u7 Z297 7),Z2898,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z954,Z3830,Z954,Z954⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z472,Z3292,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3941,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z633,Z3437,Z633,Z633⟩,⟨Z1339,Z4017,Z1339,Z1339⟩,(R u100 Z2054 100),Z2607⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3712,Z849,Z849⟩,⟨Z1525,Z4138,Z1525,Z1525⟩,(R u100 Z2267 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u92 Z986 92),Z3877,(R u92 Z986 92),(R u92 Z986 92)⟩,Z1710,Z2377⟩,⟨⟨Z510,(R u96 Z3308 96),Z510,Z510⟩,⟨(R Z1187 u32 32),Z3961,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1923 6),Z2486⟩,⟨⟨(R u70 Z670 70),Z3488,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 (R u92 Z1406 92) 96),Z4038,(R u96 (R u92 Z1406 92) 96),(R u96 (R u92 Z1406 92) 96)⟩,(R u121 Z2102 121),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2838,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3756,Z889,Z889⟩,⟨(R u96 Z1564 96),Z4157,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2307⟩,⟨⟨(R u65 Z399 65),(R (R Z3179 u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1048 117),Z3903,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1768 u36 36),Z2394⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3335,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1229 57),Z3979,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1965 7),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u7 Z704 7),Z3524,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1428,Z4057,Z1428,Z1428⟩,Z2147,Z2686⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2866,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z921,Z3784,Z921,Z921⟩,(R u96 Z1617 96),Z2334⟩,⟨⟨Z437,Z3231,Z437,Z437⟩,⟨(R u70 Z1091 70),Z3923,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1833 100),Z2420⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨Z1275,Z3999,Z1275,Z1275⟩,(R u71 Z2000 71),(R Z2567 u58 58)⟩,⟨⟨Z746,Z3578,Z746,Z746⟩,⟨Z1466,Z4079,Z1466,Z1466⟩,Z2188,(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2783 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3661,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1510 96),Z4124,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2255⟩,⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z964,Z3837,Z964,Z964⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z478,Z3296,Z478,Z478⟩,⟨(R u71 Z1146 71),Z3945,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2462⟩,⟨⟨(R u6 Z642 6),Z3445,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4023,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u57 Z2070 57),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2812,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3718,Z860,Z860⟩,⟨Z1545,Z4143,Z1545,Z1545⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u92 Z3096 92),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z3881,Z1000,Z1000⟩,(R u100 Z1722 100),Z2381⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨(R u96 Z1194 96),Z3965,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1938 70),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u92 Z1410 92),Z4042,(R u92 Z1410 92),(R u92 Z1410 92)⟩,(R u121 Z2109 121),Z2660⟩⟩,⟨⟨⟨Z141,(R u117 Z2843 117),Z141,Z141⟩,⟨Z897,Z3760,Z897,Z897⟩,⟨(R u96 Z1569 96),(R Z4165 u60 60),(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2317⟩,⟨⟨(R u65 Z408 65),(R (R Z3184 u58 58) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3907,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1777 100),Z2401⟩,⟨⟨(R u92 Z556 92),Z3351,(R u92 Z556 92),(R u92 Z556 92)⟩,⟨(R u121 Z1246 121),Z3983,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1973 7),Z2544⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1450,Z4062,Z1450,Z1450⟩,Z2158,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2880 u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z931,Z3791,Z931,Z931⟩,(R u96 (R u92 Z1624 92) 96),Z2339⟩,⟨⟨Z448,(R (R Z3236 u59 59) u64 64),Z448,Z448⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1841 100),Z2425⟩,⟨⟨Z607,Z3408,Z607,Z607⟩,⟨(R (R Z1293 u28 28) u58 58),Z4003,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2005,Z2583⟩,⟨⟨(R u96 Z768 96),Z3593,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R Z1477 u125 125),Z4083,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2194 u44 44) u59 59),(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2787 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1514,(R Z4129 u60 60),Z1514,Z1514⟩,Z2259⟩,⟨⟨(R u71 Z311 71),(R u57 Z2923 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z975 u28 28),Z3854,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u65 Z1682 65),Z2366⟩,⟨⟨Z490,(R u96 Z3300 96),Z490,Z490⟩,⟨(R u71 Z1153 71),Z3949,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2469⟩,⟨⟨(R u6 Z650 6),Z3463,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u92 Z1354 92),Z4028,(R u92 Z1354 92),(R u92 Z1354 92)⟩,(R u57 Z2078 57),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3724,Z873,Z873⟩,⟨Z1550,Z4147,Z1550,Z1550⟩,Z2297⟩,⟨⟨(R u1 Z376 1),(R u57 Z3106 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3885,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1730 100),Z2385⟩,⟨⟨Z525,Z3321,Z525,Z525⟩,⟨(R u96 Z1204 96),Z3971,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1946 70),(R Z2511 u53 53)⟩,⟨⟨(R u7 Z688 7),Z3509,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 (R u92 Z1414 92) 96),Z4047,(R u96 (R u92 Z1414 92) 96),(R u96 (R u92 Z1414 92) 96)⟩,Z2124,Z2677⟩⟩,⟨⟨⟨Z188,(R u117 Z2847 117),Z188,Z188⟩,⟨Z902,Z3767,Z902,Z902⟩,Z1573,(R Z2326 u125 125)⟩,⟨⟨Z417,(R (R Z3205 u122 122) u125 125),Z417,Z417⟩,⟨(R u6 Z1071 6),Z3911,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,Z2411⟩,⟨⟨(R u92 Z567 92),Z3373,(R u92 Z567 92),(R u92 Z567 92)⟩,⟨(R u121 Z1255 121),Z3987,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1978 7),Z2551⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1454,Z4068,Z1454,Z1454⟩,(R Z2166 u122 122),Z2695⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2884 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z942,Z3820,Z942,Z942⟩,(R u96 (R u92 Z1632 92) 96),Z2343⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨Z1110,(R Z3933 u60 60),Z1110,Z1110⟩,(R u100 Z1848 100),Z2431⟩,⟨⟨Z613,Z3415,Z613,Z613⟩,⟨Z1303,(R Z4009 u60 60),Z1303,Z1303⟩,(R Z2033 u36 36),(R Z2591 u122 122)⟩,⟨⟨Z778,Z3602,Z778,Z778⟩,⟨Z1481,Z4088,Z1481,Z1481⟩,Z2214,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3696,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u96 Z1519 96),Z4133,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R u100 Z2263 100)⟩,⟨⟨Z315,(R u57 Z2927 57),Z315,Z315⟩,⟨(R u92 Z979 92),Z3873,(R u92 Z979 92),(R u92 Z979 92)⟩,Z1693,Z2371⟩,⟨⟨Z500,Z3304,Z500,Z500⟩,⟨Z1163,Z3957,Z1163,Z1163⟩,(R u6 Z1915 6),Z2482⟩,⟨⟨(R u70 Z661 70),Z3479,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 (R u92 Z1402 92) 96),Z4032,(R u96 (R u92 Z1402 92) 96),(R u96 (R u92 Z1402 92) 96)⟩,(R u121 Z2093 121),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2834 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3739,Z880,Z880⟩,⟨(R Z1558 u32 32),Z4152,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2302⟩,⟨⟨(R u1 Z385 1),(R u57 Z3118 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1039 117),Z3897,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1744,Z2389⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,⟨(R u57 Z1220 57),Z3975,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1951 70),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z697 7),Z3517,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 (R u92 Z1419 92) 96),Z4053,(R u96 (R u92 Z1419 92) 96),(R u96 (R u92 Z1419 92) 96)⟩,(R (R Z2140 u44 44) u58 58),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2859,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z911,Z3778,Z911,Z911⟩,Z1579,Z2330⟩,⟨⟨Z428,(R (R Z3209 u122 122) u125 125),Z428,Z428⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1826 100),Z2415⟩,⟨⟨Z586,Z3380,Z586,Z586⟩,⟨(R u121 Z1261 121),Z3995,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1459,Z4073,Z1459,Z1459⟩,Z2170,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2888,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z949,Z3826,Z949,Z949⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z466,(R (R Z3260 u123 123) u125 125),Z466,Z466⟩,⟨(R u7 Z1122 7),Z3937,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2435⟩,⟨⟨Z622,Z3427,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4013,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2045,Z2595⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,⟨Z1490,Z4115,Z1490,Z1490⟩,(R Z2220 u123 123),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2780 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1505 u32 32),Z4121,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2252⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2899,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z955,Z3831,Z955,Z955⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨Z473,Z3293,Z473,Z473⟩,⟨(R u7 Z1130 7),Z3942,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u117 Z1881 117),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3439,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4018,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2061,Z2610⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3713,Z854,Z854⟩,⟨Z1526,Z4139,Z1526,Z1526⟩,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u92 Z988 92),Z3878,(R u92 Z988 92),(R u92 Z988 92)⟩,(R Z1715 u36 36),Z2378⟩,⟨⟨Z512,(R u96 Z3309 96),Z512,Z512⟩,⟨(R Z1189 u32 32),Z3962,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1924 6),Z2487⟩,⟨⟨(R u70 Z673 70),Z3491,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 (R u92 Z1407 92) 96),Z4039,(R u96 (R u92 Z1407 92) 96),(R u96 (R u92 Z1407 92) 96)⟩,(R u121 Z2104 121),Z2648⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3757,Z892,Z892⟩,⟨(R u96 Z1565 96),(R Z4162 u60 60),(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2309⟩,⟨⟨(R u65 Z402 65),(R (R Z3180 u58 58) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3904,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1769 u36 36),Z2396⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3337,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1231 57),Z3980,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1967 7),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u7 Z706 7),Z3531,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1431,Z4059,Z1431,Z1431⟩,Z2150,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2869,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z924,Z3786,Z924,Z924⟩,(R u96 (R u92 Z1618 92) 96),Z2335⟩,⟨⟨Z440,(R (R Z3232 u59 59) u64 64),Z440,Z440⟩,⟨(R u70 Z1093 70),Z3924,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1836 100),Z2421⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4000,Z1277,Z1277⟩,(R u71 Z2002 71),Z2568⟩,⟨⟨Z752,Z3579,Z752,Z752⟩,⟨Z1468,Z4080,Z1468,Z1468⟩,(R (R Z2191 u44 44) u59 59),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2784 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3663,Z814,Z814⟩,⟨(R u96 Z1511 96),Z4125,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2256⟩,⟨⟨(R u71 Z308 71),Z2909,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z967,Z3839,Z967,Z967⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨Z480,(R u96 Z3297 96),Z480,Z480⟩,⟨(R u71 Z1148 71),Z3946,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1890 117),Z2463⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4024,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2072 57),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2813,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3719,Z863,Z863⟩,⟨Z1546,(R Z4144 u60 60),Z1546,Z1546⟩,Z2280⟩,⟨⟨Z368,(R u92 Z3097 92),Z368,Z368⟩,⟨Z1004,Z3882,Z1004,Z1004⟩,Z1724,Z2382⟩,⟨⟨Z521,Z3318,Z521,Z521⟩,⟨Z1196,Z3966,Z1196,Z1196⟩,(R u70 Z1940 70),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u92 Z1411 92),Z4044,(R u92 Z1411 92),(R u92 Z1411 92)⟩,Z2112,Z2674⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u117 Z2844 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z898,Z3761,Z898,Z898⟩,⟨(R u96 Z1570 96),(R Z4166 u60 60),(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2320⟩,⟨⟨(R u65 Z409 65),Z3198,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z3908,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1778 100),Z2404⟩,⟨⟨(R u92 Z561 92),Z3352,(R u92 Z561 92),(R u92 Z561 92)⟩,⟨(R u121 Z1249 121),Z3984,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1974 7),Z2545⟩,⟨⟨(R u71 Z720 71),Z3547,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1451,Z4063,Z1451,Z1451⟩,Z2161,Z2691⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2881 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z933,Z3792,Z933,Z933⟩,(R u96 (R u92 Z1626 92) 96),Z2340⟩,⟨⟨Z450,(R Z3237 u59 59),Z450,Z450⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1842 100),Z2427⟩,⟨⟨Z609,Z3410,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4004,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2586⟩,⟨⟨Z769,Z3595,Z769,Z769⟩,⟨(R Z1478 u125 125),Z4084,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2195 u44 44) u59 59),(R (R u117 Z2751 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2788 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3684,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4130,Z1516,Z1516⟩,(R u100 Z2260 100)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2924 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z976 u28 28),Z3861,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u65 Z1684 65),Z2367⟩,⟨⟨Z493,Z3301,Z493,Z493⟩,⟨(R u71 Z1155 71),Z3950,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,Z2470⟩,⟨⟨(R u6 Z651 6),Z3469,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1362,(R Z4029 u60 60),Z1362,Z1362⟩,(R u57 Z2080 57),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3733,Z875,Z875⟩,⟨Z1552,Z4149,Z1552,Z1552⟩,Z2299⟩,⟨⟨(R u1 Z377 1),(R u57 Z3111 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z3886,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1731 100),Z2386⟩,⟨⟨Z526,Z3323,Z526,Z526⟩,⟨(R u96 Z1207 96),Z3972,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1947 70),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z691 7),Z3510,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u92 Z1416 92),Z4048,(R u92 Z1416 92),(R u92 Z1416 92)⟩,Z2126,Z2678⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z903,Z3773,Z903,Z903⟩,Z1575,(R Z2327 u125 125)⟩,⟨⟨Z421,(R (R Z3206 u122 122) u125 125),Z421,Z421⟩,⟨(R u6 Z1073 6),Z3912,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,Z2412⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨(R u121 Z1257 121),Z3988,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1979,Z2554⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1455,Z4069,Z1455,Z1455⟩,(R Z2167 u122 122),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2885 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z945,Z3823,Z945,Z945⟩,(R u96 Z1637 96),Z2345⟩,⟨⟨Z457,Z3257,Z457,Z457⟩,⟨(R u7 Z1116 7),(R Z3934 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1849 100),Z2432⟩,⟨⟨Z616,Z3417,Z616,Z616⟩,⟨(R u92 Z1307 92),(R Z4010 u60 60),(R u92 Z1307 92),(R u92 Z1307 92)⟩,(R Z2034 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R u96 Z781 96),Z3610,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1486,Z4089,Z1486,Z1486⟩,(R Z2217 u123 123),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3707,Z840,Z840⟩,⟨(R u96 Z1520 96),Z4134,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R u100 Z2264 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z3874,Z980,Z980⟩,Z1698,Z2372⟩,⟨⟨Z501,(R u96 Z3305 96),Z501,Z501⟩,⟨Z1170,Z3958,Z1170,Z1170⟩,(R u6 Z1918 6),Z2483⟩,⟨⟨(R u70 Z664 70),Z3481,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u92 Z1403 92),Z4033,(R u92 Z1403 92),(R u92 Z1403 92)⟩,(R u121 Z2096 121),Z2643⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2835 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3746,Z882,Z882⟩,⟨(R u96 Z1561 96),Z4154,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2303⟩,⟨⟨(R u1 Z386 1),(R u57 Z3124 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3898,Z1041,Z1041⟩,Z1746,Z2390⟩,⟨⟨Z538,Z3328,Z538,Z538⟩,⟨(R u57 Z1223 57),Z3976,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 (R u92 Z1420 92) 96),Z4054,(R u96 (R u92 Z1420 92) 96),(R u96 (R u92 Z1420 92) 96)⟩,(R (R Z2141 u44 44) u58 58),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2860,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z913,Z3780,Z913,Z913⟩,Z1586,Z2331⟩,⟨⟨Z431,(R Z3210 u122 122),Z431,Z431⟩,⟨Z1079,Z3920,Z1079,Z1079⟩,(R u100 Z1827 100),Z2416⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨Z1263,Z3996,Z1263,Z1263⟩,(R u71 Z1994 71),(R Z2563 u58 58)⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,⟨Z1460,(R Z4074 u60 60),Z1460,Z1460⟩,Z2181,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2890,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z950,Z3827,Z950,Z950⟩,(R u1 Z1649 1),Z2353⟩,⟨⟨Z468,(R Z3261 u125 125),Z468,Z468⟩,⟨(R u7 Z1124 7),Z3938,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1857,Z2437⟩,⟨⟨Z625,Z3432,Z625,Z625⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,(R u100 Z2048 100),Z2600⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1491,Z4116,Z1491,Z1491⟩,(R Z2221 u123 123),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2781 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1508 96),Z4122,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2253⟩,⟨⟨(R u71 Z301 71),Z2906,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z957,Z3833,Z957,Z957⟩,(R u1 Z1659 1),Z2359⟩,⟨⟨Z474,(R u96 Z3294 96),Z474,Z474⟩,⟨(R u71 Z1139 71),Z3943,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u117 Z1884 117),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3441,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4021,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2064,(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨Z856,Z3715,Z856,Z856⟩,⟨Z1532,Z4140,Z1532,Z1532⟩,(R u100 Z2269 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z990,Z3879,Z990,Z990⟩,(R Z1716 u36 36),Z2379⟩,⟨⟨Z513,(R u96 Z3310 96),Z513,Z513⟩,⟨(R u96 Z1191 96),Z3963,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1925 6),Z2488⟩,⟨⟨(R u70 Z674 70),Z3495,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 (R u92 Z1408 92) 96),Z4040,(R u96 (R u92 Z1408 92) 96),(R u96 (R u92 Z1408 92) 96)⟩,(R u121 Z2106 121),Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3758,Z894,Z894⟩,⟨(R u96 Z1566 96),Z4163,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2311⟩,⟨⟨(R u65 Z403 65),(R (R Z3181 u58 58) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,Z3905,Z1057,Z1057⟩,(R u100 Z1774 100),Z2398⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3339,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1232 57),Z3981,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1968 7),Z2541⟩,⟨⟨Z709,Z3534,Z709,Z709⟩,⟨Z1434,(R Z4060 u60 60),Z1434,Z1434⟩,Z2154,Z2688⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2871,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z925,Z3787,Z925,Z925⟩,(R u96 (R u92 Z1619 92) 96),Z2336⟩,⟨⟨Z442,(R (R Z3233 u59 59) u64 64),Z442,Z442⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1837 100),Z2422⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4001,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2003 71),Z2570⟩,⟨⟨(R Z760 u32 32),Z3589,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1471,Z4081,Z1471,Z1471⟩,(R Z2192 u44 44),(R (R u117 Z2747 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2785 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3665,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1512,Z4126,Z1512,Z1512⟩,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z309 71),Z2910,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z972 u28 28),Z3840,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z481,Z3298,Z481,Z481⟩,⟨(R u71 Z1150 71),Z3947,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u117 Z1892 117),Z2464⟩,⟨⟨(R u6 Z647 6),Z3454,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u92 Z1349 92),Z4025,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u57 Z2074 57),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2814,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z3721,Z868,Z868⟩,⟨Z1547,Z4145,Z1547,Z1547⟩,Z2283⟩,⟨⟨(R u1 Z370 1),(R u92 Z3098 92),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1009,Z3883,Z1009,Z1009⟩,Z1725,Z2383⟩,⟨⟨Z522,Z3319,Z522,Z522⟩,⟨(R u96 Z1198 96),Z3967,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1941 70),(R u57 Z2502 57)⟩,⟨⟨Z682,Z3505,Z682,Z682⟩,⟨(R u96 (R u92 Z1412 92) 96),(R Z4045 u60 60),(R u96 (R u92 Z1412 92) 96),(R u96 (R u92 Z1412 92) 96)⟩,Z2117,Z2675⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u117 Z2845 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z899,Z3762,Z899,Z899⟩,⟨Z1571,Z4167,Z1571,Z1571⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3200,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3909,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1780 100),Z2409⟩,⟨⟨(R u92 Z563 92),Z3353,(R u92 Z563 92),(R u92 Z563 92)⟩,⟨(R u121 Z1251 121),Z3985,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1976 7),Z2547⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1452,Z4066,Z1452,Z1452⟩,(R Z2164 u122 122),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2882,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z3816,Z937,Z937⟩,(R u96 Z1627 96),Z2341⟩,⟨⟨Z451,Z3245,Z451,Z451⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1846 100),Z2429⟩,⟨⟨Z610,Z3412,Z610,Z610⟩,⟨(R (R Z1295 u28 28) u58 58),Z4007,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2019,(R Z2588 u122 122)⟩,⟨⟨(R u96 Z775 96),Z3596,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1479 u125 125),Z4086,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2196 u59 59),(R (R u117 Z2752 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3689,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1517,Z4131,Z1517,Z1517⟩,Z2261⟩,⟨⟨(R u71 Z313 71),(R u57 Z2925 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z977 u28 28),Z3866,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u65 Z1685 65),Z2368⟩,⟨⟨Z495,Z3302,Z495,Z495⟩,⟨(R u71 Z1156 71),Z3951,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),Z2471⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,Z4030,Z1365,Z1365⟩,(R u57 Z2081 57),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2829 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3735,Z876,Z876⟩,⟨Z1553,(R Z4150 u60 60),Z1553,Z1553⟩,Z2300⟩,⟨⟨(R u1 Z379 1),(R u57 Z3112 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3895,Z1035,Z1035⟩,(R u100 Z1733 100),Z2387⟩,⟨⟨Z527,Z3324,Z527,Z527⟩,⟨Z1212,(R Z3973 u60 60),Z1212,Z1212⟩,(R u70 Z1949 70),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u7 Z694 7),Z3512,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u92 Z1417 92),Z4049,(R u92 Z1417 92),(R u92 Z1417 92)⟩,Z2135,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3775,Z905,Z905⟩,Z1576,(R Z2328 u125 125)⟩,⟨⟨Z424,(R (R Z3207 u122 122) u125 125),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2413⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R u121 Z1258 121),Z3993,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1988 71),Z2557⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1456,Z4070,Z1456,Z1456⟩,(R Z2168 u122 122),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2886,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z947,Z3824,Z947,Z947⟩,Z1640,Z2346⟩,⟨⟨Z460,(R (R Z3258 u123 123) u125 125),Z460,Z460⟩,⟨(R u7 Z1118 7),Z3935,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1850 100),Z2433⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,⟨(R u92 Z1309 92),Z4011,(R u92 Z1309 92),(R u92 Z1309 92)⟩,(R u100 Z2042 100),(R Z2593 u122 122)⟩,⟨⟨(R u96 Z784 96),Z3613,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,Z2218,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3708,Z845,Z845⟩,⟨(R u96 Z1522 96),Z4136,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z3875,Z981,Z981⟩,Z1699,Z2374⟩,⟨⟨Z504,(R u96 Z3306 96),Z504,Z504⟩,⟨Z1176,Z3959,Z1176,Z1176⟩,(R u6 Z1920 6),Z2484⟩,⟨⟨(R u70 Z667 70),Z3483,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u92 Z1404 92),Z4034,(R u92 Z1404 92),(R u92 Z1404 92)⟩,(R u121 Z2098 121),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2836 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3749,Z884,Z884⟩,⟨(R u96 Z1562 96),(R Z4155 u60 60),(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2304⟩,⟨⟨Z391,Z3158,Z391,Z391⟩,⟨(R u117 Z1043 117),Z3901,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1760,Z2392⟩,⟨⟨(R Z548 u28 28),Z3331,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u57 Z1225 57),Z3977,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z701 7),Z3521,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u92 Z1421 92),Z4055,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R Z2142 u58 58),Z2684⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z916,Z3782,Z916,Z916⟩,(R u96 (R u92 Z1614 92) 96),Z2332⟩,⟨⟨Z433,Z3211,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1828 100),Z2418⟩,⟨⟨Z592,Z3384,Z592,Z592⟩,⟨Z1269,Z3997,Z1269,Z1269⟩,(R u71 Z1997 71),(R Z2565 u58 58)⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,⟨Z1462,Z4075,Z1462,Z1462⟩,Z2183,(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2892,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,Z3828,Z951,Z951⟩,(R u1 Z1650 1),Z2354⟩,⟨⟨Z469,(R (R Z3263 u123 123) u125 125),Z469,Z469⟩,⟨(R u7 Z1126 7),Z3939,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1863,Z2439⟩,⟨⟨(R Z627 u69 69),Z3433,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1333,Z4015,Z1333,Z1333⟩,(R u100 Z2049 100),Z2601⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,Z4117,Z1499,Z1499⟩,(R Z2222 u123 123),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u117 Z2782 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3651,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1509 96),Z4123,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R u100 Z2254 100)⟩,⟨⟨(R u71 Z302 71),Z2907,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z963,Z3835,Z963,Z963⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z477,Z3295,Z477,Z477⟩,⟨(R u71 Z1142 71),Z3944,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u117 Z1886 117),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3443,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4022,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u57 Z2067 57),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2811,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3716,Z858,Z858⟩,⟨Z1534,Z4141,Z1534,Z1534⟩,Z2272⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3095,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u92 Z992 92),Z3880,(R u92 Z992 92),(R u92 Z992 92)⟩,(R u100 Z1721 100),Z2380⟩,⟨⟨Z516,Z3311,Z516,Z516⟩,⟨Z1193,Z3964,Z1193,Z1193⟩,(R u70 Z1935 70),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3498,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u92 Z1409 92),Z4041,(R u92 Z1409 92),(R u92 Z1409 92)⟩,(R u121 Z2107 121),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3759,Z895,Z895⟩,⟨(R u96 Z1567 96),Z4164,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2313⟩,⟨⟨(R u65 Z405 65),(R Z3183 u58 58),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3906,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1775 100),Z2399⟩,⟨⟨Z555,Z3341,Z555,Z555⟩,⟨(R u57 Z1234 57),Z3982,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1971 7),Z2542⟩,⟨⟨(R u71 Z714 71),Z3545,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1440,Z4061,Z1440,Z1440⟩,Z2156,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2875,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3789,Z928,Z928⟩,(R u96 (R u92 Z1620 92) 96),Z2337⟩,⟨⟨Z443,(R (R Z3234 u59 59) u64 64),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1839 100),Z2424⟩,⟨⟨(R Z604 u5 5),Z3403,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4002,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2004 71),Z2579⟩,⟨⟨(R Z763 u32 32),Z3591,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1476 u125 125),Z4082,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2193 u44 44) u59 59),(R (R u117 Z2748 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2786 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3666,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1513,Z4128,Z1513,Z1513⟩,(R u100 Z2258 100)⟩,⟨⟨(R u71 Z310 71),Z2911,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u28 28),Z3841,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u65 Z1681 65),Z2365⟩,⟨⟨Z484,(R u96 Z3299 96),Z484,Z484⟩,⟨(R u71 Z1152 71),Z3948,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1895 117),Z2468⟩,⟨⟨(R u6 Z648 6),Z3458,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u92 Z1351 92),Z4026,(R u92 Z1351 92),(R u92 Z1351 92)⟩,(R u57 Z2076 57),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2815,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3722,Z872,Z872⟩,⟨Z1549,Z4146,Z1549,Z1549⟩,Z2289⟩,⟨⟨(R u1 Z373 1),(R (R Z3099 u122 122) u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3884,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1727,Z2384⟩,⟨⟨Z524,Z3320,Z524,Z524⟩,⟨(R u96 Z1200 96),Z3968,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1944 70),(R u57 Z2503 57)⟩,⟨⟨Z686,Z3508,Z686,Z686⟩,⟨(R u96 (R u92 Z1413 92) 96),Z4046,(R u96 (R u92 Z1413 92) 96),(R u96 (R u92 Z1413 92) 96)⟩,Z2122,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u117 Z2846 117),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z900,Z3763,Z900,Z900⟩,Z1572,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3204,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z3910,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,Z2410⟩,⟨⟨(R u92 Z565 92),Z3372,(R u92 Z565 92),(R u92 Z565 92)⟩,⟨(R u121 Z1252 121),Z3986,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1977 7),Z2548⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1453,Z4067,Z1453,Z1453⟩,Z2165,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2883 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z939,Z3817,Z939,Z939⟩,(R u96 (R u92 Z1630 92) 96),Z2342⟩,⟨⟨Z453,Z3246,Z453,Z453⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,(R u100 Z1847 100),Z2430⟩,⟨⟨Z612,Z3413,Z612,Z612⟩,⟨(R u92 Z1296 92),Z4008,(R u92 Z1296 92),(R u92 Z1296 92)⟩,Z2025,(R Z2589 u122 122)⟩,⟨⟨(R u96 Z777 96),Z3598,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1480 u125 125),(R Z4087 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2201,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3690,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u96 Z1518 96),Z4132,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2262⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2926 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3868,Z978,Z978⟩,Z1687,Z2369⟩,⟨⟨Z496,(R u96 Z3303 96),Z496,Z496⟩,⟨Z1158,Z3952,Z1158,Z1158⟩,(R u6 Z1912 6),Z2476⟩,⟨⟨Z656,Z3472,Z656,Z656⟩,⟨(R Z1374 u123 123),Z4031,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2083 57),(R Z2641 u123 123)⟩⟩,⟨⟨⟨Z88,(R u117 Z2833 117),Z88,Z88⟩,⟨Z878,Z3737,Z878,Z878⟩,⟨(R Z1555 u32 32),Z4151,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2301⟩,⟨⟨(R u1 Z383 1),(R u57 Z3117 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1037 117),Z3896,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1736,Z2388⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨Z1216,(R Z3974 u60 60),Z1216,Z1216⟩,(R u70 Z1950 70),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z695 7),Z3515,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 (R u92 Z1418 92) 96),Z4052,(R u96 (R u92 Z1418 92) 96),(R u96 (R u92 Z1418 92) 96)⟩,(R (R Z2138 u44 44) u58 58),Z2680⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2857,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z907,Z3776,Z907,Z907⟩,Z1578,Z2329⟩,⟨⟨Z425,(R Z3208 u125 125),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2414⟩,⟨⟨Z584,Z3378,Z584,Z584⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),Z2560⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1457,Z4071,Z1457,Z1457⟩,(R Z2169 u122 122),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2887,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z948,Z3825,Z948,Z948⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z463,(R (R Z3259 u123 123) u125 125),Z463,Z463⟩,⟨(R u7 Z1120 7),Z3936,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1851 100),Z2434⟩,⟨⟨Z619,Z3425,Z619,Z619⟩,⟨Z1312,Z4012,Z1312,Z1312⟩,(R u100 Z2043 100),Z2594⟩,⟨⟨Z787,Z3620,Z787,Z787⟩,⟨Z1488,Z4114,Z1488,Z1488⟩,(R Z2219 u123 123),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2796,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3710,Z847,Z847⟩,⟨(R u96 Z1523 96),(R Z4137 u60 60),(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R u100 Z2266 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u92 Z985 92),Z3876,(R u92 Z985 92),(R u92 Z985 92)⟩,Z1701,Z2376⟩,⟨⟨Z507,Z3307,Z507,Z507⟩,⟨(R Z1184 u32 32),Z3960,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1921 6),Z2485⟩,⟨⟨(R u70 Z668 70),Z3486,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u92 Z1405 92),Z4037,(R u92 Z1405 92),(R u92 Z1405 92)⟩,(R u121 Z2100 121),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3754,Z886,Z886⟩,⟨(R u96 Z1563 96),Z4156,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2306⟩,⟨⟨(R u65 Z396 65),Z3178,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1045 117),Z3902,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1763,Z2393⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3333,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z3978,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z703 7),Z3522,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u92 Z1425 92),Z4056,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R (R Z2143 u44 44) u58 58),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2863,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z919,Z3783,Z919,Z919⟩,(R u96 Z1616 96),Z2333⟩,⟨⟨Z434,Z3227,Z434,Z434⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1831 100),Z2419⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨Z1274,Z3998,Z1274,Z1274⟩,(R u71 Z1999 71),(R Z2566 u58 58)⟩,⟨⟨Z743,Z3577,Z743,Z743⟩,⟨Z1465,Z4076,Z1465,Z1465⟩,Z2185,(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2896,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z952,Z3829,Z952,Z952⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z471,Z3291,Z471,Z471⟩,⟨(R u7 Z1127 7),Z3940,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3434,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1334,Z4016,Z1334,Z1334⟩,Z2051,Z2606⟩,⟨⟨(R u1 Z800 1),Z3641,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1500,Z4119,Z1500,Z1500⟩,Z2250,(R Z2776 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
